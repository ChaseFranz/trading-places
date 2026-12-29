import TradingPlaces.Proof.JustQuantumJoint
import TradingPlaces.Proof.JustQuantumDual

/-!
# The first joint, part A: facts on a pair of dual cones (part 2)

There are two cones, each the dual of the other, both with inner points. A *rule* is a vector of
the second cone, read through the scalar product. All names of the helper files stand in
`JustQuantum.OneZero`, so that they do not meet names of the other parts.

What is proved here:
* `asTwo`: the pairs of cones of the joint file are those of `JustQuantumDual`, so its lemmas can be used.
* `face_le`: a linear function that is not above nought on the rays of a face is not above nought
  on the face.
* `shown_ray`: a shown rule is a ray of the cone of rules.
* `shown_cut`: the shown rules cut out the cone. What no shown rule finds below nought is in the
  cone.

The way. An inner rule cuts a compact convex piece out of the face. Its extreme points lie on
rays, and it is the closed hull of them (Krein and Milman, from Mathlib). The farthest points of a
compact piece of the cone of rules are shown, and there is one on the side of any given vector
(`exists_good` and `good_only` in `JustQuantumDual`).
-/

open scoped RealInnerProductSpace Topology
open Filter

namespace JustQuantum

namespace OneZero

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V}

/-! ## The bridge to `JustQuantumDual` -/

omit [FiniteDimensional ℝ V] in
/-- The pairs of cones of the joint file are those of `JustQuantumDual`. -/
theorem asTwo (h : Cones C C') : Lists.TwoCones C C' := ⟨h⟩

omit [FiniteDimensional ℝ V] in
/-- If two cones are each the dual of the other, both with inner points, then so are they in the
other order. -/
theorem swap (h : Cones C C') : Cones C' C := ⟨h.dual', h.dual, h.fat', h.fat⟩

variable (h : Cones C C')
include h

theorem nonneg {x e : V} (hx : x ∈ C) (he : e ∈ C') : 0 ≤ ⟪e, x⟫ := (asTwo h).nn hx he

theorem smul_in {y : V} (hy : y ∈ C) {c : ℝ} (hc : 0 ≤ c) : c • y ∈ C := (asTwo h).smul_mem hy hc

theorem add_in {y z : V} (hy : y ∈ C) (hz : z ∈ C) : y + z ∈ C := (asTwo h).add_mem hy hz

/-! ## Faces -/

/-- Let two cones be each the dual of the other, both with inner points, and let `x` be a rule. If
a linear function is not above nought on each ray of the cone at which `x` is nought, then it is
not above nought at any point of the cone at which `x` is nought. -/
theorem face_le {x : V} (hx : x ∈ C') (L : V →L[ℝ] ℝ)
    (hL : ∀ y, Ray C y → ⟪x, y⟫ = 0 → L y ≤ 0) : ∀ y ∈ C, ⟪x, y⟫ = 0 → L y ≤ 0 := by
  obtain ⟨u, hu, r, hr, low⟩ := (asTwo h).low
  set B : Set V := {y | y ∈ C ∧ ⟪u, y⟫ = 1} ∩ {y | ⟪x, y⟫ = 0} with hB
  have Bc : IsCompact B := ((asTwo h).base_compact hr low).inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have Bconv : Convex ℝ B := by
    rintro y ⟨⟨hy, hy1⟩, hy0⟩ z ⟨⟨hz, hz1⟩, hz0⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy1 hy0 hz1 hz0
    refine ⟨⟨add_in h (smul_in h hy ha) (smul_in h hz hb), ?_⟩, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hy1, hz1]; linarith
    · show ⟪x, a • y + b • z⟫ = 0
      rw [inner_add_right, inner_smul_right, inner_smul_right, hy0, hz0]; ring
  have ne0 : ∀ y, ⟪u, y⟫ = 1 → y ≠ 0 := by rintro y hy rfl; simp at hy
  -- an extreme point of the piece lies on a ray
  have ext : ∀ z ∈ B.extremePoints ℝ, L z ≤ 0 := by
    intro z hz
    have hzB : z ∈ B := hz.1
    obtain ⟨⟨hzC, hz1⟩, hz0⟩ := hzB
    simp only [Set.mem_ofPred_eq] at hz0
    refine hL z ⟨hzC, ne0 z hz1, fun a ha b hb s hab => ?_⟩ hz0
    have xa : ⟪x, a⟫ = 0 ∧ ⟪x, b⟫ = 0 := by
      have := congrArg (fun v => ⟪x, v⟫) hab
      simp only [inner_add_right, inner_smul_right, hz0, mul_zero] at this
      constructor <;> linarith [nonneg h ha hx, nonneg h hb hx]
    have hs : ⟪u, a⟫ + ⟪u, b⟫ = s := by
      have := congrArg (fun v => ⟪u, v⟫) hab
      simpa only [inner_add_right, inner_smul_right, hz1, mul_one] using this
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, by simp⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · exact ⟨s, by simpa using hab⟩
    have pa := Lists.TwoCones.pos_of_low hr (low a ha) ha0
    have pb := Lists.TwoCones.pos_of_low hr (low b hb) hb0
    have ma : (⟪u, a⟫)⁻¹ • a ∈ B := by
      refine ⟨⟨smul_in h ha (inv_nonneg.2 pa.le), ?_⟩, ?_⟩
      · rw [inner_smul_right, inv_mul_cancel₀ pa.ne']
      · show ⟪x, (⟪u, a⟫)⁻¹ • a⟫ = 0
        rw [inner_smul_right, xa.1, mul_zero]
    have mb : (⟪u, b⟫)⁻¹ • b ∈ B := by
      refine ⟨⟨smul_in h hb (inv_nonneg.2 pb.le), ?_⟩, ?_⟩
      · rw [inner_smul_right, inv_mul_cancel₀ pb.ne']
      · show ⟪x, (⟪u, b⟫)⁻¹ • b⟫ = 0
        rw [inner_smul_right, xa.2, mul_zero]
    have sp : 0 < s := by linarith
    have seg : z ∈ openSegment ℝ ((⟪u, a⟫)⁻¹ • a) ((⟪u, b⟫)⁻¹ • b) := by
      refine ⟨⟪u, a⟫ / s, ⟪u, b⟫ / s, div_pos pa sp, div_pos pb sp, ?_, ?_⟩
      · rw [← add_div, hs, div_self sp.ne']
      · rw [smul_smul, smul_smul]
        have e1 : ⟪u, a⟫ / s * (⟪u, a⟫)⁻¹ = s⁻¹ := by field_simp
        have e2 : ⟪u, b⟫ / s * (⟪u, b⟫)⁻¹ = s⁻¹ := by field_simp
        rw [e1, e2, ← smul_add, hab, smul_smul, inv_mul_cancel₀ sp.ne', one_smul]
    have hez := hz.2 ma mb seg
    refine ⟨⟪u, a⟫, ?_⟩
    rw [← hez, smul_smul, mul_inv_cancel₀ pa.ne', one_smul]
  -- the piece is the closed hull of its extreme points
  have sub : B ⊆ {z | L z ≤ 0} := by
    rw [← closure_convexHull_extremePoints Bc Bconv]
    refine closure_minimal (convexHull_min ext ?_) (isClosed_le L.continuous continuous_const)
    intro y hy z hz a b ha hb _
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e1 := mul_nonpos_of_nonneg_of_nonpos ha hy
    have e2 := mul_nonpos_of_nonneg_of_nonpos hb hz
    linarith
  intro y hy hxy
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hp := Lists.TwoCones.pos_of_low hr (low y hy) hy0
  have m : (⟪u, y⟫)⁻¹ • y ∈ B := by
    refine ⟨⟨smul_in h hy (inv_nonneg.2 hp.le), ?_⟩, ?_⟩
    · rw [inner_smul_right, inv_mul_cancel₀ hp.ne']
    · show ⟪x, (⟪u, y⟫)⁻¹ • y⟫ = 0
      rw [inner_smul_right, hxy, mul_zero]
  have e1 : L ((⟪u, y⟫)⁻¹ • y) ≤ 0 := sub m
  rw [map_smul, smul_eq_mul] at e1
  exact nonpos_of_mul_nonpos_right e1 (inv_pos.2 hp)

/-! ## Shown rules -/

/-- Let two cones be each the dual of the other, both with inner points. Then each shown rule is a
ray of the cone of rules. -/
theorem shown_ray {e : V} (he : Shown C C' e) : Ray C' e := by
  obtain ⟨heC, he0, p, hp, hep, hall⟩ := he
  refine ⟨heC, he0, fun a ha b hb s hab => hall a ha ?_⟩
  have := congrArg (fun v => ⟪v, p⟫) hab
  simp only [inner_add_left, inner_smul_left, hep, mul_zero] at this
  linarith [nonneg h hp ha, nonneg h hp hb]

/-- Let two cones be each the dual of the other, both with inner points. If no shown rule is below
nought at `y`, then `y` is in the cone. -/
theorem shown_cut {y : V} (hy : ∀ f, Shown C C' f → 0 ≤ ⟪f, y⟫) : y ∈ C := by
  rw [h.dual]
  intro b hb
  by_contra hneg
  push Not at hneg
  have k := asTwo (swap h)
  obtain ⟨x, hx, gx, px⟩ := k.exists_good (-y)
    ⟨b, hb, by rw [inner_neg_left, real_inner_comm]; linarith⟩
  have hx0 : x ≠ 0 := k.good_ne gx
  have sx : Shown C C' x := by
    obtain ⟨f0, e1, -, he, hm, hk⟩ := gx
    refine ⟨hx, hx0, e1, hm, by rw [real_inner_comm]; exact he, fun g hg h0 => ?_⟩
    exact Lists.TwoCones.good_only (f0 := f0) (e1 := e1)
      (fun k' hk0 => (hk k' hk0).imp fun M hM σ => k.nn hg (hM σ))
      (by rw [real_inner_comm]; exact h0) hx0
  have := hy x sx
  rw [inner_neg_left, real_inner_comm] at px
  linarith

end OneZero

end JustQuantum
