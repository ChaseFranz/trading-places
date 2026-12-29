import TradingPlaces.Proof.JustQuantumFlows
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Just the quantum things, second joint, part 3: a cone and its dual (part 2)

Facts on two cones, each the dual of the other, both with inner points. Points of a base of the
cone that are farthest from some point are good, and good rays span. A face is spanned by its
extreme rays. And the flow lemma: if `e(A x) = 0` whenever a rule `e` is nought at a way `x`, then
the motions of `A` keep the cone. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace Topology
open NormedSpace (exp)
open Filter

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V}

attribute [local instance] ratAlg
namespace TwoCones

variable (h : TwoCones C C')
include h

theorem nn {x e : V} (hx : x ∈ C) (he : e ∈ C') : 0 ≤ ⟪e, x⟫ := (h.dual x).1 hx e he

theorem smul_mem {y : V} (hy : y ∈ C) {c : ℝ} (hc : 0 ≤ c) : c • y ∈ C := by
  rw [h.dual]
  intro e he
  rw [inner_smul_right]
  exact mul_nonneg hc (h.nn hy he)

theorem add_mem {y z : V} (hy : y ∈ C) (hz : z ∈ C) : y + z ∈ C := by
  rw [h.dual]
  intro e he
  rw [inner_add_right]
  exact add_nonneg (h.nn hy he) (h.nn hz he)

theorem zero_mem : (0 : V) ∈ C := by
  rw [h.dual]; intro e _; simp

theorem closed : IsClosed C := by
  have : C = ⋂ e ∈ C', {y : V | 0 ≤ ⟪e, y⟫} := by
    ext y; simp only [Set.mem_iInter, Set.mem_setOf_eq]; exact h.dual y
  rw [this]
  exact isClosed_biInter fun e _ => isClosed_le continuous_const
    (continuous_const.inner continuous_id)

/-- an inner rule bounds the size -/
theorem low : ∃ u ∈ C', ∃ r > 0, ∀ y ∈ C, r * ‖y‖ ≤ ⟪u, y⟫ := by
  obtain ⟨u, hu, r, hr, hball⟩ := h.fat'
  refine ⟨u, hu, r, hr, fun y hy => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have m : u - (r / ‖y‖) • y ∈ C' := by
    apply hball
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_cancel₀ _ hn.ne']
  have := h.nn hy m
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at this
  simp only [RCLike.conj_to_real] at this
  have e1 : r / ‖y‖ * ‖y‖ ^ 2 = r * ‖y‖ := by field_simp
  rw [e1] at this
  linarith

omit [FiniteDimensional ℝ V] h in
theorem pos_of_low {u y : V} {r : ℝ} (hr : 0 < r) (hl : r * ‖y‖ ≤ ⟪u, y⟫) (hy : y ≠ 0) :
    0 < ⟪u, y⟫ :=
  lt_of_lt_of_le (mul_pos hr (norm_pos_iff.2 hy)) hl

theorem base_compact {u : V} {r : ℝ} (hr : 0 < r) (low : ∀ y ∈ C, r * ‖y‖ ≤ ⟪u, y⟫) :
    IsCompact {y | y ∈ C ∧ ⟪u, y⟫ = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact h.closed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1 / r, fun y hy => ?_⟩
    have := low y hy.1
    rw [hy.2] at this
    rw [mem_closedBall_zero_iff, le_div_iff₀ hr]; linarith

/-- a continuous linear function that is zero on the cone is zero -/
theorem spans (L : V →L[ℝ] ℝ) (hL : ∀ y ∈ C, L y = 0) (y : V) : L y = 0 := by
  obtain ⟨u, hu, r, hr, hball⟩ := h.fat
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have m : u + (r / ‖y‖) • y ∈ C := by
    apply hball
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  have e1 := hL _ m
  rw [map_add, map_smul, hL u hu, zero_add, smul_eq_mul] at e1
  exact (mul_eq_zero.1 e1).resolve_left (div_pos hr hn).ne'

/-- A rule need only be tested on a base. -/
theorem base_test {u : V} {r : ℝ} (hr : 0 < r) (low : ∀ y ∈ C, r * ‖y‖ ≤ ⟪u, y⟫) {e : V}
    (he : ∀ y ∈ C, ⟪u, y⟫ = 1 → 0 ≤ ⟪y, e⟫) : e ∈ C' := by
  rw [h.dual']
  intro y hy
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hp := pos_of_low hr (low y hy) hy0
  have := he _ (h.smul_mem hy (inv_nonneg.2 hp.le)) (by
    rw [inner_smul_right, inv_mul_cancel₀ hp.ne'])
  rw [inner_smul_left] at this
  simp only [RCLike.conj_to_real] at this
  exact nonneg_of_mul_nonneg_right this (inv_pos.2 hp)

/-- **Farthest points are good.** Let `u` be an inner rule and `x` a point of the base `u = 1` of
the cone that is farthest from some point `q`. Then `<x - q, x> u - (x - q)` is a rule, it is
nought at `x`, and `x` is good. -/
theorem far_good {u : V} {r : ℝ} (hr : 0 < r) (low : ∀ y ∈ C, r * ‖y‖ ≤ ⟪u, y⟫) {q x : V}
    (hx1 : ⟪u, x⟫ = 1) (far : ∀ y ∈ C, ⟪u, y⟫ = 1 → ‖y - q‖ ≤ ‖x - q‖) :
    ⟪x - q, x⟫ • u - (x - q) ∈ C' ∧ ⟪⟪x - q, x⟫ • u - (x - q), x⟫ = 0 ∧ Good C' x := by
  have half : ∀ y ∈ C, ⟪u, y⟫ = 1 → ‖x - y‖ ^ 2 / 2 ≤ ⟪x - q, x - y⟫ := by
    intro y hy hy1
    have e1 : y - q = (x - q) - (x - y) := by abel
    have e2 := norm_sub_sq_real (x - q) (x - y)
    rw [← e1] at e2
    have e3 := pow_le_pow_left₀ (norm_nonneg _) (far y hy hy1) 2
    linarith
  have m0 : ⟪⟪x - q, x⟫ • u - (x - q), x⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, hx1]; simp
  have m1 : ⟪x - q, x⟫ • u - (x - q) ∈ C' := by
    refine h.base_test hr low fun y hy hy1 => ?_
    have e1 := half y hy hy1
    rw [inner_sub_right, inner_smul_right, real_inner_comm u y, hy1, real_inner_comm (x - q) y]
    rw [inner_sub_right] at e1
    have := sq_nonneg ‖x - y‖
    linarith
  refine ⟨m1, m0, u, _, by rw [hx1]; exact one_pos, m0, m1, fun k hk => ⟨‖k‖ ^ 2, fun σ => ?_⟩⟩
  refine h.base_test hr low fun y hy hy1 => ?_
  have e1 := half y hy hy1
  have e2 : ⟪y, k⟫ = - ⟪x - y, k⟫ := by
    rw [inner_sub_left, real_inner_comm k x, hk]; ring
  have e3 := abs_real_inner_le_norm (x - y) k
  rw [inner_sub_right] at e1
  simp only [inner_add_right, inner_smul_right, inner_sub_right, real_inner_comm u y, hy1,
    real_inner_comm (x - q) y]
  rw [e2]
  set a := ⟪x - y, k⟫ with ha
  set n1 := ‖x - y‖ with hn1
  set n2 := ‖k‖ with hn2
  set g := ⟪x - q, x⟫ * 1 - ⟪x - q, y⟫ with hg
  have g1 : n1 ^ 2 / 2 ≤ g := by rw [hg]; linarith
  have a2 : a ^ 2 ≤ n1 ^ 2 * n2 ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg a) e3 2
    rwa [sq_abs, mul_pow] at this
  have a3 : n2 ^ 2 * σ ^ 2 * (n1 ^ 2 / 2) ≤ n2 ^ 2 * σ ^ 2 * g :=
    mul_le_mul_of_nonneg_left g1 (by positivity)
  have a4 : σ ^ 2 * a ^ 2 ≤ σ ^ 2 * (n1 ^ 2 * n2 ^ 2) :=
    mul_le_mul_of_nonneg_left a2 (by positivity)
  nlinarith [sq_nonneg (1 - σ * a)]

omit [FiniteDimensional ℝ V] h in
/-- If a set lies within the length `d`, then its point farthest from `b - (4 d^2/<w,b>) w` lies
on the same side of `w` as `b`. -/
theorem side {w b x : V} {d : ℝ} (hd : 0 < d) (hw : 0 < ⟪w, b⟫) (hb : ‖b‖ ≤ d) (hx : ‖x‖ ≤ d)
    (far : ‖b - (b - ((2 * d) ^ 2 / ⟪w, b⟫) • w)‖ ≤ ‖x - (b - ((2 * d) ^ 2 / ⟪w, b⟫) • w)‖) :
    0 < ⟪w, x⟫ := by
  set c := ⟪w, b⟫ with hc
  set R : ℝ := (2 * d) ^ 2 / c with hR
  have hRp : 0 < R := by positivity
  have e2 : b - (b - R • w) = R • w := by abel
  have e3 : x - (b - R • w) = (x - b) + R • w := by abel
  rw [e2, e3] at far
  have e4 := pow_le_pow_left₀ (norm_nonneg _) far 2
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm] at e4
  rw [inner_sub_right] at e4
  have e5 : ‖x - b‖ ≤ 2 * d := (norm_sub_le _ _).trans (by linarith)
  have e6 := pow_le_pow_left₀ (norm_nonneg _) e5 2
  have e7 : R * c = (2 * d) ^ 2 := by rw [hR]; field_simp
  have e8 : 0 ≤ (2 * d) ^ 2 + 2 * (R * (⟪w, x⟫ - c)) := by linarith
  have e9 : 0 < R * ⟪w, x⟫ := by nlinarith [pow_pos hd 2]
  exact (mul_pos_iff_of_pos_left hRp).1 e9

/-- A good ray can be found on the side of any given rule. -/
theorem exists_good (w : V) (hw : ∃ b ∈ C, 0 < ⟪w, b⟫) : ∃ x ∈ C, Good C' x ∧ 0 < ⟪w, x⟫ := by
  obtain ⟨u, -, r, hr, low⟩ := h.low
  have Bc := h.base_compact hr low
  have Bn : ∀ y ∈ C, ⟪u, y⟫ = 1 → ‖y‖ ≤ 1 / r := by
    intro y hy hy1
    have := low y hy
    rw [hy1] at this
    rw [le_div_iff₀ hr]; linarith
  obtain ⟨b, hb, hwb⟩ := hw
  have hb0 : b ≠ 0 := by rintro rfl; simp at hwb
  have hp := pos_of_low hr (low b hb) hb0
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = (⟪u, b⟫)⁻¹ • b := ⟨_, rfl⟩
  have mb : b1 ∈ C := by rw [hb1]; exact h.smul_mem hb (inv_nonneg.2 hp.le)
  have ub : ⟪u, b1⟫ = 1 := by rw [hb1, inner_smul_right, inv_mul_cancel₀ hp.ne']
  have wb : 0 < ⟪w, b1⟫ := by rw [hb1, inner_smul_right]; positivity
  obtain ⟨x, hxB, hmax⟩ := Bc.exists_isMaxOn ⟨b1, mb, ub⟩
    (f := fun y => ‖y - (b1 - ((2 * (1 / r)) ^ 2 / ⟪w, b1⟫) • w)‖) (by fun_prop)
  refine ⟨x, hxB.1, (h.far_good hr low hxB.2 fun y hy hy1 => hmax ⟨hy, hy1⟩).2.2, ?_⟩
  exact side (by positivity) wb (Bn b1 mb ub) (Bn x hxB.1 hxB.2) (hmax ⟨mb, ub⟩)
/-- the good rays span -/
theorem good_spans {w : V} (hw : ∀ x ∈ C, Good C' x → ⟪w, x⟫ = 0) : w = 0 := by
  by_contra h0
  have key : ∀ w' : V, (∀ x ∈ C, Good C' x → ⟪w', x⟫ = 0) → ∀ b ∈ C, ⟪w', b⟫ ≤ 0 := by
    intro w' hw' b hb
    by_contra hneg
    push Not at hneg
    obtain ⟨x, hx, gx, px⟩ := h.exists_good w' ⟨b, hb, hneg⟩
    exact px.ne' (hw' x hx gx)
  have z : ∀ b ∈ C, (innerSL ℝ w) b = 0 := by
    intro b hb
    rw [innerSL_apply_apply]
    have e1 := key w hw b hb
    have e2 := key (-w) (fun x hx gx => by rw [inner_neg_left, hw x hx gx, neg_zero]) b hb
    rw [inner_neg_left] at e2
    linarith
  have := h.spans _ z w
  rw [innerSL_apply_apply] at this
  exact h0 (inner_self_eq_zero.1 this)

omit h [FiniteDimensional ℝ V] in
/-- the companion of a good ray is zero on the cone only along the ray -/
theorem good_only {x a : V} {f0 e1 : V}
    (hk : ∀ k, ⟪k, x⟫ = 0 → ∃ M : ℝ, ∀ σ : ℝ, 0 ≤ ⟪f0 + σ • k + (M * σ ^ 2) • e1, a⟫)
    (h0 : ⟪e1, a⟫ = 0) (hx : x ≠ 0) : ∃ r : ℝ, a = r • x := by
  have hxx : ⟪x, x⟫ ≠ 0 := fun hh => hx (inner_self_eq_zero.1 hh)
  set r := ⟪x, a⟫ / ⟪x, x⟫ with hr
  set k := a - r • x with hkd
  have kx : ⟪k, x⟫ = 0 := by
    rw [hkd, inner_sub_left, inner_smul_left, hr, real_inner_comm x a]
    simp only [RCLike.conj_to_real]
    field_simp
    ring
  obtain ⟨M, hM⟩ := hk k kx
  have ka : ⟪k, a⟫ = 0 := by
    by_contra hne
    have := hM (-(⟪f0, a⟫ + 1) / ⟪k, a⟫)
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, h0] at this
    simp only [RCLike.conj_to_real] at this
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  have kk : ⟪k, k⟫ = 0 := by
    conv_lhs => rw [hkd]
    rw [← hkd, inner_sub_left, inner_smul_left, real_inner_comm k a, ka, real_inner_comm k x, kx]
    simp
  exact ⟨r, sub_eq_zero.1 (inner_self_eq_zero.1 kk)⟩

theorem good_ne {x : V} (hg : Good C' x) : x ≠ 0 := by
  obtain ⟨f0, e1, hf, -, -, -⟩ := hg
  rintro rfl
  simp at hf

theorem good_ray {x : V} (hx : x ∈ C) (hg : Good C' x) : Ray C x := by
  refine ⟨hx, h.good_ne hg, fun a ha b hb s hab => ?_⟩
  obtain ⟨f0, e1, hf, he, hm, hk⟩ := id hg
  have e0 : ⟪e1, a⟫ = 0 := by
    have := congrArg (fun z => ⟪e1, z⟫) hab
    simp only [inner_add_right, inner_smul_right, he, mul_zero] at this
    linarith [h.nn ha hm, h.nn hb hm]
  exact good_only (f0 := f0) (e1 := e1)
    (fun k hk0 => (hk k hk0).imp fun M hM σ => h.nn ha (hM σ)) e0 (h.good_ne hg)

/-- **A face is spanned by its rays.** Let `x` be a rule. A linear function that is nought at all
extreme rays of the cone where `x` is nought, is nought at all points of the cone where `x` is
nought. -/
theorem face_span {x : V} (hx : x ∈ C') (L : V →L[ℝ] ℝ)
    (hL : ∀ y, Ray C y → ⟪x, y⟫ = 0 → L y = 0) : ∀ y ∈ C, ⟪x, y⟫ = 0 → L y = 0 := by
  obtain ⟨u, hu, r, hr, low⟩ := h.low
  set B : Set V := {y | y ∈ C ∧ ⟪u, y⟫ = 1} ∩ {y | ⟪x, y⟫ = 0} with hB
  have Bc : IsCompact B := (h.base_compact hr low).inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have Bconv : Convex ℝ B := by
    rintro y ⟨⟨hy, hy1⟩, hy0⟩ z ⟨⟨hz, hz1⟩, hz0⟩ a b ha hb hab
    simp only [Set.mem_setOf_eq] at hy1 hy0 hz1 hz0
    refine ⟨⟨h.add_mem (h.smul_mem hy ha) (h.smul_mem hz hb), ?_⟩, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hy1, hz1]; linarith
    · show ⟪x, a • y + b • z⟫ = 0
      rw [inner_add_right, inner_smul_right, inner_smul_right, hy0, hz0]; ring
  have ne0 : ∀ y, ⟪u, y⟫ = 1 → y ≠ 0 := by rintro y hy rfl; simp at hy
  have ext : ∀ z ∈ B.extremePoints ℝ, L z = 0 := by
    intro z hz
    have hzB : z ∈ B := hz.1
    obtain ⟨⟨hzC, hz1⟩, hz0⟩ := hzB
    simp only [Set.mem_setOf_eq] at hz0
    refine hL z ⟨hzC, ne0 z hz1, fun a ha b hb s hab => ?_⟩ hz0
    have xa : ⟪x, a⟫ = 0 ∧ ⟪x, b⟫ = 0 := by
      have := congrArg (fun v => ⟪x, v⟫) hab
      simp only [inner_add_right, inner_smul_right, hz0, mul_zero] at this
      constructor <;> linarith [h.nn ha hx, h.nn hb hx]
    have hs : ⟪u, a⟫ + ⟪u, b⟫ = s := by
      have := congrArg (fun v => ⟪u, v⟫) hab
      simpa only [inner_add_right, inner_smul_right, hz1, mul_one] using this
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, by simp⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · exact ⟨s, by simpa using hab⟩
    have pa := pos_of_low hr (low a ha) ha0
    have pb := pos_of_low hr (low b hb) hb0
    have ma : (⟪u, a⟫)⁻¹ • a ∈ B := by
      refine ⟨⟨h.smul_mem ha (inv_nonneg.2 pa.le), ?_⟩, ?_⟩
      · rw [inner_smul_right, inv_mul_cancel₀ pa.ne']
      · show ⟪x, (⟪u, a⟫)⁻¹ • a⟫ = 0
        rw [inner_smul_right, xa.1, mul_zero]
    have mb : (⟪u, b⟫)⁻¹ • b ∈ B := by
      refine ⟨⟨h.smul_mem hb (inv_nonneg.2 pb.le), ?_⟩, ?_⟩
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
  have sub : B ⊆ {z | L z = 0} := by
    rw [← closure_convexHull_extremePoints Bc Bconv]
    refine closure_minimal (convexHull_min ext ?_) (isClosed_eq L.continuous continuous_const)
    intro y hy z hz a b _ _ _
    simp only [Set.mem_setOf_eq] at hy hz ⊢
    rw [map_add, map_smul, map_smul, hy, hz]; simp
  intro y hy hxy
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hp := pos_of_low hr (low y hy) hy0
  have m : (⟪u, y⟫)⁻¹ • y ∈ B := by
    refine ⟨⟨h.smul_mem hy (inv_nonneg.2 hp.le), ?_⟩, ?_⟩
    · rw [inner_smul_right, inv_mul_cancel₀ hp.ne']
    · show ⟪x, (⟪u, y⟫)⁻¹ • y⟫ = 0
      rw [inner_smul_right, hxy, mul_zero]
  have e1 : L ((⟪u, y⟫)⁻¹ • y) = 0 := sub m
  rw [map_smul, smul_eq_mul] at e1
  exact (mul_eq_zero.1 e1).resolve_left (inv_pos.2 hp).ne'

/-- a map that takes the cone into itself has a flow that does, forwards -/
theorem exp_mem {P : V →L[ℝ] V} (hP : ∀ z ∈ C, P z ∈ C) {s : ℝ} (hs : 0 ≤ s) {z : V} (hz : z ∈ C) :
    exp (s • P) z ∈ C := by
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • P)).mapL
    (ContinuousLinearMap.apply ℝ V z)
  have hpow : ∀ n : ℕ, (P ^ n) z ∈ C := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ']; exact hP _ ih
  have hterm : ∀ n : ℕ, (ContinuousLinearMap.apply ℝ V z) (((n.factorial : ℝ)⁻¹) • (s • P) ^ n)
      ∈ C := by
    intro n
    have : (ContinuousLinearMap.apply ℝ V z) (((n.factorial : ℝ)⁻¹) • (s • P) ^ n)
        = ((n.factorial : ℝ)⁻¹ * s ^ n) • (P ^ n) z := by
      rw [ContinuousLinearMap.apply_apply, smul_pow, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, smul_smul]
    rw [this]
    exact h.smul_mem (hpow n) (by positivity)
  have hfin : ∀ S : Finset ℕ, ∑ n ∈ S, (ContinuousLinearMap.apply ℝ V z)
      (((n.factorial : ℝ)⁻¹) • (s • P) ^ n) ∈ C := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h.zero_mem
    | insert a S ha ih => rw [Finset.sum_insert ha]; exact h.add_mem (hterm a) ih
  exact h.closed.mem_of_tendsto hsum (Eventually.of_forall hfin)

/-- **The flow lemma, forwards.** If `e(A x)` is not below nought whenever the rule `e` is nought
at the way `x`, then `exp(s A)` takes the cone into itself for each `s` from nought on. -/
theorem flow_pos {A : V →L[ℝ] V} (hA : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → 0 ≤ ⟪e, A x⟫) {s : ℝ}
    (hs : 0 ≤ s) {z : V} (hz : z ∈ C) : exp (s • A) z ∈ C := by
  obtain ⟨u, hu, r, hr, low⟩ := h.low
  obtain ⟨v, hv, q, hq, low'⟩ := h.swap.low
  set N : V →L[ℝ] V := (innerSL ℝ u).smulRight v with hN
  have hNx : ∀ x, N x = ⟪u, x⟫ • v := fun x => by simp [hN]
  -- the disturbed map
  have step : ∀ δ : ℝ, 0 < δ → exp (s • (A + δ • N)) z ∈ C := by
    intro δ hδ
    set P := A + δ • N with hPd
    have hPx : ∀ x e, ⟪e, P x⟫ = ⟪e, A x⟫ + δ * (⟪u, x⟫ * ⟪v, e⟫) := by
      intro x e
      rw [hPd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hNx, inner_add_right,
        inner_smul_right, inner_smul_right, real_inner_comm v e]
    set K : Set (V × V) := {y | y ∈ C ∧ ⟪u, y⟫ = 1} ×ˢ {e | e ∈ C' ∧ ⟪v, e⟫ = 1} with hK
    have Kc : IsCompact K := (h.base_compact hr low).prod (h.swap.base_compact hq low')
    have cg : Continuous fun p : V × V => ⟪p.2, P p.1⟫ := by fun_prop
    have cf : Continuous fun p : V × V => ⟪p.2, p.1⟫ := by fun_prop
    have ex : ∃ a : ℝ, 0 ≤ a ∧ ∀ p ∈ K, 0 ≤ ⟪p.2, P p.1⟫ + a * ⟪p.2, p.1⟫ := by
      set Z : Set (V × V) := K ∩ {p | ⟪p.2, P p.1⟫ ≤ 0} with hZ
      have Zc : IsCompact Z := Kc.inter_right (isClosed_le cg continuous_const)
      rcases Z.eq_empty_or_nonempty with hZe | hZn
      · refine ⟨0, le_rfl, fun p hp => ?_⟩
        by_contra hneg
        have : p ∈ Z := ⟨hp, by simp only [Set.mem_setOf_eq]; linarith⟩
        rw [hZe] at this
        exact this
      · obtain ⟨p0, hp0, hmin⟩ := Zc.exists_isMinOn hZn cf.continuousOn
        obtain ⟨p1, hp1, hmin1⟩ := Zc.exists_isMinOn hZn cg.continuousOn
        have mpos : 0 < ⟪p0.2, p0.1⟫ := by
          obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, a5⟩ := hp0
          rcases (h.nn a1 a3).lt_or_eq with hlt | heq
          · exact hlt
          · exfalso
            have b1 := hA _ a1 _ a3 heq.symm
            simp only [Set.mem_setOf_eq] at a5
            rw [hPx, a2, a4] at a5
            linarith
        have g1 : ⟪p1.2, P p1.1⟫ ≤ 0 := hp1.2
        refine ⟨-⟪p1.2, P p1.1⟫ / ⟪p0.2, p0.1⟫, div_nonneg (by linarith) mpos.le, fun p hp => ?_⟩
        by_cases hpZ : p ∈ Z
        · have c1 : ⟪p0.2, p0.1⟫ ≤ ⟪p.2, p.1⟫ := hmin hpZ
          have c2 : ⟪p1.2, P p1.1⟫ ≤ ⟪p.2, P p.1⟫ := hmin1 hpZ
          have c3 : -⟪p1.2, P p1.1⟫ ≤ -⟪p1.2, P p1.1⟫ / ⟪p0.2, p0.1⟫ * ⟪p.2, p.1⟫ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ mpos]
            exact mul_le_mul_of_nonneg_left c1 (by linarith)
          linarith
        · have c1 : 0 < ⟪p.2, P p.1⟫ := by
            by_contra hneg
            exact hpZ ⟨hp, by simp only [Set.mem_setOf_eq]; linarith⟩
          have c2 := h.nn hp.1.1 hp.2.1
          have c3 : 0 ≤ -⟪p1.2, P p1.1⟫ / ⟪p0.2, p0.1⟫ := div_nonneg (by linarith) mpos.le
          have := mul_nonneg c3 c2
          linarith
    obtain ⟨a, ha, hall⟩ := ex
    have hQ : ∀ x ∈ C, (P + a • (1 : V →L[ℝ] V)) x ∈ C := by
      intro x hx
      rw [h.dual]
      intro e he
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      rcases eq_or_ne e 0 with rfl | he0
      · simp
      have p1 := pos_of_low hr (low x hx) hx0
      have p2 := pos_of_low hq (low' e he) he0
      have := hall ((⟪u, x⟫)⁻¹ • x, (⟪v, e⟫)⁻¹ • e)
        ⟨⟨h.smul_mem hx (inv_nonneg.2 p1.le), by rw [inner_smul_right, inv_mul_cancel₀ p1.ne']⟩,
         ⟨h.swap.smul_mem he (inv_nonneg.2 p2.le),
           by rw [inner_smul_right, inv_mul_cancel₀ p2.ne']⟩⟩
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this
      have e1 : ⟪e, (P + a • (1 : V →L[ℝ] V)) x⟫ = ⟪e, P x⟫ + a * ⟪e, x⟫ := by
        simp [inner_add_right, inner_smul_right]
      rw [e1]
      have e3 : (⟪u, x⟫)⁻¹ * ((⟪v, e⟫)⁻¹ * ⟪e, P x⟫) + a * ((⟪u, x⟫)⁻¹ * ((⟪v, e⟫)⁻¹ * ⟪e, x⟫))
          = ((⟪v, e⟫)⁻¹ * (⟪u, x⟫)⁻¹) * (⟪e, P x⟫ + a * ⟪e, x⟫) := by ring
      rw [e3] at this
      exact nonneg_of_mul_nonneg_right this (mul_pos (inv_pos.2 p2) (inv_pos.2 p1))
    have m1 := h.exp_mem hQ hs hz
    have e1 : exp (s • (P + a • (1 : V →L[ℝ] V))) = Real.exp (s * a) • exp (s • P) := by
      have e2 : s • (P + a • (1 : V →L[ℝ] V)) = algebraMap ℝ (V →L[ℝ] V) (s * a) + s • P := by
        rw [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]; abel
      rw [e2, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
        ← NormedSpace.algebraMap_exp_comm,
        ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [e1, ContinuousLinearMap.smul_apply] at m1
    have m2 := h.smul_mem m1 (inv_nonneg.2 (Real.exp_pos (s * a)).le)
    rwa [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul] at m2
  have ct : Continuous fun δ : ℝ => exp (s • (A + δ • N)) z := by
    have : Continuous fun δ : ℝ => exp (s • (A + δ • N)) :=
      NormedSpace.exp_continuous.comp (by fun_prop)
    exact this.clm_apply continuous_const
  have lim : Tendsto (fun δ : ℝ => exp (s • (A + δ • N)) z) (𝓝[>] 0) (𝓝 (exp (s • A) z)) := by
    have := (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine h.closed.mem_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact step δ hδ

/-- **The flow lemma.** If `e(A x) = 0` whenever the rule `e` is nought at the way `x`, then the
motions `exp(s A)` keep the cone, for each real `s`. -/
theorem flow_zero {A : V →L[ℝ] V} (hA : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → ⟪e, A x⟫ = 0) :
    Keeps C A := by
  intro s z hz
  rcases le_total 0 s with hs | hs
  · exact h.flow_pos (fun x hx e he h0 => (hA x hx e he h0).ge) hs hz
  · have := h.flow_pos (A := -A) (fun x hx e he h0 => by
      rw [ContinuousLinearMap.neg_apply, inner_neg_right, hA x hx e he h0, neg_zero])
      (s := -s) (by linarith) hz
    rwa [neg_smul_neg] at this


/-- **Good rules are shown.** Up to a factor a good rule is the only rule that is nought at the
way that belongs to it. -/
theorem good_shown {e : V} (he : e ∈ C') (hg : Good C e) : Shown C C' e := by
  obtain ⟨f0, p, hf, hp, hm, hk⟩ := id hg
  refine ⟨he, h.swap.good_ne hg, p, hm, by rw [real_inner_comm]; exact hp, fun g hgC hg0 => ?_⟩
  exact good_only (f0 := f0) (e1 := p)
    (fun k hk0 => (hk k hk0).imp fun M hM σ => h.swap.nn hgC (hM σ))
    (by rw [real_inner_comm]; exact hg0) (h.swap.good_ne hg)

/-- A shown rule `f` and a rule `e` that is no multiple of it are told apart by an extreme ray:
`f` is nought there and `e` is not. -/
theorem sep {f e : V} (hf : Shown C C' f) (he : e ∈ C') (hne : ¬∃ r : ℝ, e = r • f) :
    ∃ y, Ray C y ∧ ⟪f, y⟫ = 0 ∧ ⟪e, y⟫ ≠ 0 := by
  obtain ⟨hfC, -, p, hp, hp0, honly⟩ := hf
  by_contra H
  push Not at H
  have := h.face_span (x := f) hfC (innerSL ℝ e) (fun y hy hy0 => by
    rw [innerSL_apply_apply]; exact H y hy hy0) p hp hp0
  rw [innerSL_apply_apply] at this
  exact hne (honly e he this)

end TwoCones
end JustQuantum.Lists
