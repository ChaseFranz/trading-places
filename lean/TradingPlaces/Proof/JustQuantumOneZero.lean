import TradingPlaces.Proof.JustQuantumOneZeroD

/-!
# The first joint: one way on the rim and one rule that is nought there (part 2)

What is proved: `JustQuantum.one_zero : OneZero`, word for word as in `JustQuantumJoint.lean`.
There are two cones, each the dual of the other, both with inner points; a four-linear `J` that
changes its sign if the two things or the two rules are traded, that is minus one if done twice,
and for which no chance is below nought if the one thing is met with any rule and the other with a
rule of a list; and the rules of the list tell all. Then for each ray `x` of the cone and each
shown rule `e` that is nought at `x` there is a number `c` with `J(x^y)(e,f) = c e(y) f(x)` for
all `y` and `f`.

`OneZero.zero_of_shown` says the same with fewer conditions, those in `OneZero.Used`: it is not
needed that `J` done twice is minus one, nor the transpose `J'`, nor that the list lies in the
cone of rules.

The way (steps 1.1 to 1.5 of the argument by hand (a note that is not here)).
* The files `JustQuantumOneZeroA` to `JustQuantumOneZeroD` hold the facts on cones and steps 1.1
  to 1.3.
* Fix an inner point `u` with `e(u) = 1`, and let `W` be the linear map with
  `f(W z) = J(z^u)(e,f)`.
* Step 1.4: `W` takes the span of the face of `e` into itself. If `p` shows `e` and `z` is in the
  face, then `p + z` shows `e` as well; so step 1.3 holds for `z`, too.
* Step 1.5: for each shown rule `f` there is a number `k` with `f(W z) = k f(z)` on the span of
  the face, and `|k|` is no larger than the size `M` of `W`, unless `f` is nought there. So no
  shown rule is below nought at `M x + W x` or at `M x - W x`. The shown rules cut out the cone,
  so both are in it; they add up to `2 M x`, and `x` is a ray; so `W x` is a multiple of `x`.
-/

open scoped RealInnerProductSpace Topology
open Filter

namespace JustQuantum

namespace OneZero

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' F : Set V} {J : Four V}

/-- What the points of the cone span at which `e` is nought. -/
def faceSpan (C : Set V) (e : V) : Submodule ℝ V := Submodule.span ℝ {z | z ∈ C ∧ ⟪e, z⟫ = 0}

/-- Let `W` be a linear map that takes a subspace `S` into itself, `f` a vector and `k` a number
with `f(W z) = k f(z)` for all `z` in `S`. Then `|f(W z)|` is at most `|W| |f(z)|` for all `z` in
`S`. -/
theorem share_le (S : Submodule ℝ V) (W : V →L[ℝ] V) (hW : ∀ z ∈ S, W z ∈ S) {f : V} {k : ℝ}
    (hk : ∀ z ∈ S, ⟪f, W z⟫ = k * ⟪f, z⟫) : ∀ z ∈ S, |⟪f, W z⟫| ≤ ‖W‖ * |⟪f, z⟫| := by
  intro z hz
  -- the part of `f` in `S`
  set g : V := S.starProjection f with hg
  have hgS : g ∈ S := Submodule.starProjection_apply_mem S f
  have hfg : ∀ y ∈ S, ⟪f, y⟫ = ⟪g, y⟫ := by
    intro y hy
    have h1 := Submodule.sub_starProjection_mem_orthogonal (K := S) f
    have h2 := (Submodule.mem_orthogonal' S _).1 h1 y hy
    rw [inner_sub_left] at h2
    linarith
  rcases eq_or_ne g 0 with h0 | h0
  · have h1 : ⟪f, z⟫ = 0 := by rw [hfg z hz, h0, inner_zero_left]
    rw [hk z hz, h1]; simp
  · have hn : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
    have h1 : ⟪g, W g⟫ = k * ‖g‖ ^ 2 := by
      rw [← hfg _ (hW g hgS), hk g hgS, hfg g hgS, real_inner_self_eq_norm_sq]
    have h2 : |k| * ‖g‖ ^ 2 ≤ ‖W‖ * ‖g‖ ^ 2 := by
      calc |k| * ‖g‖ ^ 2 = |⟪g, W g⟫| := by rw [h1, abs_mul, abs_of_pos hn]
        _ ≤ ‖g‖ * ‖W g‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖g‖ * (‖W‖ * ‖g‖) := mul_le_mul_of_nonneg_left (W.le_opNorm g) (norm_nonneg _)
        _ = ‖W‖ * ‖g‖ ^ 2 := by ring
    have h3 : |k| ≤ ‖W‖ := le_of_mul_le_mul_right h2 hn
    rw [hk z hz, abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

variable (h : Used C C' F J)
include h

/-- Let two cones, a list and `J` be as in `Used`. Then for any `u` and `e` there is a linear map
`W` with `f(W z) = J(z^u)(e,f)` for all `z` and `f`. -/
theorem exists_map (u e : V) : ∃ W : V →L[ℝ] V, ∀ z f, ⟪f, W z⟫ = J z u e f :=
  ⟨-Lists.D J u e, fun z f => by
    rw [neg_apply, inner_neg_right, Lists.inner_D, h.skew', neg_neg]⟩

/-- Let two cones, a list and `J` be as in `Used`. Then for each rule `e` that is not nought there
are a point `u` of the cone and a number `r > 0` such that `e(u) = 1` and `g(u)` is at least
`r |g|` for each rule `g`. -/
theorem exists_unit {e : V} (he : e ∈ C') (he0 : e ≠ 0) : ∃ u ∈ C, ∃ r : ℝ, 0 < r ∧
    (∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫) ∧ ⟪e, u⟫ = 1 := by
  obtain ⟨u, hu, r, hr, low⟩ := (asTwo (swap h.toCones)).low
  have hpos := Lists.TwoCones.pos_of_low hr (low e he) he0
  refine ⟨(⟪u, e⟫)⁻¹ • u, smul_in h.toCones hu (inv_nonneg.2 hpos.le), (⟪u, e⟫)⁻¹ * r,
    mul_pos (inv_pos.2 hpos) hr, fun g hg => ?_, ?_⟩
  · rw [inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (low g hg) (inv_nonneg.2 hpos.le)
  · rw [inner_smul_right, real_inner_comm u e, inv_mul_cancel₀ hpos.ne']

/-- **Step 1.4.** Let two cones, a list and `J` be as in `Used`; `e` a shown rule; `u` a point
with `g(u)` at least `r |g|` for each rule `g`, for some `r > 0`, and with `e(u) = 1`; and `W` the
linear map with `f(W z) = J(z^u)(e,f)` for all `z` and `f`. Then `W` takes the span of the face of
`e` into itself. -/
theorem face_into_face {e u : V} (he : Shown C C' e) {r : ℝ} (hr : 0 < r)
    (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫) (hue : ⟪e, u⟫ = 1) {W : V →L[ℝ] V}
    (hW : ∀ z f, ⟪f, W z⟫ = J z u e f) : ∀ z ∈ faceSpan C e, W z ∈ faceSpan C e := by
  have hray := shown_ray h.toCones he
  obtain ⟨heC, -, p, hp, hep, hall⟩ := he
  -- for the points of the face: `p` and `p + z` both show `e`
  have gen : ∀ z ∈ C, ⟪e, z⟫ = 0 → W z ∈ faceSpan C e := by
    intro z hz hez
    rw [← Submodule.orthogonal_orthogonal (faceSpan C e), Submodule.mem_orthogonal]
    intro v hv
    have hv' : ∀ x ∈ C, ⟪e, x⟫ = 0 → ⟪v, x⟫ = 0 := fun x hx h0 =>
      (Submodule.mem_orthogonal' _ _).1 hv x (Submodule.subset_span ⟨hx, h0⟩)
    have h1 := new_step h hr low hray hue hp hep hall hv'
    have h2 := new_step h hr low hray hue (add_in h.toCones hp hz)
      (by rw [inner_add_right, hep, hez, add_zero])
      (fun g hg h0 => hall g hg (by
        rw [inner_add_right] at h0
        linarith [nonneg h.toCones hp hg, nonneg h.toCones hz hg])) hv'
    rw [hW]
    rw [map_add] at h2
    simp only [add_apply, h1, zero_add] at h2
    exact h2
  intro z hz
  unfold faceSpan at hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact gen z hz.1 hz.2
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ a hz

/-- Let two cones, a list and `J` be as in `Used`; `e` and `f` shown rules; `u` a point with
`g(u)` at least `r |g|` for each rule `g`, for some `r > 0`, and with `e(u) = 1`; and `W` the
linear map with `f(W z) = J(z^u)(e,f)` for all `z` and `f`. Then there is a number `k` with
`f(W z) = k f(z)` for all `z` in the span of the face of `e`. -/
theorem share {e f u : V} (he : Shown C C' e) (hf : Shown C C' f) {r : ℝ} (hr : 0 < r)
    (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫) (hue : ⟪e, u⟫ = 1) {W : V →L[ℝ] V}
    (hW : ∀ z f, ⟪f, W z⟫ = J z u e f) :
    ∃ k : ℝ, ∀ z ∈ faceSpan C e, ⟪f, W z⟫ = k * ⟪f, z⟫ := by
  have rayE := shown_ray h.toCones he
  have rayF := shown_ray h.toCones hf
  obtain ⟨hfC, hf0, q, hq, hfq, hall⟩ := hf
  have hfu : 0 < ⟪f, u⟫ := by
    rw [real_inner_comm]; exact Lists.TwoCones.pos_of_low hr (low f hfC) hf0
  by_cases heq : ⟪e, q⟫ = 0
  · -- `e` and `f` are on one ray
    obtain ⟨t, ht⟩ := hall e he.1 heq
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact he.2.1 (by rw [ht, zero_smul])
    refine ⟨0, fun z _ => ?_⟩
    have h1 := alike_zero h z u e
    nth_rewrite 2 [ht] at h1
    rw [map_smul, smul_eq_mul] at h1
    rw [hW, zero_mul]
    exact (mul_eq_zero.1 h1).resolve_left ht0
  · -- `J(z^q)(e,f)` in two ways
    refine ⟨J q u f e / (⟪f, u⟫ * ⟪e, q⟫), fun z hz => ?_⟩
    have one : J z q e f = ⟪e, q⟫ * J z u e f := by
      unfold faceSpan at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        have := split h hz.1 rayE hz.2 q u f
        rwa [hue, one_mul] at this
      | zero => simp
      | add y z _ _ hy hz =>
        rw [map_add]
        simp only [add_apply, hy, hz]
        ring
      | smul a z _ hz =>
        rw [map_smul]
        simp only [smul_apply, smul_eq_mul, hz]
        ring
    have two := split h hq rayF hfq z u e
    have same : J q z f e = J z q e f := by rw [h.skew z q, h.skew' z q e, neg_neg]
    rw [same, one] at two
    rw [hW, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hfu.ne' heq)]
    linarith

/-- **Step 1.5, and the first joint with fewer conditions.** Let two cones be each the dual of the
other, both with inner points; let `J` be four-linear and change its sign if the two things or the
two rules are traded; let the rules of a list tell all; and let `|J(x^y)(e,f)|` be at most
`e(x) f(y) + f(x) e(y)` for all `x`, `y` in the cone, each rule `e` and each `f` of the list. Then
for each ray `x` of the cone and each shown rule `e` with `e(x) = 0` there is a number `c` with
`J(x^y)(e,f) = c e(y) f(x)` for all `y` and `f`. -/
theorem zero_of_shown {x e : V} (hx : Ray C x) (he : Shown C C' e) (h0 : ⟪e, x⟫ = 0) :
    ∃ c : ℝ, Zp J x e c := by
  obtain ⟨u, hu, r, hr, low, hue⟩ := exists_unit h he.1 he.2.1
  obtain ⟨W, hW⟩ := exists_map h u e
  have hxS : x ∈ faceSpan C e := Submodule.subset_span ⟨hx.1, h0⟩
  have into := face_into_face h he hr low hue hW
  have size : ∀ f, Shown C C' f → |⟪f, W x⟫| ≤ ‖W‖ * ⟪f, x⟫ := by
    intro f hf
    obtain ⟨k, hk⟩ := share h he hf hr low hue hW
    have := share_le (faceSpan C e) W into hk x hxS
    rwa [abs_of_nonneg (nonneg h.toCones hx.1 hf.1)] at this
  have m1 : ‖W‖ • x + W x ∈ C := by
    refine shown_cut h.toCones fun f hf => ?_
    rw [inner_add_right, inner_smul_right]
    linarith [(abs_le.1 (size f hf)).1]
  have m2 : ‖W‖ • x - W x ∈ C := by
    refine shown_cut h.toCones fun f hf => ?_
    rw [inner_sub_right, inner_smul_right]
    linarith [(abs_le.1 (size f hf)).2]
  obtain ⟨t, ht⟩ := hx.2.2 _ m1 _ m2 (2 * ‖W‖) (by rw [mul_smul, two_smul]; abel)
  have hWx : W x = (t - ‖W‖) • x := by rw [sub_smul, ← ht]; abel
  refine ⟨t - ‖W‖, fun y f => ?_⟩
  have h1 := split h hx.1 (shown_ray h.toCones he) h0 y u f
  rw [hue, one_mul, ← hW, hWx, inner_smul_right] at h1
  rw [h1]; ring

end OneZero

/-- **The first joint.** Let there be two cones in a real space of finite dimension, each the dual
of the other, both with inner points, and a list of rules that tells all. Let `J` change its sign
if the two things or the two rules are traded, let it be minus one if done twice, and let no
chance be below nought if the one thing is met with any rule and the other with a rule of the
list. Then for each ray `x` of the cone and each shown rule `e` that is nought at `x` there is a
number `c` with `J(x^y)(e,f) = c e(y) f(x)` for all `y` and `f`. -/
theorem one_zero : OneZero := by
  intro V _ _ _ C C' F J J' h x e hx he h0
  exact OneZero.zero_of_shown (OneZero.used h) hx he h0

end JustQuantum
