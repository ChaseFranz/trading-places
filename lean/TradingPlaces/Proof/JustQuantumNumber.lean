import TradingPlaces.Proof.JustQuantumDual

/-!
# Just the quantum things, second joint, part 7: one number (part 2)

`EachZero` says what is used of the first joint: for each extreme ray `x` of the cone and each
good rule `e` that is nought at `x` there is a number `c` with `J(x^y)(e,f) = c e(y) f(x)` for all
`y` and `f`. What is proved here: it is one and the same number for all extreme rays and all good
rules (`exists_const`).

The way. If `(x,e)` has the number `c`, `(y,f)` the number `c'`, and neither `e(y)` nor `f(x)` is
nought, then `c = c'`, for `J` changes its sign at each trade (`link`). For two extreme rays there
is a good rule that is nought at neither of them; or else `x^x'` would be an eigenvector of `J`
with a real eigenvalue, but `J J = -1` (`two_rules`). Shown rules that are no multiples of each
other are told apart by extreme rays (`TwoCones.sep`). So all numbers are linked. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V} {J J' : Four V}

/-- What is used of the first joint: for each extreme ray `x` and each good rule `e` that is
nought at `x` there is a number `c` with `J(x^y)(e,f) = c e(y) f(x)` for all `y` and `f`. (Good
rules are shown.) -/
def EachZero (C C' : Set V) (J : Four V) : Prop :=
  ∀ x e : V, Ray C x → e ∈ C' → Good C e → ⟪e, x⟫ = 0 → ∃ c : ℝ, Zp J x e c

/-- **What is used of the first joint.** It is `OneZero` for good rules only: for each `WithList`,
each extreme ray `x` of the cone and each good rule `e` that is nought at `x` there is a number
`c` with `J(x^y)(e,f) = c e(y) f(x)` for all `y` and `f`. -/
def OneZeroGood : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C C' F : Set V) (J J' : Four V), WithList C C' F J J' → EachZero C C' J

/-- The first joint gives what is used of it, for good rules are shown. -/
theorem good_of_one_zero (one_zero : OneZero) : OneZeroGood :=
  fun V _ _ _ C C' F J J' h x e hx he ge h0 =>
    one_zero V C C' F J J' h x e hx ((signs_of_list h).toTwoCones.good_shown he ge) h0

namespace Signs

variable (h : Signs C C' J J')
include h

/-- Two zero pairs that are linked have the same number. -/
theorem link {x e y f : V} {c c' : ℝ} (h1 : Zp J x e c) (h2 : Zp J y f c') (n1 : ⟪e, y⟫ ≠ 0)
    (n2 : ⟪f, x⟫ ≠ 0) : c = c' := by
  have a1 := h1 y f
  have a2 := h2 x e
  rw [h.skew x y f e, h.skew' x y e f, neg_neg, a1] at a2
  have : (c - c') * (⟪e, y⟫ * ⟪f, x⟫) = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · linarith
  · exact absurd h3 (mul_ne_zero n1 n2)

/-- For each vector other than nought there is a good rule that is not nought there. -/
theorem exists_rule_ne {x : V} (hx : x ≠ 0) : ∃ f ∈ C', Good C f ∧ ⟪f, x⟫ ≠ 0 := by
  by_contra H
  push Not at H
  exact hx (h.toTwoCones.swap.good_spans fun f hf gf => by rw [real_inner_comm]; exact H f hf gf)

variable (hz : EachZero C C' J)
include hz

/-- For two extreme rays there is a good rule that is nought at neither. -/
theorem two_rules {x x' : V} (hx : Ray C x) (hx' : Ray C x') :
    ∃ f ∈ C', Good C f ∧ ⟪f, x⟫ ≠ 0 ∧ ⟪f, x'⟫ ≠ 0 := by
  by_contra H
  push Not at H
  obtain ⟨f1, hf1, g1, n1⟩ := h.exists_rule_ne hx.2.1
  obtain ⟨f2, hf2, g2, n2⟩ := h.exists_rule_ne hx'.2.1
  have z1 : ⟪f1, x'⟫ = 0 := H f1 hf1 g1 n1
  have z2 : ⟪f2, x⟫ = 0 := by
    by_contra hne
    exact n2 (H f2 hf2 g2 hne)
  obtain ⟨c1, hc1⟩ := hz x' f1 hx' hf1 g1 z1
  obtain ⟨c2, hc2⟩ := hz x f2 hx hf2 g2 z2
  have c12 : c2 = c1 := h.link hc2 hc1 n2 n1
  have cl : ∀ f ∈ C', Good C f → ∀ g,
      J x x' f g = c2 * (⟪f, x'⟫ * ⟪g, x⟫ - ⟪f, x⟫ * ⟪g, x'⟫) := by
    intro f hf gf g
    by_cases h0 : ⟪f, x⟫ = 0
    · obtain ⟨c, hc⟩ := hz x f hx hf gf h0
      by_cases h0' : ⟪f, x'⟫ = 0
      · rw [hc x' g, h0, h0']; ring
      · have : c = c1 := h.link hc hc1 h0' n1
        rw [hc x' g, h0, this, ← c12]; ring
    · have h0' := H f hf gf h0
      obtain ⟨c, hc⟩ := hz x' f hx' hf gf h0'
      have : c = c2 := h.link hc hc2 h0 n2
      rw [h.skew x' x, hc x g, h0', this]; ring
  have all : ∀ f g, J x x' f g = c2 * (⟪f, x'⟫ * ⟪g, x⟫ - ⟪f, x⟫ * ⟪g, x'⟫) := by
    intro f g
    have hw : D J x' g x - c2 • (⟪g, x⟫ • x' - ⟪g, x'⟫ • x) = 0 := by
      refine h.toTwoCones.swap.good_spans fun f hf gf => ?_
      rw [real_inner_comm, inner_sub_right, inner_D, cl f hf gf g, inner_smul_right,
        inner_sub_right,
        inner_smul_right, inner_smul_right]
      ring
    have := congrArg (fun z => ⟪f, z⟫) hw
    simp only [inner_sub_right, inner_smul_right, inner_D, inner_zero_right] at this
    linarith
  have tw := h.twice (x := x) (t := x') (t' := (-c2) • x') (fun g k => by
    rw [all, inner_smul_right, inner_smul_right]; ring) f1 f2
  rw [map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, all,
    z1, z2] at tw
  have : (c2 ^ 2 + 1) * (⟪f1, x⟫ * ⟪f2, x'⟫) = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · nlinarith [sq_nonneg c2]
  · exact mul_ne_zero n1 n2 h3

/-- For one rule the number is the same at all extreme rays where the rule is nought. -/
theorem same_rule {x x' e : V} {c c' : ℝ} (hx : Ray C x) (hx' : Ray C x') (he : e ∈ C')
    (h0 : ⟪e, x⟫ = 0) (h1 : Zp J x e c) (h1' : Zp J x' e c') (e0 : e ≠ 0) : c = c' := by
  obtain ⟨f, hf, gf, fx, fx'⟩ := h.two_rules hz hx hx'
  have sf := h.toTwoCones.good_shown hf gf
  obtain ⟨y, ry, fy, ey⟩ := h.toTwoCones.sep sf he (by
    rintro ⟨r, rfl⟩
    rw [inner_smul_left] at h0
    have : r = 0 := by simpa using (mul_eq_zero.1 h0).resolve_right fx
    exact e0 (by rw [this, zero_smul]))
  obtain ⟨c3, hc3⟩ := hz y f ry hf gf fy
  rw [h.link h1 hc3 ey fx, h.link h1' hc3 ey fx']

/-- **One number** for all extreme rays and all good rules that are nought there. -/
theorem exists_const :
    ∃ c : ℝ, ∀ x e, Ray C x → e ∈ C' → Good C e → ⟪e, x⟫ = 0 → Zp J x e c := by
  by_cases H : ∃ x e, Ray C x ∧ e ∈ C' ∧ Good C e ∧ ⟪e, x⟫ = 0
  · obtain ⟨x, e, rx, he, ge, h0⟩ := H
    have se := h.toTwoCones.good_shown he ge
    obtain ⟨c, hc⟩ := hz x e rx he ge h0
    refine ⟨c, fun y f ry hf gf h0' => ?_⟩
    have sf := h.toTwoCones.good_shown hf gf
    obtain ⟨c', hc'⟩ := hz y f ry hf gf h0'
    suffices c = c' by rwa [this]
    by_cases M : ∃ r : ℝ, f = r • e
    · obtain ⟨r, rfl⟩ := M
      have r0 : r ≠ 0 := by
        rintro rfl
        exact sf.2.1 (zero_smul _ _)
      have ey : ⟪e, y⟫ = 0 := by
        rw [inner_smul_left] at h0'
        exact (mul_eq_zero.1 h0').resolve_left (by simpa using r0)
      have hc2 : Zp J y e c' := fun z g => by
        have := hc' z g
        rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, inner_smul_left] at this
        simp only [RCLike.conj_to_real] at this
        exact mul_left_cancel₀ r0 (by linarith)
      exact h.same_rule hz rx ry he h0 hc hc2 se.2.1
    · obtain ⟨y1, ry1, ey1, fy1⟩ := h.toTwoCones.sep se hf M
      obtain ⟨x1, rx1, fx1, ex1⟩ := h.toTwoCones.sep sf he (by
        rintro ⟨r, hr⟩
        have r0 : r ≠ 0 := by
          rintro rfl
          exact se.2.1 (by rw [hr, zero_smul])
        exact M ⟨r⁻¹, by rw [hr, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩)
      obtain ⟨c1, hc1⟩ := hz y1 e ry1 he ge ey1
      obtain ⟨c2, hc2⟩ := hz x1 f rx1 hf gf fx1
      rw [h.same_rule hz rx ry1 he h0 hc hc1 se.2.1, h.link hc1 hc2 ex1 fy1,
        h.same_rule hz ry rx1 hf h0' hc' hc2 sf.2.1]
  · push Not at H
    exact ⟨0, fun x e rx he ge h0 => absurd h0 (H x e rx he ge)⟩

end Signs
end JustQuantum.Lists
