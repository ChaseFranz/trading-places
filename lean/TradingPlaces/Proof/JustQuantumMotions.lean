import TradingPlaces.Proof.JustQuantumNumber
import TradingPlaces.Proof.JustQuantumLimit
import TradingPlaces.Proof.JustQuantumPairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Just the quantum things, second joint, part 13: the motions, and `c = 0` (part 2)

What is proved: a list of rules leaves `Data` (`data_of_list`): `J(x^y)(e,f)` is nought
whenever the rule `e` is nought at the way `x`. No bound for pairs of rules outside the list is
used.

The way. The first joint gives a number for each extreme ray and each good rule that is nought
there. It is one number `c` (`JustQuantumNumber.lean`), and then `J(x^y)(e,f) = c e(y) f(x)` for
all ways `x` and all rules `e` that are nought there (`JustQuantumLimit.lean`). So for
`J0 = J + c` all these values are nought, and `J0 J0 = 2 c J0 - (1 + c^2)`: this is `Core`, and
the scaling lemma holds. Last, `c = 0`: on a tangent direction the bounded motion of `D0(x,e)`
turns and grows like `exp(c s)`. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace Topology
open NormedSpace (exp)
open Filter

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V} {J J' : Four V}

attribute [local instance] ratAlg

/-- There is a four-linear form `J + c`, where `1` stands for `x^y`. -/
theorem exists_J0 (J : Four V) (c : ℝ) : ∃ J0 : Four V, ∀ x y e f,
    J0 x y e f = J x y e f + c * (⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫) :=
  mk4 (fun x y e f => J x y e f + c * (⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫))
    (fun _ _ _ _ _ => by
      simp only [map_add, ContinuousLinearMap.add_apply, inner_add_right]; ring)
    (fun _ _ _ _ _ => by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, inner_smul_right]; ring)
    (fun _ _ _ _ _ => by
      simp only [map_add, ContinuousLinearMap.add_apply, inner_add_right]; ring)
    (fun _ _ _ _ _ => by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, inner_smul_right]; ring)
    (fun _ _ _ _ _ => by
      simp only [map_add, ContinuousLinearMap.add_apply, inner_add_left]; ring)
    (fun _ _ _ _ _ => by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, inner_smul_left,
        RCLike.conj_to_real]; ring)
    (fun _ _ _ _ _ => by simp only [map_add, inner_add_left]; ring)
    (fun _ _ _ _ _ => by
      simp only [map_smul, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]; ring)

/-- The sum over the basis with `x^y` in the first place. -/
theorem sum_left (M : Four V) (x y e f : V) :
    ∑ i, ∑ j, (⟪bas V i, x⟫ * ⟪bas V j, y⟫ - ⟪bas V i, y⟫ * ⟪bas V j, x⟫) * M (bas V i)
      (bas V j) e f
      = M x y e f - M y x e f := by
  rw [← ex12 M x y e f, ← ex12 M y x e f, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The sum over the basis with `e^f` in the last place. -/
theorem sum_right (M : Four V) (x y e f : V) :
    ∑ i, ∑ j, M x y (bas V i) (bas V j) * (⟪e, bas V i⟫ * ⟪f, bas V j⟫ - ⟪e, bas V j⟫ * ⟪f,
      bas V i⟫)
      = M x y e f - M x y f e := by
  rw [← ex34 M x y e f, ← ex34 M x y f e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (bas V i) e, real_inner_comm (bas V j) f, real_inner_comm (bas V i) f,
    real_inner_comm (bas V j) e]
  ring

namespace Signs

variable (h : Signs C C' J J')
include h

/-- One number for all ways `x` of the cone and all rules `e` of the dual cone that are nought
there. -/
theorem exists_const_all (hz : EachZero C C' J) :
    ∃ c : ℝ, ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → Zp J x e c := by
  obtain ⟨c, hc⟩ := h.exists_const hz
  have A : ∀ x ∈ C, ∀ e ∈ C', Good C e → ⟪e, x⟫ = 0 → Zp J x e c := by
    intro x hx e he ge h0 y f
    let L : V →L[ℝ] ℝ := (((J.flip y).flip e).flip f) - (c * ⟪e, y⟫) • innerSL ℝ f
    have hL : ∀ x, L x = J x y e f - c * ⟪e, y⟫ * ⟪f, x⟫ := fun x => by simp [L]
    have := h.toTwoCones.face_span (x := e) he L (fun z rz hz0 => by
      rw [hL, hc z e rz he ge hz0 y f]; ring) x hx h0
    rw [hL] at this
    linarith
  refine ⟨c, fun x hx e he h0 y f => ?_⟩
  let L : V →L[ℝ] V →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) ℝ) (ContinuousLinearMap.apply ℝ ℝ f)).comp
      (J.flip y)
      - (c • innerSL ℝ f).smulRight (innerSL ℝ y)
  have hL : ∀ x e, L x e = J x y e f - c * ⟪e, y⟫ * ⟪f, x⟫ := fun x e => by
    show J x y e f - ((c * ⟪f, x⟫) * ⟪y, e⟫) = _
    rw [real_inner_comm e y]; ring
  have := h.toTwoCones.from_good L (fun x hx e he ge h0 => by
    rw [hL, A x hx e he ge h0 y f]; ring) x hx e he h0
  rw [hL] at this
  linarith

/-- For `J0 = J + c` all zero pairs give nought, and `J0 J0 = 2 c J0 - (1 + c^2)`. -/
theorem core_of_const {c : ℝ} (hc : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → Zp J x e c) {J0 : Four V}
    (h0 : ∀ x y e f, J0 x y e f = J x y e f + c * (⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫)) :
    Core C C' J0 c where
  toTwoCones := h.toTwoCones
  skew x y e f := by rw [h0, h0, h.skew]; ring
  skew' x y e f := by rw [h0, h0, h.skew']; ring
  sq x y e f := by
    obtain ⟨I, hI⟩ := exists_J0 (0 : Four V) 1
    have hI' : ∀ x y e f, I x y e f = ⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫ := fun x y e f => by
      rw [hI]; simp
    have s1 := sum_right J x y e f
    have s2 := sum_left J x y e f
    have s3 := sum_left I x y e f
    have e1 : ∑ i, ∑ j, J0 x y (bas V i) (bas V j) * J0 (bas V i) (bas V j) e f
        = ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f
          + c * ∑ i, ∑ j, J x y (bas V i) (bas V j)
              * (⟪e, bas V i⟫ * ⟪f, bas V j⟫ - ⟪e, bas V j⟫ * ⟪f, bas V i⟫)
          + c * ∑ i, ∑ j, (⟪bas V i, x⟫ * ⟪bas V j, y⟫ - ⟪bas V i, y⟫ * ⟪bas V j, x⟫)
              * J (bas V i) (bas V j) e f
          + c ^ 2 * ∑ i, ∑ j, (⟪bas V i, x⟫ * ⟪bas V j, y⟫ - ⟪bas V i, y⟫ * ⟪bas V j, x⟫)
              * I (bas V i) (bas V j) e f := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [h0, h0, hI']
      ring
    rw [e1, h.sq, s1, s2, s3, hI', hI', h0, h.skew x y, h.skew' x y e f]
    ring
  zero x hx e he h1 y f := by rw [h0, hc x hx e he h1 y f, h1]; ring

/-- **The scaling lemma for `J`.** Let `J(x^y)(e,f) = c e(y) f(x)` whenever the rule `e` is nought
at the way `x`. Then for a good ray `x` and a map `A` whose motions keep the cone,
`J(x ^ A x)(k1,k2) = 0` for all `k1`, `k2` that are nought at `x`. -/
theorem scaling {c : ℝ} (hc : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → Zp J x e c) {x : V} (hx : x ∈ C)
    (hg : Good C' x) {A : V →L[ℝ] V} (hA : Keeps C A) {k1 k2 : V} (h1 : ⟪k1, x⟫ = 0)
    (h2 : ⟪k2, x⟫ = 0) : J x (A x) k1 k2 = 0 := by
  obtain ⟨J0, h0⟩ := exists_J0 J c
  have := (h.core_of_const hc h0).scaling hx hg hA h1 h2
  rw [h0, h1, h2] at this
  linarith

omit h in
/-- `D(y,f)` for `J + c`. -/
noncomputable def D0 (J : Four V) (c : ℝ) (y f : V) : V →L[ℝ] V :=
  D J y f + c • (⟪f, y⟫ • (1 : V →L[ℝ] V) - (innerSL ℝ f).smulRight y)

omit h in
theorem inner_D0 (J : Four V) (c : ℝ) (y f x e : V) :
    ⟪e, D0 J c y f x⟫ = J x y e f + c * (⟪f, y⟫ * ⟪e, x⟫ - ⟪f, x⟫ * ⟪e, y⟫) := by
  simp only [D0, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
    inner_sub_right, inner_D]

/-- The motions of `D0(y,f)` keep the cone. -/
theorem keeps0 {c : ℝ} (hc : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → Zp J x e c) (y f : V) :
    Keeps C (D0 J c y f) := by
  refine h.toTwoCones.flow_zero fun x hx e he h0 => ?_
  rw [inner_D0, hc x hx e he h0 y f, h0]; ring

/-- **The number is nought.** If the space has dimension two or more, and
`J(x^y)(e,f) = c e(y) f(x)` whenever the rule `e` is nought at the way `x`, then `c = 0`. For on a
tangent direction the bounded motion of `D0(x,e)` turns and grows like `exp(c s)`. -/
theorem const_zero (h2 : 2 ≤ Module.finrank ℝ V) {c : ℝ}
    (hc : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → Zp J x e c) : c = 0 := by
  have nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  obtain ⟨x, hx, gx, -⟩ := h.swap.exists_rule_ne hv0
  have hx0 := h.toTwoCones.good_ne gx
  obtain ⟨u, hu, r, hr, low⟩ := h.toTwoCones.low
  have pu : 0 < ⟪u, x⟫ := TwoCones.pos_of_low hr (low x hx) hx0
  obtain ⟨e, he⟩ : ∃ e : V, e = (⟪u, x⟫)⁻¹ • u := ⟨_, rfl⟩
  have ex : ⟪e, x⟫ = 1 := by
    rw [he, inner_smul_left]
    simp only [RCLike.conj_to_real]
    exact inv_mul_cancel₀ pu.ne'
  -- a tangent direction
  have tan : ∃ t ∈ T J x, ⟪e, t⟫ = 0 ∧ t ≠ 0 := by
    by_contra H
    push Not at H
    have xT : x ∈ T J x := fun k1 k2 _ _ => h.self x k1 k2
    have only : ∀ y f, D0 J c y f x = ⟪e, D0 J c y f x⟫ • x := by
      intro y f
      have m : D0 J c y f x ∈ T J x := fun k1 k2 h1 h2 => h.scaling hc hx gx (h.keeps0 hc y f) h1 h2
      have := H _ (Submodule.sub_mem _ m (Submodule.smul_mem _ ⟪e, D0 J c y f x⟫ xT)) (by
        rw [inner_sub_right, inner_smul_right, ex]; ring)
      exact sub_eq_zero.1 this
    have f1 : ∀ y g f, ⟪f, x⟫ ≠ 0 → J x y g f = c * (⟪f, x⟫ * ⟪g, y⟫ - ⟪f, y⟫ * ⟪g, x⟫) := by
      intro y g f hfx
      have a1 := congrArg (fun z => ⟪f, z⟫) (only y f)
      simp only [inner_smul_right] at a1
      rw [inner_D0 J c y f x f, h.self'] at a1
      have a2 : ⟪e, D0 J c y f x⟫ = 0 := by
        have : ⟪e, D0 J c y f x⟫ * ⟪f, x⟫ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hfx
      have a3 := congrArg (fun z => ⟪g, z⟫) (only y f)
      simp only [inner_smul_right] at a3
      rw [a2, inner_D0] at a3
      linarith
    have f2 : ∀ y g f, J x y g f = c * (⟪f, x⟫ * ⟪g, y⟫ - ⟪f, y⟫ * ⟪g, x⟫) := by
      intro y g f
      by_cases hfx : ⟪f, x⟫ = 0
      · have b1 := f1 y g (f + e) (by rw [inner_add_left, hfx, ex]; norm_num)
        have b2 := f1 y g e (by rw [ex]; norm_num)
        rw [map_add, b2, inner_add_left, inner_add_left] at b1
        linarith
      · exact f1 y g f hfx
    have line : ∀ y : V, ∃ a : ℝ, a • x = y := by
      intro y
      refine ⟨⟪e, y⟫, inner_ext' fun f => ?_⟩
      have tw := h.twice (x := x) (t := y) (t' := (-c) • y) (fun g k => by
        rw [f2, inner_smul_right, inner_smul_right]; ring) e f
      rw [map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, f2,
        ex] at tw
      rw [inner_smul_right]
      have : (c ^ 2 + 1) * (⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · nlinarith [sq_nonneg c]
      · linarith
    have := finrank_le_one x line
    omega
  obtain ⟨t, ht, et, t0⟩ := tan
  set K := D J x e with hK
  set K0 := D0 J c x e with hK0
  have K0z : ∀ z, K0 z = K z + c • (z - ⟪e, z⟫ • x) := by
    intro z
    simp [hK0, hK, D0, ex]
  have form : ∀ g k, J x t g k = ⟪g, x⟫ * ⟪k, K t⟫ - ⟪k, x⟫ * ⟪g, K t⟫ := by
    intro g k
    have a1 : ⟪g - ⟪g, x⟫ • e, x⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, ex]; simp
    have a2 : ⟪k - ⟪k, x⟫ • e, x⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, ex]; simp
    have a3 := ht _ _ a1 a2
    have a4 : J x t g e = - ⟪g, K t⟫ := by rw [hK, inner_D, h.skew t x]
    have a5 : J x t e k = ⟪k, K t⟫ := by rw [hK, inner_D, h.skew x t, h.skew' x t e k, neg_neg]
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, h.self', a4, a5] at a3
    linarith
  have eKt : ⟪e, K t⟫ = 0 := by rw [hK, inner_D, h.self']
  have KKt : K (K t) = - t := by
    refine inner_ext' fun g => ?_
    have a1 := h.twice form g e
    rw [hK, inner_D, h.skew, ← hK, a1, ex, et, inner_neg_right]
    ring
  have d1 : K0 t = K t + c • t := by rw [K0z, et]; simp
  have d2 : K0 (K t) = - t + c • K t := by rw [K0z, KKt, eKt]; simp
  -- the flow on `t`
  set w : ℝ → V := fun s => Real.exp (c * s) • (Real.cos s • t + Real.sin s • K t) with hw
  have dw : ∀ s, HasDerivAt w (K0 (w s)) s := by
    intro s
    have a1 : HasDerivAt (fun s : ℝ => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
      have := ((hasDerivAt_id s).const_mul c).exp
      simpa using this
    have a2 : HasDerivAt (fun s : ℝ => Real.cos s • t + Real.sin s • K t)
        ((-Real.sin s) • t + Real.cos s • K t) s :=
      ((Real.hasDerivAt_cos s).smul_const t).add ((Real.hasDerivAt_sin s).smul_const (K t))
    have a3 := a1.smul a2
    have a4 : K0 (w s) = Real.exp (c * s) • ((-Real.sin s) • t + Real.cos s • K t)
        + (Real.exp (c * s) * c) • (Real.cos s • t + Real.sin s • K t) := by
      simp only [hw, map_smul, map_add, d1, d2]
      module
    rw [a4]
    exact a3
  have sol : ∀ s, exp (s • K0) t = w s := by
    intro s
    have dG : ∀ s, HasDerivAt (fun s : ℝ => exp ((-s) • K0) (w s)) 0 s := by
      intro s
      have b1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) K0 (-s)).scomp s (hasDerivAt_neg s)
      have b2 := b1.clm_apply (dw s)
      have b3 : ((-1 : ℝ) • (exp (-s • K0) * K0)) (w s) + (exp ((-s) • K0)) (K0 (w s)) = 0 := by
        simp
      simp only [Function.comp_def] at b2
      rw [b3] at b2
      exact b2
    have cst := is_const_of_deriv_eq_zero (f := fun s : ℝ => exp ((-s) • K0) (w s))
      (fun s => (dG s).differentiableAt) (fun s => (dG s).deriv) s 0
    have w0 : w 0 = t := by simp [hw]
    simp only [neg_zero, JustQuantum.Lists.flow_zero, w0] at cst
    rw [← cst, flow_inv_apply']
  -- the flow is bounded
  have keepK : Keeps C K0 := h.keeps0 hc x e
  have eK0 : ∀ z, ⟪e, K0 z⟫ = 0 := by
    intro z
    rw [hK0, inner_D0, h.self']; ring
  have eflow : ∀ (z : V) (s : ℝ), ⟪e, exp (s • K0) z⟫ = ⟪e, z⟫ := by
    intro z s
    have dE : ∀ s, HasDerivAt (fun s : ℝ => ⟪e, exp (s • K0) z⟫) 0 s := by
      intro s
      have b1 := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s (flow_deriv K0 z s)
      have cm : exp (s • K0) (K0 z) = K0 (exp (s • K0) z) := by
        have : Commute (exp (s • K0)) K0 := ((Commute.refl K0).smul_left s).exp_left
        exact congrArg (fun B : V →L[ℝ] V => B z) this.eq
      rw [cm, innerSL_apply_apply, eK0] at b1
      exact b1
    have cst := is_const_of_deriv_eq_zero (f := fun s : ℝ => ⟪e, exp (s • K0) z⟫)
      (fun s => (dE s).differentiableAt) (fun s => (dE s).deriv) s 0
    simpa [JustQuantum.Lists.flow_zero] using cst
  have uflow : ∀ z ∈ C, ∀ s : ℝ, ‖exp (s • K0) z‖ ≤ ⟪u, z⟫ / r := by
    intro z hz s
    have b1 := low _ (keepK s z hz)
    have b2 : ⟪u, exp (s • K0) z⟫ = ⟪u, z⟫ := by
      have b3 := eflow z s
      rw [he, inner_smul_left, inner_smul_left] at b3
      simp only [RCLike.conj_to_real] at b3
      exact mul_left_cancel₀ (inv_ne_zero pu.ne') b3
    rw [b2] at b1
    rw [le_div_iff₀ hr]; linarith
  obtain ⟨u0, hu0, q, hq, ball⟩ := h.toTwoCones.fat
  have tn : 0 < ‖t‖ := norm_pos_iff.2 t0
  have m1 : u0 + (q / ‖t‖) • t ∈ C := by
    apply ball
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ tn.ne']
  set B : ℝ := ⟪u, u0 + (q / ‖t‖) • t⟫ / r + ⟪u, u0⟫ / r with hB
  have bd : ∀ s : ℝ, q / ‖t‖ * ‖exp (s • K0) t‖ ≤ B := by
    intro s
    have b1 := uflow _ m1 s
    have b2 := uflow _ hu0 s
    have b3 : (q / ‖t‖) • exp (s • K0) t
        = exp (s • K0) (u0 + (q / ‖t‖) • t) - exp (s • K0) u0 := by
      rw [map_add, map_smul, add_sub_cancel_left]
    have b4 := congrArg norm b3
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at b4
    rw [b4, hB]
    exact (norm_sub_le _ _).trans (add_le_add b1 b2)
  have grow : ∀ m : ℤ, q * Real.exp (c * (m * (2 * Real.pi))) ≤ B := by
    intro m
    have b1 := bd (m * (2 * Real.pi))
    have b2 : w (m * (2 * Real.pi)) = Real.exp (c * (m * (2 * Real.pi))) • t := by
      have s0 : Real.sin (m * (2 * Real.pi)) = 0 := by
        have := Real.sin_int_mul_pi (2 * m)
        rw [← this]; push_cast; congr 1; ring
      simp only [hw, Real.cos_int_mul_two_pi, s0, one_smul, zero_smul, add_zero]
    rw [sol, b2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at b1
    have b3 : q / ‖t‖ * (Real.exp (c * (m * (2 * Real.pi))) * ‖t‖)
        = q * Real.exp (c * (m * (2 * Real.pi))) := by field_simp
    rwa [b3] at b1
  by_contra hne
  have big : ∀ R : ℝ, ∃ m : ℤ, R < c * (m * (2 * Real.pi)) := by
    intro R
    have pp : 0 < 2 * Real.pi := by positivity
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨m, hm⟩ := exists_int_lt (R / (c * (2 * Real.pi)))
      refine ⟨m, ?_⟩
      have := (lt_div_iff_of_neg (mul_neg_of_neg_of_pos hneg pp)).1 hm
      linarith
    · obtain ⟨m, hm⟩ := exists_int_gt (R / (c * (2 * Real.pi)))
      refine ⟨m, ?_⟩
      have := (div_lt_iff₀ (mul_pos hpos pp)).1 hm
      linarith
  obtain ⟨m, hm⟩ := big (B / q)
  have g1 := grow m
  have g2 := Real.add_one_le_exp (c * (m * (2 * Real.pi)))
  have g3 : B < q * (c * (m * (2 * Real.pi))) := by
    have := (div_lt_iff₀ hq).1 hm
    linarith
  have g4 := mul_le_mul_of_nonneg_left g2 hq.le
  nlinarith

/-- **From the numbers to the data.** Two dual cones in a space of dimension two or more, the laws
of sign, and a number for each extreme ray and each good rule that is nought there: then
`J(x^y)(e,f)` is nought whenever the rule `e` is nought at the way `x`. -/
theorem toData (h2 : 2 ≤ Module.finrank ℝ V) (hz : EachZero C C' J) : Data C C' J J' := by
  obtain ⟨c, hc⟩ := h.exists_const_all hz
  obtain rfl := h.const_zero h2 hc
  exact ⟨h, fun x hx e he h0 y f => by rw [hc x hx e he h0 y f]; ring⟩

end Signs

/-- **From a list of rules to the data.** If the first joint holds, for good rules at least, then
two dual cones in a space of dimension two or more with a list of rules as in `WithList` have:
`J(x^y)(e,f)` is nought whenever the rule `e` is nought at the way `x`. -/
theorem data_of_list (one_zero : OneZeroGood)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C C' F : Set V} {J J' : Four V} (h : WithList C C' F J J')
    (h2 : 2 ≤ Module.finrank ℝ V) : Data C C' J J' :=
  (signs_of_list h).toData h2 (one_zero V C C' F J J' h)

end JustQuantum.Lists
