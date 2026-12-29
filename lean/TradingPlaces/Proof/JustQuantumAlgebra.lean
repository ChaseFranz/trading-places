import TradingPlaces.Proof.JustQuantumJoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Just the quantum things, second joint, part 1: the algebra of `J` (part 2)

Rules on `V` are written as vectors, through a scalar product that plays no other part.
`J x y e f` stands for `J(x^y)(e,f)`. The structure `Signs` holds two dual cones and the laws of
sign, `J J = -1` among them; `Data` says what the first steps leave of the demands, namely also
that `J(x^y)(e,f)` is nought whenever the rule `e` is nought at the way `x`. No bound for pairs of
rules is in it. The theorems of this file are plain algebra with `J J = -1`. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace
open NormedSpace (exp)

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The motions `exp(s A)` keep the set `C`, for each real `s`. -/
def Keeps (C : Set V) (A : V →L[ℝ] V) : Prop := ∀ s : ℝ, ∀ z ∈ C, exp (s • A) z ∈ C

/-- Two cones, each the dual of the other, both with inner points. (The same as `Cones` of the
joint; the facts on it that this part needs are kept apart from those of other parts.) -/
structure TwoCones (C C' : Set V) : Prop extends Cones C C'

/-- Two dual cones and the laws of sign: `J` changes its sign if the two ways or the two rules are
traded, and done twice it is minus one. (`J'` is the transpose of `J`.) -/
structure Signs (C C' : Set V) (J J' : Four V) : Prop extends TwoCones C C' where
  tr : ∀ x y e f, J' e f x y = J x y e f
  skew : ∀ x y e f, J y x e f = - J x y e f
  skew' : ∀ x y e f, J x y f e = - J x y e f
  sq : ∀ x y e f, ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f
        = -2 * (⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫)

/-- What the first steps leave of the demands: two dual cones, the laws of sign, and `J(x^y)(e,f)`
is nought whenever the rule `e` is nought at the way `x`. -/
structure Data (C C' : Set V) (J J' : Four V) : Prop extends Signs C C' J J' where
  zero : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → ∀ y f, J x y e f = 0

/-- What a list of rules gives, with the list and the bound left out. -/
theorem signs_of_list {C C' F : Set V} {J J' : Four V} (h : WithList C C' F J J') :
    Signs C C' J J' :=
  ⟨⟨h.toCones⟩, h.tr, h.skew, h.skew', h.sq⟩

variable {C C' : Set V} {J J' : Four V}

theorem TwoCones.swap (h : TwoCones C C') : TwoCones C' C :=
  ⟨⟨h.dual', h.dual, h.fat', h.fat⟩⟩

/-- The same laws seen from the dual cone. -/
theorem Signs.swap (h : Signs C C' J J') : Signs C' C J' J where
  toTwoCones := h.toTwoCones.swap
  tr x y e f := (h.tr e f x y).symm
  skew x y e f := by rw [h.tr, h.tr, h.skew']
  skew' x y e f := by rw [h.tr, h.tr, h.skew]
  sq x y e f := by
    have := h.sq e f x y
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [h.tr, h.tr, mul_comm]]
    rw [this, real_inner_comm x e, real_inner_comm y f, real_inner_comm x f, real_inner_comm y e]
    ring

/-- The same data seen from the dual cone. -/
theorem Data.swap (h : Data C C' J J') : Data C' C J' J where
  toSigns := h.toSigns.swap
  zero x hx e he h0 y f := by
    rw [h.tr]; exact h.zero e he x hx (by rw [real_inner_comm]; exact h0) f y

section algebra

omit [FiniteDimensional ℝ V] in
theorem inner_ext' {a b : V} (h : ∀ g, ⟪g, a⟫ = ⟪g, b⟫) : a = b := ext_inner_left ℝ h

theorem expand (x : V) : ∑ i, ⟪bas V i, x⟫ • bas V i = x := by
  have := (bas V).sum_repr x
  simpa [OrthonormalBasis.repr_apply_apply] using this

/-- the map `D(y,f)`, with `⟪e, D(y,f) x⟫ = J x y e f` -/
noncomputable def D (J : Four V) (y f : V) : V →L[ℝ] V :=
  ∑ i, ContinuousLinearMap.smulRight ((((J.flip y).flip (bas V i))).flip f) (bas V i)

theorem inner_D (J : Four V) (y f x e : V) : ⟪e, D J y f x⟫ = J x y e f := by
  have h1 : D J y f x = ∑ i, J x y (bas V i) f • bas V i := by
    simp [D, ContinuousLinearMap.sum_apply]
  rw [h1, inner_sum]
  conv_rhs => rw [← expand e]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]; ring

theorem D_add (J : Four V) (y z f : V) : D J (y + z) f = D J y f + D J z f := by
  ext x; refine inner_ext' fun g => ?_
  simp [inner_D, inner_add_right]

/-- A four-linear form written out in the first two places. -/
theorem ex12 (M : Four V) (u v e f : V) :
    ∑ i, ∑ j, ⟪bas V i, u⟫ * ⟪bas V j, v⟫ * M (bas V i) (bas V j) e f = M u v e f := by
  conv_rhs => rw [← expand u, ← expand v]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A four-linear form written out in the last two places. -/
theorem ex34 (M : Four V) (u v e f : V) :
    ∑ i, ∑ j, ⟪bas V i, e⟫ * ⟪bas V j, f⟫ * M u v (bas V i) (bas V j) = M u v e f := by
  conv_rhs => rw [← expand e, ← expand f]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


namespace Signs

variable (h : Signs C C' J J')
include h

theorem self (x e f : V) : J x x e f = 0 := by
  have := h.skew x x e f; linarith

theorem self' (x y e : V) : J x y e e = 0 := by
  have := h.skew' x y e e; linarith

theorem D_swap (x y f : V) : D J y f x = - D J x f y := by
  refine inner_ext' fun g => ?_
  rw [inner_neg_right, inner_D, inner_D, h.skew]

theorem inner_D' (f y e x : V) : ⟪x, D J' f y e⟫ = J x y e f := by
  rw [inner_D, h.tr]

/-- `J` is one-to-one on the `x^y` -/
theorem inj {x y : V} (h0 : ∀ g k, J x y g k = 0) (e f : V) :
    ⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫ = 0 := by
  have := h.sq x y e f
  simp only [h0, zero_mul, Finset.sum_const_zero] at this
  linarith

/-- If `J(x^t) = x^t'`, then `J(x^t') = -x^t`. -/
theorem twice {x t t' : V} (h0 : ∀ g k, J x t g k = ⟪g, x⟫ * ⟪k, t'⟫ - ⟪k, x⟫ * ⟪g, t'⟫) (e f : V) :
    J x t' e f = -(⟪e, x⟫ * ⟪f, t⟫ - ⟪e, t⟫ * ⟪f, x⟫) := by
  have h1 := h.sq x t e f
  simp only [h0] at h1
  have h2 := ex12 J x t' e f
  have h3 := ex12 J t' x e f
  have h4 : ∑ i, ∑ j, (⟪bas V i, x⟫ * ⟪bas V j, t'⟫ - ⟪bas V j, x⟫ * ⟪bas V i, t'⟫)
      * J (bas V i) (bas V j) e f = J x t' e f - J t' x e f := by
    rw [← h2, ← h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h4, h.skew x t' e f] at h1
  linarith

/-- If `J(x^y)` lies over the subspace `T`, and `J(s^t)(g0,e0) = 0` for all `s`, `t` in `T`, then
`(x^y)(g0,e0) = 0`. -/
theorem over {x y : V} {T : Submodule ℝ V} (h0 : ∀ g ∈ Tᗮ, ∀ k, J x y g k = 0) {g0 e0 : V}
    (h1 : ∀ s ∈ T, ∀ t ∈ T, J s t g0 e0 = 0) : ⟪g0, x⟫ * ⟪e0, y⟫ - ⟪g0, y⟫ * ⟪e0, x⟫ = 0 := by
  set P : V →L[ℝ] V := T.starProjection with hP
  have hPm : ∀ v, P v ∈ T := fun v => Submodule.starProjection_apply_mem T v
  have hPo : ∀ v, v - P v ∈ Tᗮ := fun v => Submodule.sub_starProjection_mem_orthogonal v
  have hPs : ∀ u v, ⟪u, P v⟫ = ⟪P u, v⟫ := fun u v =>
    (Submodule.starProjection_isSymmetric T u v).symm
  have ha : ∀ g k, J x y g k = J x y (P g) (P k) := by
    intro g k
    have e1 : J x y g k = J x y (P g) k + J x y (g - P g) k := by simp
    have e2 : J x y (P g) k = J x y (P g) (P k) + J x y (P g) (k - P k) := by simp
    have e3 : J x y (P g) (k - P k) = 0 := by
      rw [h.skew' x y (k - P k) (P g), h0 _ (hPo k)]; simp
    rw [e1, e2, e3, h0 _ (hPo g)]; ring
  have hs := h.sq x y g0 e0
  have key : ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (bas V i) (bas V j) g0 e0
      = ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (P (bas V i)) (P (bas V j)) g0 e0 := by
    have l1 : ∀ i j, J x y (bas V i) (bas V j)
        = ∑ k, ∑ l, ⟪bas V k, P (bas V i)⟫ * ⟪bas V l, P (bas V j)⟫ * J x y (bas V k) (bas V l) :=
          by
      intro i j
      rw [ha]
      conv_lhs => rw [← expand (P (bas V i)), ← expand (P (bas V j))]
      simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have l2 : ∀ k l, J (P (bas V k)) (P (bas V l)) g0 e0
        = ∑ i, ∑ j, ⟪bas V i, P (bas V k)⟫ * ⟪bas V j, P (bas V l)⟫ * J (bas V i) (bas V j) g0 e0 :=
      fun k l => (ex12 J _ _ _ _).symm
    calc ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (bas V i) (bas V j) g0 e0
        = ∑ i, ∑ j, ∑ k, ∑ l, ⟪bas V k, P (bas V i)⟫ * ⟪bas V l, P (bas V j)⟫
            * J x y (bas V k) (bas V l) * J (bas V i) (bas V j) g0 e0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [l1 i j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ k, ∑ l, ∑ i, ∑ j, ⟪bas V k, P (bas V i)⟫ * ⟪bas V l, P (bas V j)⟫
            * J x y (bas V k) (bas V l) * J (bas V i) (bas V j) g0 e0 := by
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (P (bas V i)) (P (bas V j)) g0 e0 := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [l2 k l, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hPs (bas V k), hPs (bas V l), real_inner_comm (bas V i), real_inner_comm (bas V j)]
          ring
  rw [key] at hs
  have z : ∀ i j, J (P (bas V i)) (P (bas V j)) g0 e0 = 0 := fun i j => h1 _ (hPm _) _ (hPm _)
  simp only [z, mul_zero, Finset.sum_const_zero] at hs
  linarith

end Signs

/-- A real function of four places that is linear in each is a member of `Four V`. -/
theorem mk4 (j : V → V → V → V → ℝ)
    (a1 : ∀ x x' y e f, j (x + x') y e f = j x y e f + j x' y e f)
    (s1 : ∀ (c : ℝ) x y e f, j (c • x) y e f = c * j x y e f)
    (a2 : ∀ x y y' e f, j x (y + y') e f = j x y e f + j x y' e f)
    (s2 : ∀ (c : ℝ) x y e f, j x (c • y) e f = c * j x y e f)
    (a3 : ∀ x y e e' f, j x y (e + e') f = j x y e f + j x y e' f)
    (s3 : ∀ (c : ℝ) x y e f, j x y (c • e) f = c * j x y e f)
    (a4 : ∀ x y e f f', j x y e (f + f') = j x y e f + j x y e f')
    (s4 : ∀ (c : ℝ) x y e f, j x y e (c • f) = c * j x y e f) :
    ∃ J : Four V, ∀ x y e f, J x y e f = j x y e f := by
  let L4 : V → V → V → (V →L[ℝ] ℝ) := fun x y e => LinearMap.toContinuousLinearMap
    { toFun := j x y e, map_add' := a4 x y e, map_smul' := fun c f => s4 c x y e f }
  have h4 : ∀ x y e f, L4 x y e f = j x y e f := fun _ _ _ _ => rfl
  let L3 : V → V → (V →L[ℝ] V →L[ℝ] ℝ) := fun x y => LinearMap.toContinuousLinearMap
    { toFun := L4 x y
      map_add' := fun e e' => by ext f; simp [h4, a3]
      map_smul' := fun c e => by ext f; simp [h4, s3] }
  have h3 : ∀ x y e f, L3 x y e f = j x y e f := fun _ _ _ _ => rfl
  let L2 : V → (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := fun x => LinearMap.toContinuousLinearMap
    { toFun := L3 x
      map_add' := fun y y' => by ext e f; simp [h3, a2]
      map_smul' := fun c y => by ext e f; simp [h3, s2] }
  have h2 : ∀ x y e f, L2 x y e f = j x y e f := fun _ _ _ _ => rfl
  let L1 : Four V := LinearMap.toContinuousLinearMap
    { toFun := L2
      map_add' := fun x x' => by ext y e f; simp [h2, a1]
      map_smul' := fun c x => by ext y e f; simp [h2, s1] }
  exact ⟨L1, fun _ _ _ _ => rfl⟩

end algebra
end JustQuantum.Lists
