import TradingPlaces.Proof.JustQuantumTangent
import TradingPlaces.Proof.JustQuantumSquares

/-!
# Just the quantum things, second joint, part 6: the scaling lemma (part 2)

What is proved: `Core.scaling`. Let `x` be a good ray of the cone and `A` a map whose motions keep
the cone. Then `J(x ^ A x)(k1,k2) = 0` for all `k1`, `k2` that are nought at `x`. No bound for
pairs of rules is used, only that `J(x^y)(e,f)` is nought whenever a rule `e` is nought at the way
`x`, and that `J J = 2 c J - (1 + c^2)`.

The way. Let `e1` be the rule that belongs to the good ray `x`, and write `e.A` for the rule `e`
after `A`. For tangent maps `A`, `B`, `D` look at the number `J(x ^ A x)(e1.B, e1.D)`. It changes
its sign if two of the three maps are traded (`move`, `trade`). Now apply `J` twice to `x ^ A x`
and take the value at `(e1, e1.A)`. It is nought, for `e1` is nought at `x` and at `A x`. Written
out, it is less a sum of squares of the numbers above. So these are all nought (`squares_zero`),
and as `e1` sees each true tangent direction, the claim follows. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace Topology
open NormedSpace (exp)
open Filter

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V} {J J' : Four V} {c : ℝ}

attribute [local instance] ratAlg

/-- What is used for the scaling lemma: two dual cones, the laws of sign,
`J J = 2 c J - (1 + c^2)` with some number `c`, and that `J(x^y)(e,f)` is nought whenever the rule
`e` is nought at the way `x`. -/
structure Core (C C' : Set V) (J : Four V) (c : ℝ) : Prop extends TwoCones C C' where
  skew : ∀ x y e f, J y x e f = - J x y e f
  skew' : ∀ x y e f, J x y f e = - J x y e f
  sq : ∀ x y e f, ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f
        = 4 * c * J x y e f - 2 * (1 + c ^ 2) * (⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫)
  zero : ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → ∀ y f, J x y e f = 0

theorem Data.core (h : Data C C' J J') : Core C C' J 0 where
  toTwoCones := h.toTwoCones
  skew := h.skew
  skew' := h.skew'
  sq x y e f := by rw [h.sq]; ring
  zero := h.zero

namespace Core

variable (h : Core C C' J c)
include h

theorem self (x e f : V) : J x x e f = 0 := by
  have := h.skew x x e f; linarith

theorem self' (x y e : V) : J x y e e = 0 := by
  have := h.skew' x y e e; linarith

/-- The maps `D(y,f)` are tangent. -/
theorem D_tan (y f : V) : D J y f ∈ Tan C C' := by
  intro x hx e he h0
  rw [inner_D, h.zero x hx e he h0]

theorem D_self (x f : V) : D J x f x = 0 := inner_ext' fun g => by
  rw [inner_D, h.self, inner_zero_right]

/-- `J(x^y)(e,f)` as a value of `D(x,f)`. -/
theorem as_D (x y e f : V) : J x y e f = - ⟪e, D J x f y⟫ := by
  rw [inner_D, h.skew x y, neg_neg]

/-- **First move.** For a tangent map `A` and a rule `e` that is nought at `x`:
`J(A x ^ y)(e,f) = J(x^y)(e.A, f)`. -/
theorem move {A : V →L[ℝ] V} (hA : A ∈ Tan C C') {x e : V} (hx : x ∈ C) (he : e ∈ C')
    (h0 : ⟪e, x⟫ = 0) (y f : V) :
    J (A x) y e f = J x y (ContinuousLinearMap.adjoint A e) f := by
  have hK := h.toTwoCones.tan_iff.1 hA
  set B := ContinuousLinearMap.adjoint A with hB
  have adj : ∀ s : ℝ, ContinuousLinearMap.adjoint (exp (s • A)) = exp (s • B) := by
    intro s
    rw [hB, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      NormedSpace.star_exp, star_smul, star_trivial]
  have dneg : HasDerivAt (fun s : ℝ => exp ((-s) • B) e) (-(B e)) 0 := by
    have h3 := (flow_deriv B e (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def, NormedSpace.exp_zero] using h3
  have d1 := J.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (flow_deriv0 A x)
  have d2 := ((d1.clm_apply (hasDerivAt_const (0 : ℝ) y)).clm_apply dneg).clm_apply
    (hasDerivAt_const (0 : ℝ) f)
  have F0 : (fun s : ℝ => ((((J ∘ fun s : ℝ => exp (s • A) x) s) y) (exp ((-s) • B) e)) f)
      = fun _ => 0 := by
    funext s
    refine h.zero _ (hK s x hx) _ ?_ ?_ y f
    · rw [← adj]; exact h.toTwoCones.adj_mem hK (-s) he
    · rw [← adj, ContinuousLinearMap.adjoint_inner_left, flow_inv_apply, h0]
  rw [F0] at d2
  have d3 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique d2
  simp only [Function.comp, zero_smul, neg_zero, NormedSpace.exp_zero,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.add_apply, map_neg, map_zero, add_zero,
    ContinuousLinearMap.neg_apply] at d3
  linarith

/-- **Second move.** For tangent maps `A`, `B` and a rule `e` that is nought at `x`:
`J(x ^ A x)(e.B, k) = - J(x ^ B x)(e.A, k)`. -/
theorem trade {A B : V →L[ℝ] V} (hA : A ∈ Tan C C') (hB : B ∈ Tan C C') {x e : V} (hx : x ∈ C)
    (he : e ∈ C') (h0 : ⟪e, x⟫ = 0) (k : V) :
    J x (A x) (ContinuousLinearMap.adjoint B e) k = - J x (B x)
      (ContinuousLinearMap.adjoint A e) k := by
  have hK := h.D_tan x k
  have Kx := h.D_self x k
  have eK : ∀ z, ⟪e, D J x k z⟫ = 0 := fun z => by
    rw [inner_D, h.skew, h.zero x hx e he h0, neg_zero]
  have s1 := h.toTwoCones.tan_symm hA (h.toTwoCones.tan_bracket hK hB) hx he h0
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, Kx, map_zero, sub_zero,
    inner_sub_right, eK, zero_sub] at s1
  rw [h.as_D, h.as_D x (B x), ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, s1, neg_neg]

/-- `D(x,g)(A x)` is `S x` for the tangent map `S = [D(x,g), A]`. -/
theorem D_as_tan {A : V →L[ℝ] V} (hA : A ∈ Tan C C') (x g : V) :
    ∃ S ∈ Tan C C', S x = D J x g (A x) :=
  ⟨_, h.toTwoCones.tan_bracket (h.D_tan x g) hA, by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, h.D_self, map_zero,
      sub_zero]⟩

/-- **The scaling lemma.** For a good ray `x` of `C` and a map `A` whose motions keep `C`,
`J(x ^ A x)(k1,k2) = 0` for all `k1`, `k2` that are nought at `x`. No bound for pairs of rules is
used. -/
theorem scaling {x : V} (hx : x ∈ C) (hg : Good C' x) {A : V →L[ℝ] V} (hK : Keeps C A) {k1 k2 : V}
    (h1 : ⟪k1, x⟫ = 0) (h2 : ⟪k2, x⟫ = 0) : J x (A x) k1 k2 = 0 := by
  have hA := h.toTwoCones.tan_iff.2 hK
  obtain ⟨f0, e1, -, he, hm, hk⟩ := hg
  -- the tangent directions at `x`, and the projection onto them
  let T : Submodule ℝ V := (Tan C C').map (ContinuousLinearMap.apply ℝ V x).toLinearMap
  have memT : ∀ t, t ∈ T ↔ ∃ B ∈ Tan C C', B x = t := fun t => Submodule.mem_map
  obtain ⟨P, hP⟩ : ∃ P : V →L[ℝ] V, P = T.starProjection := ⟨_, rfl⟩
  have hPm : ∀ v, P v ∈ T := fun v => by rw [hP]; exact Submodule.starProjection_apply_mem T v
  have hPo : ∀ v, v - P v ∈ Tᗮ := fun v => by
    rw [hP]; exact Submodule.sub_starProjection_mem_orthogonal v
  have hPs : ∀ u v, ⟪u, P v⟫ = ⟪P u, v⟫ := fun u v => by
    rw [hP]; exact (Submodule.starProjection_isSymmetric T u v).symm
  have hPi : ∀ t ∈ T, P t = t := fun t ht => by
    rw [hP]; exact Submodule.starProjection_eq_self_iff.2 ht
  choose a ha hax using fun i => (memT _).1 (hPm (bas V i))
  -- `J(x ^ A x)` sees only the tangent directions
  obtain ⟨w, hw⟩ : ∃ w : V →L[ℝ] V →L[ℝ] ℝ, w = J x (A x) := ⟨_, rfl⟩
  have w0 : ∀ g ∈ Tᗮ, ∀ k, w g k = 0 := by
    intro g hgT k
    obtain ⟨S, hS, hSx⟩ := h.D_as_tan hA x k
    rw [hw, h.as_D, ← hSx, real_inner_comm,
      (Submodule.mem_orthogonal _ _).1 hgT _ ((memT _).2 ⟨S, hS, rfl⟩), neg_zero]
  have wsk : ∀ u v, w v u = - w u v := fun u v => by rw [hw]; exact h.skew' x (A x) u v
  have w1 : ∀ u v, w (P u) v = w u v := fun u v => by
    have := w0 _ (hPo u) v
    rw [map_sub, ContinuousLinearMap.sub_apply] at this
    linarith
  have w2 : ∀ u v, w u (P v) = w u v := fun u v => by rw [wsk, w1, ← wsk]
  -- the rules `e1.B`
  obtain ⟨r, hr⟩ : ∃ r : (V →L[ℝ] V) → V, r = fun B => ContinuousLinearMap.adjoint B e1 := ⟨_, rfl⟩
  have rin : ∀ B y, ⟪r B, y⟫ = ⟪e1, B y⟫ := fun B y => by
    rw [hr]; exact ContinuousLinearMap.adjoint_inner_left _ _ _
  -- the sum of squares
  have sum0 : ∑ i, ∑ j, w (bas V i) (bas V j) * w (r (a i)) (r (a j)) = 0 := by
    let E : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (r A)).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) e1)
    let K : V →L[ℝ] V →L[ℝ] ℝ :=
      ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] V →L[ℝ] ℝ) ℝ) E).comp J
    have hKv : ∀ u v, K u v = J u v e1 (r A) := fun u v => rfl
    have s1 := contract2 w K P hPs w1 w2
    have s2 := h.sq x (A x) e1 (r A)
    rw [h.zero x hx e1 hm he, he, hA x hx e1 hm he, ← hw] at s2
    simp only [hKv] at s1
    rw [s2] at s1
    have s3 : ∀ i j, J (P (bas V i)) (P (bas V j)) e1 (r A) = - w (r (a i)) (r (a j)) := by
      intro i j
      rw [← hax i, ← hax j, h.move (ha i) hx hm he]
      have t1 := h.trade (ha j) (ha i) hx hm he (r A)
      have t2 := h.trade (ha i) hA hx hm he (r (a j))
      simp only [hr] at t1 t2 ⊢
      rw [t1, h.skew', neg_neg, t2, hw]
    simp only [s3, mul_neg, Finset.sum_neg_distrib] at s1
    linarith
  -- the matrix of `e1`
  let Q : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun i j => ⟪e1, a i (a j x)⟫
  have hQ : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun v => ?_⟩
    · simp only [Q, Matrix.of_apply, star_trivial]
      exact h.toTwoCones.tan_symm (ha j) (ha i) hx hm he
    · have m : ∑ i, v i • a i ∈ Tan C C' :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i)
      have := h.toTwoCones.tan_nonneg m hx hm he
      refine le_of_le_of_eq this ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul,
        inner_sum, inner_smul_right, dotProduct, Matrix.mulVec, Q, Matrix.of_apply, star_trivial,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  let W : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun i j => w (bas V i) (bas V j)
  have hQW : ∀ i j, (Q * W * Q) i j = w (r (a i)) (r (a j)) := by
    intro i j
    rw [← written_out w P hPs w1 w2, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← hax, ← hax, rin, rin]
    simp only [Q, W, Matrix.of_apply]
    rw [h.toTwoCones.tan_symm (ha l) (ha j) hx hm he]
    ring
  have hz := squares_zero (W := W) hQ (by simp only [hQW]; exact sum0)
  have z0 : ∀ i j, w (r (a i)) (r (a j)) = 0 := fun i j => by rw [← hQW, hz]; rfl
  -- the same for the rules `e1.B` of all tangent maps `B`
  have z1 : ∀ B ∈ Tan C C', ∀ v, (∀ i, w (r (a i)) v = 0) → w (r B) v = 0 := by
    intro B hB v hv
    obtain ⟨S, hS⟩ : ∃ S : V →L[ℝ] V, S = B - ∑ i, ⟪bas V i, B x⟫ • a i := ⟨_, rfl⟩
    have mS : S ∈ Tan C C' := by
      rw [hS]
      exact Submodule.sub_mem _ hB (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i))
    have Sx : S x = 0 := by
      have e2 : ∑ i, ⟪bas V i, B x⟫ • P (bas V i) = B x := by
        have e4 := congrArg P (expand (B x))
        rw [map_sum, hPi (B x) ((memT _).2 ⟨B, hB, rfl⟩)] at e4
        simpa only [map_smul] using e4
      rw [hS, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
      simp only [ContinuousLinearMap.smul_apply, hax]
      rw [e2, sub_self]
    have m : r S ∈ Tᗮ := (Submodule.mem_orthogonal _ _).2 fun t ht => by
      obtain ⟨D, hD, rfl⟩ := (memT _).1 ht
      rw [real_inner_comm, rin, h.toTwoCones.tan_symm mS hD hx hm he, Sx, map_zero,
        inner_zero_right]
    have e3 : r B = r S + ∑ i, ⟪bas V i, B x⟫ • r (a i) := by
      refine inner_ext' fun g => ?_
      rw [inner_add_right, inner_sum, real_inner_comm, rin, real_inner_comm (r S) g, rin, hS]
      simp only [inner_smul_right, real_inner_comm (r _) g, rin, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sub_right, inner_sum]
      ring
    rw [e3, map_add, ContinuousLinearMap.add_apply, w0 _ m, map_sum, ContinuousLinearMap.sum_apply]
    simp only [map_smul, ContinuousLinearMap.smul_apply, hv, smul_zero, Finset.sum_const_zero,
      add_zero]
  have z2 : ∀ B ∈ Tan C C', ∀ D ∈ Tan C C', w (r B) (r D) = 0 := fun B hB D hD =>
    z1 B hB _ fun i => by
      rw [wsk, z1 D hD _ fun j => by rw [wsk, z0, neg_zero], neg_zero]
  -- `e1` sees each true tangent direction
  have last : ∀ g, (∀ B ∈ Tan C C', w (r B) g = 0) → ∀ k, ⟪k, x⟫ = 0 → w k g = 0 := by
    intro g hgz k hk0
    obtain ⟨S, hS, hSx⟩ := h.D_as_tan hA x g
    have e2 : ⟪e1, S (S x)⟫ = 0 := by
      have := hgz S hS
      rw [hw, h.as_D, ← hSx, rin] at this
      linarith
    rw [hw, h.as_D, ← hSx, h.toTwoCones.tan_only hS hx he hm hk e2 hk0, neg_zero]
  rw [← hw]
  exact last k2 (fun B hB => by
    rw [wsk, last (r B) (fun D hD => z2 D hD B hB) k2 h2, neg_zero]) k1 h1

end Core

namespace Data

variable (h : Data C C' J J')
include h

/-- The motions of the maps `D(y,f)` keep the cone. -/
theorem keeps (y f : V) : Keeps C (D J y f) := h.toTwoCones.tan_iff.1 (h.core.D_tan y f)

/-- The scaling lemma for `Data`. -/
theorem scaling {x : V} (hx : x ∈ C) (hg : Good C' x) {A : V →L[ℝ] V} (hA : Keeps C A) {k1 k2 : V}
    (h1 : ⟪k1, x⟫ = 0) (h2 : ⟪k2, x⟫ = 0) : J x (A x) k1 k2 = 0 :=
  h.core.scaling hx hg hA h1 h2

/-- The same for a bracket. -/
theorem bracket {x : V} (hx : x ∈ C) (hg : Good C' x) {A B : V →L[ℝ] V} (hA : Keeps C A)
    (hB : Keeps C B) {k1 k2 : V} (h1 : ⟪k1, x⟫ = 0) (h2 : ⟪k2, x⟫ = 0) :
    J x (A (B x) - B (A x)) k1 k2 = 0 :=
  h.core.scaling hx hg (h.toTwoCones.tan_iff.1
    (h.toTwoCones.tan_bracket (h.toTwoCones.tan_iff.2 hA) (h.toTwoCones.tan_iff.2 hB))) h1 h2

end Data
end JustQuantum.Lists
