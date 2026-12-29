import Mathlib.LinearAlgebra.Matrix.Bilinear
import TradingPlaces.Proof.ThingsEverySizePlain

/-!
# Things of every size: the ways of one settle the list (part 3, claim M, helper 4 of 5)

**What is proved here.** Take two full lists for quantum things, asked the same finitely many
questions. The rows of the matrices may be named differently in the two, and nothing is taken for
granted about how the matrices of the one list go together with those of the other.

* `EverySize.list_settled`: if the two lists allow the same ways of one thing, then there is a
  change of coordinates that stretches nothing, such that the second list is the first one in the
  new coordinates, for all questions, or it is the first one turned over, in the new coordinates,
  for all questions.

**The way, in plain words.** The chances tell the density matrix. So the first list and the second
give a linear map that takes the density matrices of the one kind to those of the other with the
same chances, and there is such a map back. By `EverySize.vector_to_vector` it takes a vector with
itself to a vector with itself, so by `EverySize.plain_or_turned` it is plain or turned. What it
makes of the matrices with a single entry gives the columns of the change of coordinates, and
since the trace is kept, nothing is stretched.
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ## Plain and turned maps, written with a change of coordinates -/

omit [DecidableEq m] [Fintype m] in
theorem turn_single (V : Matrix m n ℂ) (i k : n) :
    V * Matrix.single i k (1 : ℂ) * Vᴴ = vecMulVec (fun a => V a i) (star fun a => V a k) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.vecMulVec_apply, ite_and]

/-- A map as in `plain_or_turned` is a change of coordinates, or it turns each matrix over and then
changes the coordinates. -/
theorem exists_turn (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hinj : ∀ X, Φ X = 0 → X = 0)
    (hvec : ∀ ψ : n → ℂ, ∃ u : m → ℂ, Φ (vecMulVec ψ (star ψ)) = vecMulVec u (star u))
    (htr : ∀ X, (Φ X).trace = X.trace) (o : n) :
    ∃ V : Matrix m n ℂ, Vᴴ * V = 1 ∧
      ((∀ X, Φ X = V * X * Vᴴ) ∨ ∀ X, Φ X = V * Xᵀ * Vᴴ) := by
  obtain ⟨A, hA⟩ : ∃ A : n → Matrix m m ℂ, ∀ i, A i = Φ (Matrix.single i o 1) :=
    ⟨_, fun _ => rfl⟩
  have hstar : star (Pi.single o 1 : n → ℂ) = Pi.single o 1 := by
    rw [← Pi.single_star, star_one]
  obtain ⟨v, hv⟩ := hvec (Pi.single o 1)
  have hAo : A o = vecMulVec v (star v) := by
    rw [hA, ← hv, hstar, ← Matrix.single_eq_single_vecMulVec_single]
  have hAoH : (A o)ᴴ = A o := by
    rw [hAo, Matrix.conjTranspose_vecMulVec, star_star]
  -- from the matrices with a single entry to all
  have all : ∀ (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ),
      (∀ i k, Φ (Matrix.single i k 1) = Ψ (Matrix.single i k 1)) → ∀ X, Φ X = Ψ X := by
    intro Ψ h X
    rw [Matrix.matrix_eq_sum_single X, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : Matrix.single i k (X i k) = X i k • Matrix.single i k (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  -- the trace tells that the coordinates are changed without stretching
  have unit : ∀ V : Matrix m n ℂ, (∀ X : Matrix n n ℂ, (V * X * Vᴴ).trace = X.trace) →
      Vᴴ * V = 1 := by
    intro V h
    ext i k
    have h1 := h (Matrix.single k i 1)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_single, MulOpposite.op_one,
      one_smul] at h1
    rw [h1, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      simp
    · rw [ite_eq_right hik, Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hik)]
  rcases plain_or_turned Φ hinj hvec htr o with h | h
  · let V : Matrix m n ℂ := Matrix.of fun a i => (A i *ᵥ v) a
    have h1 : ∀ X, Φ X = V * X * Vᴴ := by
      refine all ((mulRightLinearMap m ℂ Vᴴ).comp (mulLeftLinearMap n ℂ V))
        fun i k => ?_
      change _ = V * Matrix.single i k (1 : ℂ) * Vᴴ
      have h2 : A i * A o = A i := by
        have h3 := h i o
        rw [← hA, ← hA, hAoH] at h3
        exact h3.symm
      rw [turn_single, h i k, ← hA, ← hA]
      conv_lhs => rw [← h2, hAo, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
      rfl
    exact ⟨V, unit V fun X => by rw [← h1, htr], .inl h1⟩
  · let V : Matrix m n ℂ := Matrix.of fun a i => ((A i)ᴴ *ᵥ v) a
    have h1 : ∀ X, Φ X = V * Xᵀ * Vᴴ := by
      refine all (((mulRightLinearMap m ℂ Vᴴ).comp (mulLeftLinearMap n ℂ V)).comp
        (Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap) fun i k => ?_
      change _ = V * (Matrix.single i k (1 : ℂ))ᵀ * Vᴴ
      have h2 : A o * A i = A i := by
        have h3 := h i o
        rw [← hA, ← hA, hAoH] at h3
        exact h3.symm
      rw [Matrix.transpose_single, turn_single, h i k, ← hA, ← hA]
      have h4 : star v ᵥ* A i = star ((A i)ᴴ *ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      conv_lhs => rw [← h2, hAo, ← Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, h4]
      rfl
    refine ⟨V, unit V fun X => ?_, .inr h1⟩
    have h2 := h1 Xᵀ
    rw [Matrix.transpose_transpose] at h2
    rw [← h2, htr, Matrix.trace_transpose]

/-! ## From the one list to the other -/

/-- There is a linear map of matrices that keeps what the lists tell. -/
theorem exists_carry {E : Q → Matrix n n ℂ} {F : Q → Matrix m m ℂ} (hF : FullList F) :
    ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ,
      ∀ X o, (Φ X * withOne F o).trace = (X * withOne E o).trace := by
  let β : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
    (Module.Basis.mk hF.apart hF.enough).constr ℂ (withOne E)
  have hβ : ∀ o, β (withOne F o) = withOne E o := by
    intro o
    have h := (Module.Basis.mk hF.apart hF.enough).constr_basis ℂ (withOne E) o
    rwa [Module.Basis.mk_apply] at h
  let Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun X => Matrix.of fun i j => (X * β (Matrix.single j i 1)).trace
      map_add' := fun X Y => by
        ext i j
        simp [Matrix.add_mul]
      map_smul' := fun c X => by
        ext i j
        simp }
  refine ⟨Φ, fun X o => ?_⟩
  have h : ∀ Y, (Φ X * Y).trace = (X * β Y).trace := by
    intro Y
    conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
    simp only [map_sum, Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : Matrix.single j i (Y j i) = Y j i • Matrix.single j i (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  rw [h, hβ]

theorem list_tells {F : Q → Matrix m m ℂ} (hF : FullList F) {Z Z' : Matrix m m ℂ}
    (h : ∀ o, (Z * withOne F o).trace = (Z' * withOne F o).trace) : Z = Z' := by
  refine sub_eq_zero.mp (eq_zero_of_list hF fun o => ?_)
  rw [Matrix.sub_mul, Matrix.trace_sub, h, sub_self]

/-- Such a map takes a matrix that is not below nought to one that is not below nought, if the one
list allows no more ways than the other. -/
theorem carry_posSemidef {E : Q → Matrix n n ℂ} {F : Q → Matrix m m ℂ} (hE : FullList E)
    (hF : FullList F) (h : (quantum E).one ⊆ (quantum F).one)
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦ : ∀ X o, (Φ X * withOne F o).trace = (X * withOne E o).trace) {R : Matrix n n ℂ}
    (hR : R.PosSemidef) : (Φ R).PosSemidef := by
  by_cases h0 : R.trace = 0
  · rw [hR.trace_eq_zero_iff.mp h0, map_zero]
    exact .zero
  · obtain ⟨r, hr⟩ : ∃ r, r = R.trace⁻¹ • R := ⟨_, rfl⟩
    have hrd : Density r := hr ▸ density_of hR h0
    obtain ⟨r', hr', h'⟩ := h ⟨r, hrd, rfl⟩
    have h1 : Φ r = r' := by
      refine list_tells hF fun o => ?_
      rw [hΦ]
      rcases o with _ | q
      · change (r * 1).trace = (r' * 1).trace
        rw [Matrix.mul_one, Matrix.mul_one, hrd.trace_one, hr'.trace_one]
      · change (r * E q).trace = (r' * F q).trace
        have e1 : ((r * E q).trace.re : ℂ) = (r * E q).trace :=
          ofReal_trace_mul hrd.not_below.isHermitian (hE.not_below q true).isHermitian
        have e2 : ((r' * F q).trace.re : ℂ) = (r' * F q).trace :=
          ofReal_trace_mul hr'.not_below.isHermitian (hF.not_below q true).isHermitian
        have e3 : (r' * F q).trace.re = (r * E q).trace.re := congrFun (congrFun h' q) true
        rw [← e1, ← e2, e3]
    have h4 : Φ R = R.trace • Φ r := by
      rw [hr, map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [h4, h1]
    exact hr'.not_below.smul hR.trace_nonneg

/-- If the two lists allow the same ways of one, this map can be undone, it takes a vector with
itself to a vector with itself, and it keeps the trace. -/
theorem exists_good_carry {E : Q → Matrix n n ℂ} {F : Q → Matrix m m ℂ} (hE : FullList E)
    (hF : FullList F) (h : (quantum E).one = (quantum F).one) :
    ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ,
      (∀ X o, (Φ X * withOne F o).trace = (X * withOne E o).trace) ∧ (∀ X, Φ X = 0 → X = 0) ∧
        (∀ ψ : n → ℂ, ∃ u : m → ℂ, Φ (vecMulVec ψ (star ψ)) = vecMulVec u (star u)) ∧
          ∀ X, (Φ X).trace = X.trace := by
  obtain ⟨Φ, hΦ⟩ := exists_carry (E := E) hF
  obtain ⟨Ψ, hΨ⟩ := exists_carry (E := F) hE
  have h1 : ∀ X, Ψ (Φ X) = X := fun X => list_tells hE fun o => by rw [hΨ, hΦ]
  have h2 : ∀ Y, Φ (Ψ Y) = Y := fun Y => list_tells hF fun o => by rw [hΦ, hΨ]
  refine ⟨Φ, hΦ, fun X hX => by rw [← h1 X, hX, map_zero], ?_, fun X => ?_⟩
  · exact vector_to_vector Φ Ψ (fun R hR => carry_posSemidef hE hF h.le hΦ hR)
      (fun R hR => carry_posSemidef hF hE h.ge hΨ hR) h1 h2
  · have h3 : (Φ X * 1).trace = (X * 1).trace := hΦ X none
    rwa [Matrix.mul_one, Matrix.mul_one] at h3

omit [Fintype m] [DecidableEq m] in
theorem trace_ext {A B : Matrix n n ℂ} (h : ∀ X, (X * A).trace = (X * B).trace) : A = B := by
  ext i j
  have h1 := h (Matrix.single j i 1)
  rwa [Matrix.trace_single_mul, Matrix.trace_single_mul, one_smul, one_smul] at h1

/-- **The ways of one settle the list, but for the coordinates and for turning over.** Let two
full lists for quantum things, with finitely many questions, be asked the same questions and allow
the same ways of one thing. Then there is a change of coordinates `V` that stretches nothing, such
that for each question the matrix of the second list is that of the first in the new coordinates,
or for each question it is that of the first, turned over, in the new coordinates. -/
theorem list_settled [Fintype Q] {E : Q → Matrix n n ℂ} {F : Q → Matrix m m ℂ} (hE : FullList E)
    (hF : FullList F) (h : (quantum E).one = (quantum F).one) :
    ∃ V : Matrix m n ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ((∀ q, F q = V * E q * Vᴴ) ∨ ∀ q, F q = V * (E q)ᵀ * Vᴴ) := by
  obtain ⟨Φ, h1, hinj, hvec, htr⟩ := exists_good_carry hE hF h
  obtain ⟨o⟩ := hE.nonempty
  obtain ⟨V, hV, h2⟩ := exists_turn Φ hinj hvec htr o
  have hcard : Fintype.card n = Fintype.card m := by
    have h3 := hE.card_add_one.symm.trans hF.card_add_one
    exact Nat.pow_left_injective two_ne_zero h3
  have hV' : V * Vᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ hcard).mp hV
  -- back to the old coordinates
  have back : ∀ (q : Q) (A : Matrix n n ℂ), Vᴴ * F q * V = A → F q = V * A * Vᴴ := by
    rintro q _ rfl
    calc F q = (V * Vᴴ) * F q * (V * Vᴴ) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * F q * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  have move : ∀ (X : Matrix n n ℂ) (q : Q),
      (V * X * Vᴴ * F q).trace = (X * (Vᴴ * F q * V)).trace := by
    intro X q
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  refine ⟨V, hV, hV', ?_⟩
  rcases h2 with h2 | h2
  · left
    refine fun q => back q _ (trace_ext fun X => ?_)
    rw [← move, ← h2]
    exact h1 X (some q)
  · right
    refine fun q => back q _ (trace_ext fun X => ?_)
    have h3 := h2 Xᵀ
    rw [Matrix.transpose_transpose] at h3
    rw [← move, ← h3]
    refine (h1 Xᵀ (some q)).trans ?_
    rw [← Matrix.trace_transpose (X * (E q)ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
    rfl

end EverySize
end HalfATrade
