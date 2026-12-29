import TradingPlaces.Proof.HalfATradeLevels
import TradingPlaces.Proof.JustQuantumSheets

/-!
# From cones to sheets, third part: rules of Hermitian matrices (part 2)

**What is proved.**

* `FromCones.exists_matrix`: each rule on the Hermitian matrices is the trace with a Hermitian
  matrix.
* `FromCones.posSemidef_of_trace`, `FromCones.posDef_of_trace`: this matrix is not below nought
  (or above nought) if the rule is so on the matrices that are not below nought.
* `FromCones.between`, `FromCones.between_posSemidef`, `FromCones.mat_between`: to take each
  matrix between `B` and the adjoint of `B` is a linear bijection of the Hermitian matrices, if
  `B` can be undone. It keeps the matrices that are not below nought, and it takes the matrix of a
  pair between `B` in both places.
* `FromCones.same_turn`, `FromCones.halfSwap_both`: the two ways to write half the trade turn a
  matrix in the same way, and it makes no difference whether half the trade comes before or after
  the same change of both.

**The way, in plain words.** The trace with a matrix tells the matrix, and there are as many rules
as matrices. For the signs a rule is tried on the matrix of one vector. A matrix above nought is
`Bᴴ B`. The matrix that trades the two goes along with `B` in both places.
-/

namespace HalfATrade
namespace FromCones

open Matrix
open Levels
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n]

/-! ## Rules are matrices -/

/-- If the trace with each Hermitian matrix is nought, the matrix is nought. -/
theorem eq_zero_of_hermitian {D : Matrix n n ℂ}
    (h : ∀ X : Matrix n n ℂ, X.IsHermitian → (X * D).trace = 0) : D = 0 := by
  have h1 : (Dᴴ * D).trace = 0 := by
    rw [← realPart_add_I_smul_imaginaryPart Dᴴ, Matrix.add_mul, Matrix.trace_add,
      Matrix.smul_mul, Matrix.trace_smul, h _ (realPart Dᴴ).2, h _ (imaginaryPart Dᴴ).2]
    simp
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1

instance finite_hermitian : Module.Finite ℝ (selfAdjoint (Matrix n n ℂ)) :=
  Module.Finite.of_injective (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype
    Subtype.val_injective

/-- The rule *trace with `A`* on the Hermitian matrices. -/
noncomputable def traceRule (A : selfAdjoint (Matrix n n ℂ)) :
    selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ where
  toFun X := ((X : Matrix n n ℂ) * A).trace.re
  map_add' X Y := by simp [Matrix.add_mul]
  map_smul' c X := by simp

/-- Each rule on the Hermitian matrices is the trace with a Hermitian matrix. -/
theorem exists_matrix (f : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ) :
    ∃ A : Matrix n n ℂ, A.IsHermitian ∧
      ∀ X : selfAdjoint (Matrix n n ℂ), f X = ((X : Matrix n n ℂ) * A).trace.re := by
  let φ : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ :=
    { toFun := traceRule
      map_add' := fun A B => LinearMap.ext fun X => by simp [traceRule, Matrix.mul_add]
      map_smul' := fun c A => LinearMap.ext fun X => by simp [traceRule] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    have h1 : ((A : Matrix n n ℂ) * A).trace.re = 0 := LinearMap.congr_fun hA A
    have hH : (A : Matrix n n ℂ).IsHermitian := A.2
    have h2 : ((A : Matrix n n ℂ)ᴴ * A).trace = 0 := by
      rw [hH.eq, ← ofReal_trace_mul hH hH, h1, Complex.ofReal_zero]
    exact Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h2)
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ)).symm).mp hinj
  obtain ⟨A, rfl⟩ := hsurj f
  exact ⟨A, A.2, fun X => rfl⟩

/-- The trace with the matrix of one vector. -/
theorem trace_ray (v : n → ℂ) (A : Matrix n n ℂ) :
    (Matrix.vecMulVec v (star v) * A).trace = star v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, Matrix.dotProduct_mulVec]

/-- A Hermitian matrix is not below nought if its trace with each matrix that is not below nought
is not below nought. -/
theorem posSemidef_of_trace {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ X : Matrix n n ℂ, X.PosSemidef → 0 ≤ (X * A).trace.re) : A.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg hA fun v => ?_
  have h0 := Matrix.posSemidef_vecMulVec_self_star v
  rw [← trace_ray, ← ofReal_trace_mul h0.isHermitian hA]
  exact_mod_cast h _ h0

/-- A Hermitian matrix is above nought if its trace with each matrix that is not below nought is
above nought, but for the matrix nought. -/
theorem posDef_of_trace {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ X : Matrix n n ℂ, X.PosSemidef → X ≠ 0 → 0 < (X * A).trace.re) : A.PosDef := by
  refine .of_dotProduct_mulVec_pos hA fun v hv => ?_
  have h0 := Matrix.posSemidef_vecMulVec_self_star v
  rw [← trace_ray, ← ofReal_trace_mul h0.isHermitian hA]
  have h1 : Matrix.vecMulVec v (star v) ≠ 0 := by
    intro h2
    have h3 := congrArg Matrix.trace h2
    rw [Matrix.trace_vecMulVec, Matrix.trace_zero, dotProduct_self_star_eq_zero] at h3
    exact hv h3
  exact_mod_cast h _ h0 h1

/-- A matrix above nought is a square: `Bᴴ B` for some `B` that can be undone. -/
theorem exists_root [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ B B' : Matrix n n ℂ, Bᴴ * B = A ∧ B * B' = 1 := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hB
  refine ⟨B, A⁻¹ * Bᴴ, hB.symm, ?_⟩
  have h1 : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  rw [mul_eq_one_comm, Matrix.mul_assoc, ← hB, h1]

/-! ## A change of the bijection -/

/-- To take each Hermitian matrix between `B` and the adjoint of `B` is a linear bijection of the
Hermitian matrices, if `B` can be undone. -/
def between [DecidableEq n] (B B' : Matrix n n ℂ) (h : B * B' = 1) :
    selfAdjoint (Matrix n n ℂ) ≃ₗ[ℝ] selfAdjoint (Matrix n n ℂ) where
  toFun X := ⟨B * X * Bᴴ, Matrix.isHermitian_mul_mul_conjTranspose B X.2⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)
  invFun X := ⟨B' * X * B'ᴴ, Matrix.isHermitian_mul_mul_conjTranspose B' X.2⟩
  left_inv X := Subtype.ext (by
    have h1 : B' * B = 1 := mul_eq_one_comm.mp h
    change B' * (B * (X : Matrix n n ℂ) * Bᴴ) * B'ᴴ = X
    calc B' * (B * (X : Matrix n n ℂ) * Bᴴ) * B'ᴴ = (B' * B) * X * (B' * B)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = X := by rw [h1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one])
  right_inv X := Subtype.ext (by
    change B * (B' * (X : Matrix n n ℂ) * B'ᴴ) * Bᴴ = X
    calc B * (B' * (X : Matrix n n ℂ) * B'ᴴ) * Bᴴ = (B * B') * X * (B * B')ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = X := by rw [h, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one])

theorem between_apply [DecidableEq n] (B B' : Matrix n n ℂ) (h : B * B' = 1)
    (X : selfAdjoint (Matrix n n ℂ)) :
    (between B B' h X : Matrix n n ℂ) = B * (X : Matrix n n ℂ) * Bᴴ := rfl

/-- The matrices that are not below nought stay so, and no others become so. -/
theorem between_posSemidef [DecidableEq n] (B B' : Matrix n n ℂ) (h : B * B' = 1)
    (X : selfAdjoint (Matrix n n ℂ)) :
    (between B B' h X : Matrix n n ℂ).PosSemidef ↔ (X : Matrix n n ℂ).PosSemidef := by
  have hB : IsUnit B := IsUnit.of_mul_eq_one B' h
  exact Matrix.IsUnit.posSemidef_star_right_conjugate_iff hB

/-! ## Half the trade, in the words of the joint and in ours -/

omit [Fintype n] in
theorem Sw_eq [DecidableEq n] : JustQuantum.Sw n = swap n := by
  ext p q
  rw [swap_apply]
  rfl

/-- The two halves of the trade differ by a number of size one. So they turn a matrix in the same
way. -/
theorem same_turn [DecidableEq n] (M : Matrix (n × n) (n × n) ℂ) :
    JustQuantum.Uh n * M * (JustQuantum.Uh n)ᴴ = halfSwap n * M * (halfSwap n)ᴴ := by
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv, h, one_div]
  have h2 : (1 + Complex.I) / 2 * star ((1 + Complex.I) / 2) = 1 / 2 := by
    rw [show star ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 by simp [sub_eq_add_neg]]
    exact quarter_three
  rw [halfSwap_eq, JustQuantum.Uh, Sw_eq]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (star _), mul_comm (star _), h1, h2]

/-- Half the trade goes along with doing the same to both. -/
theorem halfSwap_both [DecidableEq n] (B : Matrix n n ℂ) (M : Matrix (n × n) (n × n) ℂ) :
    halfSwap n * ((B ⊗ₖ B) * M * (B ⊗ₖ B)ᴴ) * (halfSwap n)ᴴ =
      (B ⊗ₖ B) * (halfSwap n * M * (halfSwap n)ᴴ) * (B ⊗ₖ B)ᴴ := by
  have h0 : swap n * (B ⊗ₖ B) = (B ⊗ₖ B) * swap n := by
    have h := congrArg (· * swap n) (swap_kronecker B B)
    simpa [Matrix.mul_assoc, swap_mul_swap] using h
  have h1 : halfSwap n * (B ⊗ₖ B) = (B ⊗ₖ B) * halfSwap n := by
    simp only [halfSwap, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, h0]
  have h2 : (B ⊗ₖ B)ᴴ * (halfSwap n)ᴴ = (halfSwap n)ᴴ * (B ⊗ₖ B)ᴴ := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_mul]
  calc halfSwap n * ((B ⊗ₖ B) * M * (B ⊗ₖ B)ᴴ) * (halfSwap n)ᴴ
      = (halfSwap n * (B ⊗ₖ B)) * M * ((B ⊗ₖ B)ᴴ * (halfSwap n)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (B ⊗ₖ B) * (halfSwap n * M * (halfSwap n)ᴴ) * (B ⊗ₖ B)ᴴ := by
        rw [h1, h2]
        simp only [Matrix.mul_assoc]

/-! ## Pairs -/

section Pairs

open scoped TensorProduct

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {N : ℕ}

theorem mat_tmul (Φ : W ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) (x y : W) :
    JustQuantum.mat Φ (x ⊗ₜ y) =
      (Φ x : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (Φ y : Matrix (Fin N) (Fin N) ℂ) := rfl

/-- The matrix of a pair is Hermitian. -/
theorem mat_hermitian (Φ : W ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) (w : W ⊗[ℝ] W) :
    (JustQuantum.mat Φ w).IsHermitian := by
  have h : w ∈ Submodule.span ℝ {t : W ⊗[ℝ] W | ∃ x y, x ⊗ₜ y = t} := by
    rw [TensorProduct.span_tmul_eq_top]; trivial
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, y, rfl⟩ := hw
    rw [mat_tmul, Matrix.IsHermitian, Matrix.conjTranspose_kronecker]
    congr 1
    · exact (Φ x).2
    · exact (Φ y).2
  | zero => rw [map_zero]; exact Matrix.isHermitian_zero
  | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
  | smul c a _ ha =>
    rw [map_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, ha.eq, star_trivial]

/-- If the bijection is changed by `B`, the matrix of a pair is changed by `B` in both places. -/
theorem mat_between (Φ : W ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (B B' : Matrix (Fin N) (Fin N) ℂ) (h : B * B' = 1) (w : W ⊗[ℝ] W) :
    JustQuantum.mat (Φ.trans (between B B' h)) w =
      (B ⊗ₖ B) * JustQuantum.mat Φ w * (B ⊗ₖ B)ᴴ := by
  have h1 : JustQuantum.mat (Φ.trans (between B B' h)) =
      LinearMap.mulRight ℝ (B ⊗ₖ B)ᴴ ∘ₗ LinearMap.mulLeft ℝ (B ⊗ₖ B) ∘ₗ JustQuantum.mat Φ := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mat_tmul,
      LinearEquiv.trans_apply, between_apply, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  exact LinearMap.congr_fun h1 w

end Pairs

end FromCones
end HalfATrade
