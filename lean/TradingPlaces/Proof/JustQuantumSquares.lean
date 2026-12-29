import TradingPlaces.Proof.JustQuantumAlgebra
import Mathlib.Analysis.Matrix.Order

/-!
# Just the quantum things, second joint, part 5: a sum of squares (part 2)

Plain linear algebra for the scaling lemma. If a form `w` in two places sees only what a symmetric
map `P` leaves, then a double sum over the basis stays the same if `P` is put in. And if `Q` is a
positive semidefinite real matrix, `W` any real matrix, and the sum of all `W i j * (Q W Q) i j`
is nought, then `Q W Q = 0`: for the sum is a sum of squares. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace MatrixOrder
open Matrix

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A sum over the basis stays the same if a symmetric map that the first factor does not see is
put in. -/
theorem contract (α β : V →L[ℝ] ℝ) (P : V →L[ℝ] V) (sym : ∀ u v, ⟪u, P v⟫ = ⟪P u, v⟫)
    (hα : ∀ v, α (P v) = α v) :
    ∑ i, α (bas V i) * β (P (bas V i)) = ∑ i, α (bas V i) * β (bas V i) := by
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i, α (bas V i) • bas V i := ⟨_, rfl⟩
  have h1 : ∀ v, ⟪v, a⟫ = α v := by
    intro v
    rw [ha, inner_sum]
    conv_rhs => rw [← expand v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, map_smul, smul_eq_mul, real_inner_comm, mul_comm]
  have h2 : P a = a := inner_ext' fun g => by rw [sym, h1, h1, hα]
  have h3 : ∑ i, α (bas V i) * β (P (bas V i)) = β (P a) := by
    rw [ha, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul]
  have h4 : ∑ i, α (bas V i) * β (bas V i) = β a := by
    rw [ha, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [h3, h4, h2]

/-- The same for forms in two places. -/
theorem contract2 (w K : V →L[ℝ] V →L[ℝ] ℝ) (P : V →L[ℝ] V) (sym : ∀ u v, ⟪u, P v⟫ = ⟪P u, v⟫)
    (h1 : ∀ u v, w (P u) v = w u v) (h2 : ∀ u v, w u (P v) = w u v) :
    ∑ i, ∑ j, w (bas V i) (bas V j) * K (P (bas V i)) (P (bas V j))
      = ∑ i, ∑ j, w (bas V i) (bas V j) * K (bas V i) (bas V j) := by
  have s1 : ∀ i, ∑ j, w (bas V i) (bas V j) * K (P (bas V i)) (P (bas V j))
      = ∑ j, w (bas V i) (bas V j) * K (P (bas V i)) (bas V j) := fun i =>
    contract (w (bas V i)) (K (P (bas V i))) P sym (h2 _)
  have s2 : ∀ j, ∑ i, w (bas V i) (bas V j) * K (P (bas V i)) (bas V j)
      = ∑ i, w (bas V i) (bas V j) * K (bas V i) (bas V j) := fun j =>
    contract (w.flip (bas V j)) (K.flip (bas V j)) P sym (fun v => h1 v _)
  rw [Finset.sum_congr rfl fun i _ => s1 i, Finset.sum_comm, Finset.sum_congr rfl fun j _ => s2 j,
    Finset.sum_comm]

/-- A form in two places, written out through what `P` leaves of the basis. -/
theorem written_out (w : V →L[ℝ] V →L[ℝ] ℝ) (P : V →L[ℝ] V) (sym : ∀ u v, ⟪u, P v⟫ = ⟪P u, v⟫)
    (h1 : ∀ u v, w (P u) v = w u v) (h2 : ∀ u v, w u (P v) = w u v) (u v : V) :
    ∑ i, ∑ j, w (bas V i) (bas V j) * (⟪u, P (bas V i)⟫ * ⟪v, P (bas V j)⟫) = w u v := by
  have key := contract2 w ((innerSL ℝ u).smulRight (innerSL ℝ v)) P sym h1 h2
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply,
    smul_eq_mul] at key
  rw [key]
  conv_rhs => rw [← expand u, ← expand v]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (bas V j) u, real_inner_comm (bas V i) v]
  ring

/-- **A sum of squares.** If `Q` is a positive semidefinite real matrix, `W` a real matrix, and
the sum of all `W i j * (Q W Q) i j` is nought, then `Q W Q = 0`. -/
theorem squares_zero {n : Type*} [Fintype n] {Q W : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (h0 : ∑ i, ∑ j, W i j * (Q * W * Q) i j = 0) : Q * W * Q = 0 := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have e1 : ∑ i, ∑ j, W i j * (Q * W * Q) i j = (Wᴴ * (Q * W * Q)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := Wᴴ),
      Matrix.conjTranspose_apply,
      star_trivial]
    exact Finset.sum_comm
  have e2 : (Wᴴ * (Q * W * Q)).trace = ((B * W * Bᴴ)ᴴ * (B * W * Bᴴ)).trace := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Wᴴ * (Bᴴ * B * W * (Bᴴ * B)) = (Wᴴ * Bᴴ * B * W * Bᴴ) * B by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h0
  rw [hB, show Bᴴ * B * W * (Bᴴ * B) = Bᴴ * (B * W * Bᴴ) * B by simp only [Matrix.mul_assoc], h0]
  simp

end JustQuantum.Lists
