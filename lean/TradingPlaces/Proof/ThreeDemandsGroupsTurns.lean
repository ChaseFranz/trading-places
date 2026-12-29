import TradingPlaces.Proof.FourDemandsSeveralPairs
import TradingPlaces.Proof.ThreeDemandsGroupsMeans

/-!
# Three demands: a mean of turns that halves a turn is a single turn (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This file is on matrices only.

What is proved here, in plain words:

* `single_turn`: let a rule be a mean of turns each of which leaves one row alone. If the rule done
  twice is a single turn that leaves this row alone, then the rule is itself a single turn, and it
  is one of those of which it is the mean.
-/

namespace HalfATrade

open Matrix

namespace Three

section Single

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If `U` takes the row `z` to itself, it does not matter on the right of a matrix that has a
single one, in the column `z`. -/
theorem single_mul_kept {U : Matrix I I ℂ} {z : I} (hU : ∀ k, U k z = (1 : Matrix I I ℂ) k z)
    (k : I) : Matrix.single k z 1 * Uᴴ = Matrix.single k z 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single z, Matrix.conjTranspose_apply, hU, Matrix.one_apply]
  · by_cases hq : q = z
    · subst hq
      simp
    · simp [Matrix.single_apply, hq, Ne.symm hq]
  · intro l _ hl
    simp [Ne.symm hl]
  · intro hz
    exact absurd (Finset.mem_univ z) hz

/-- **A mean of turns that done twice is a single turn is itself a single turn.** Conditions: each
matrix in `K` stretches nothing and takes the row `z` to itself; so does `S`; the rule `t` is a mean
of turns by matrices in `K`; and `t` done twice is the turn by `S`. Then there is one matrix `A` in
`K` such that `t` is the turn by `A`, and `A A` is `S`. -/
theorem single_turn {K : Set (Matrix I I ℂ)} {z : I}
    (hK : ∀ U ∈ K, Uᴴ * U = 1 ∧ ∀ k, U k z = (1 : Matrix I I ℂ) k z) {S : Matrix I I ℂ}
    (hS : Sᴴ * S = 1) (hz : S z z = 1) {t : LinearRule I} (ht : t ∈ convexHull ℝ (turnRule '' K))
    (h : ∀ X, ruled t (ruled t X) = S * X * Sᴴ) :
    ∃ A ∈ K, (∀ X, ruled t X = A * X * Aᴴ) ∧ A * A = S := by
  obtain ⟨ι, _, u, c, hu, -, hc, hc1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull ht
  choose U hU hUu using fun i => hu ⟨i, rfl⟩
  let A : Matrix I I ℂ := ∑ i, c i • U i
  have h1 : ∀ X, ruled (∑ i, c i • u i) X = ∑ i, c i • (U i * X * (U i)ᴴ) := by
    intro X
    rw [← ruledBy_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ruledBy_apply, ← hUu, ruled_turnRule]
  -- on matrices with one column only the rule multiplies by the mean
  have h2 : ∀ (B : Matrix I I ℂ) k, ruled (∑ i, c i • u i) (B * Matrix.single k z 1) =
      A * (B * Matrix.single k z 1) := by
    intro B k
    rw [h1, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    rw [single_mul_kept (hK _ (hU i)).2]
  have h3 : A * A = S := by
    ext p k
    have h4 := h (Matrix.single k z 1)
    have h5 := h2 1 k
    rw [Matrix.one_mul] at h5
    rw [h5, h2] at h4
    have h6 : (A * (A * (Matrix.single k z 1 : Matrix I I ℂ))) p z = (A * A) p k := by
      rw [← Matrix.mul_assoc, Matrix.mul_single_apply_same, mul_one]
    have h7 : (S * (Matrix.single k z 1 : Matrix I I ℂ) * Sᴴ) p z = S p k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single z, Matrix.mul_single_apply_same,
        Matrix.conjTranspose_apply, hz, star_one, mul_one, mul_one]
      · intro l _ hl
        rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
        intro j _
        rw [Matrix.single_apply, ite_eq_right fun h => hl h.2.symm, mul_zero]
      · intro hz
        exact absurd (Finset.mem_univ z) hz
    rw [← h6, h4, h7]
  have h7 : ∀ i, U i = A :=
    mean_is_one hc hc1 (fun i => (hK _ (hU i)).1) rfl (by rw [h3, hS])
  have h8 : Nonempty ι := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hc1
    exact zero_ne_one hc1
  obtain ⟨i0⟩ := h8
  refine ⟨A, h7 i0 ▸ hU i0, fun X => ?_, h3⟩
  rw [h1, Finset.sum_congr rfl fun i _ => by rw [h7 i], ← Finset.sum_smul, hc1, one_smul]

end Single

end Three

end HalfATrade
