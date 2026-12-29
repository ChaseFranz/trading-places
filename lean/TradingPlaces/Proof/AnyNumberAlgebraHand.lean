import TradingPlaces.Proof.AnyNumberAlgebraRows
import TradingPlaces.Proof.ThingsWhateverElse

/-!
# Any number of things, the exact algebra: one hand by itself, if one may ask (part 4)

*What is proved here.* `asked_hand`: let one more be in the way `c c*`, on its own; let it take the
step with the thing at `i`; and let it then say yes to `f f*`. What is then done to the thing at
`i`, whatever else there is, is `((1 + i)/2) (f*c - i c f*)`. This holds with no condition at all;
it is a line of algebra. `hand_from_asked`: if this can be done for every `c` and for `f` each of
the rows `e_j`, and if sizes are counted in, then all row operations by one hand lead from ways to
ways.

*The way.* One more in the way `c c*`, and one more that says yes to `f f*`, are both told by one
and the same matrix that is no square (`oneEnd`). So all three doings are one product of matrices.
For the row operations, as in the case of two things and one more (part 3): the answers `e_j
e_j*` to a third thing that was in the way `e_j e_j*` put the number `1 - i` at one place of the
diagonal; all but one of these and one more doing give the row operation, up to a number.
-/

namespace HalfATrade.AnyNumber.Algebra

open Matrix Complex
open scoped ComplexOrder

variable {N n : ℕ}

/-- One more, with the vector `c`, at the end. -/
def oneEnd (n : ℕ) (c : Fin N → ℂ) : Matrix (Fin (n + 1) → Fin N) (Fin n → Fin N) ℂ :=
  Matrix.of fun k l => if (fun i : Fin n => k i.castSucc) = l then c (k (Fin.last n)) else 0

/-- To add up over all rows of `n + 1` letters that begin with `k` is to add up over the last
letter. -/
theorem sum_end (k : Fin n → Fin N) (f : (Fin (n + 1) → Fin N) → ℂ) :
    (∑ K, if (fun i : Fin n => K i.castSucc) = k then f K else 0) =
      ∑ a, f (Fin.insertNth (α := fun _ => Fin N) (Fin.last n) a k) := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin N) (Fin.last n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single k]
  · simp [Fin.insertNthEquiv]
  · intro l _ hl
    simp [Fin.insertNthEquiv, hl]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem withOneMore_eq (R : Mat N n) (c : Fin N → ℂ) :
    withOneMore R (vecMulVec c (star c)) = oneEnd n c * R * (oneEnd n c)ᴴ := by
  ext k l
  simp only [withOneMore, Matrix.of_apply, Matrix.mul_apply, oneEnd, conjTranspose_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single fun i : Fin n => l i.castSucc]
  · simp; ring
  · intro m _ hm; simp [Ne.symm hm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- What is left when the one more at the end says yes to `f`, for the matrices that are not square.
-/
theorem conj_oneEnd_mul {κ : Type*} (f : Fin N → ℂ) (Y : Matrix (Fin (n + 1) → Fin N) κ ℂ)
    (k : Fin n → Fin N) (l : κ) : ((oneEnd n f)ᴴ * Y) k l =
      ∑ a, star (f a) * Y (Fin.insertNth (α := fun _ => Fin N) (Fin.last n) a k) l := by
  have := sum_end k fun K => star (f (K (Fin.last n))) * Y K l
  simp only [Fin.insertNth_apply_same] at this
  rw [← this, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [conjTranspose_apply, oneEnd, Matrix.of_apply]
  split_ifs <;> simp

theorem leftOnce_eq (Y : Mat N (n + 1)) (f : Fin N → ℂ) :
    leftOnce (Fin.last n) Y (vecMulVec f (star f)) = (oneEnd n f)ᴴ * Y * oneEnd n f := by
  ext k l
  have e2 : ((oneEnd n f)ᴴ * Y * oneEnd n f) k l = ∑ b, ((oneEnd n f)ᴴ * Y) k
      (Fin.insertNth (α := fun _ => Fin N) (Fin.last n) b l) * f b := by
    have := sum_end l fun L => ((oneEnd n f)ᴴ * Y) k L * f (L (Fin.last n))
    simp only [Fin.insertNth_apply_same] at this
    rw [← this, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [oneEnd, Matrix.of_apply]
    split_ifs <;> simp
  rw [e2]
  simp only [conj_oneEnd_mul, leftOnce, Matrix.of_apply, vecMulVec_apply, Pi.star_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- One more that is put there with `c` and says yes to `f`, with nothing in between. -/
theorem oneEnd_oneEnd (c f : Fin N → ℂ) :
    (oneEnd n f)ᴴ * oneEnd n c = (star f ⬝ᵥ c) • (1 : Mat N n) := by
  ext k l
  have h1 : ∀ a, (fun i : Fin n => Fin.insertNth (α := fun _ => Fin N) (Fin.last n) a
        k i.castSucc) = k := by
    intro a; funext i; simp
  rw [conj_oneEnd_mul]
  simp only [oneEnd, Matrix.of_apply, Fin.insertNth_apply_same, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, dotProduct, Pi.star_apply, h1]
  split_ifs <;> simp

/-- The same with the trade of the one at `i` and the one more in between. -/
theorem oneEnd_swap_oneEnd (i : Fin n) (c f : Fin N → ℂ) :
    (oneEnd n f)ᴴ * ((swapAt i.castSucc (Fin.last n) : Mat N (n + 1)) * oneEnd n c) =
      (atPlace i (vecMulVec c (star f)) : Mat N n) := by
  ext k l
  have h1 : ∀ a, (fun m : Fin n => Fin.insertNth (α := fun _ => Fin N) (Fin.last n) a k
      (Equiv.swap i.castSucc (Fin.last n) m.castSucc)) = Function.update k i a := by
    intro a
    funext m
    by_cases hm : m = i
    · subst hm; simp
    · have h2 : Equiv.swap i.castSucc (Fin.last n) m.castSucc = m.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hm (Fin.castSucc_injective n h))
          (Fin.castSucc_lt_last m).ne
      rw [h2]
      simp [hm]
  have h4 : ∀ a, Fin.insertNth (α := fun _ => Fin N) (Fin.last n) a k i.castSucc = k i := by
    intro a; simp
  rw [conj_oneEnd_mul]
  simp only [swapAt_mul_apply, oneEnd, Matrix.of_apply, Equiv.swap_apply_right, h1, atPlace,
    vecMulVec_apply, Pi.star_apply, h4]
  by_cases h : ∀ j, j ≠ i → k j = l j
  · rw [ite_eq_left h, Finset.sum_eq_single (l i)]
    · have : Function.update k i (l i) = l := by
        funext m
        by_cases hm : m = i
        · subst hm; simp
        · simp [hm, h m hm]
      rw [ite_eq_left this, mul_comm]
    · intro a _ ha
      have : Function.update k i a ≠ l := by
        rintro rfl; simp at ha
      rw [ite_eq_right this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : Function.update k i a ≠ l := by
      rintro rfl
      exact h fun j hj => by simp [hj]
    rw [ite_eq_right this, mul_zero]

/-- Half the trade with one more in between. -/
theorem half_between (i : Fin n) (c f : Fin N → ℂ) :
    (oneEnd n f)ᴴ * halfAt i.castSucc (Fin.last n) * oneEnd n c =
      (atPlace i (((1 + I) / 2 : ℂ) • StillTwo.met c f) : Mat N n) := by
  rw [halfAt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.smul_mul, oneEnd_oneEnd, Matrix.mul_assoc, oneEnd_swap_oneEnd,
    ← atPlace_one i, ← atPlace_smul, ← atPlace_smul, ← atPlace_smul, ← atPlace_add]
  congr 1
  have e : (1 - I) / 2 = -((1 + I) / 2 * I : ℂ) := by linear_combination (1 / 2 : ℂ) * I_mul_I
  rw [StillTwo.met, e, smul_sub, smul_smul, smul_smul, neg_smul, ← sub_eq_add_neg]

/-- **What one hand does by itself.** One more is put at the end, on its own, in the way `c c*`; it
takes the step with the thing at `i`; and it is heard with the answer `f f*`. What is left is what
comes of the way if the matrix `((1 + i)/2) (f*c - i c f*)` is done to the thing at `i` alone. -/
theorem asked_hand (R : Mat N n) (i : Fin n) (c f : Fin N → ℂ) :
    leftOnce (Fin.last n) (halfAt i.castSucc (Fin.last n) * withOneMore R (vecMulVec c (star c)) *
        (halfAt i.castSucc (Fin.last n))ᴴ) (vecMulVec f (star f)) =
      atPlace i (((1 + I) / 2 : ℂ) • StillTwo.met c f) * R *
        (atPlace i (((1 + I) / 2 : ℂ) • StillTwo.met c f))ᴴ := by
  rw [leftOnce_eq, withOneMore_eq, ← half_between]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ## Row operations by one hand -/

theorem one_sub_I_ne : (1 - I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- A row operation, up to a number, as one doing with one more after some that change the diagonal
only. -/
theorem met_mul_diagonal {i j : Fin N} (hij : i ≠ j) (t : ℂ) :
    StillTwo.met (Pi.single j 1 + Pi.single i ((1 + I) * t)) (Pi.single j 1) *
        diagonal (fun l : Fin N => if l ∈ Finset.univ.erase j then 1 - I else 1) =
      (1 - I) • transvection i j t := by
  have e1 : star (Pi.single j (1 : ℂ) : Fin N → ℂ) ⬝ᵥ
      (Pi.single j 1 + Pi.single i ((1 + I) * t)) = 1 := by
    simp [dotProduct_add, hij]
  rw [StillTwo.met, e1]
  ext p q
  rw [mul_diagonal]
  simp only [transvection, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.single_apply, vecMulVec_apply, Pi.add_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul,
    Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases hq : q = j
  · subst hq
    by_cases hp : p = q
    · subst hp
      simp [hij, Ne.symm hij]
    · by_cases hpi : p = i
      · subst hpi
        simp [hp]
        linear_combination (-t) * I_mul_I
      · simp [hp, hpi, Ne.symm hpi]
  · by_cases hp : p = q
    · subst hp
      simp [hq, Ne.symm hq]
    · simp [hp, hq, Ne.symm hq]

/-- **Row operations by one hand.** Take a set `K` of matrices of `n` things and a set `K'` of
matrices of one thing more. Suppose that sizes are counted in for `K`; that one more in any way `c
c*`, on its own at the end, leads from `K` to `K'`; that half the trade of the thing at `i` and the
last leads from `K'` to `K'`; and that the last can be heard with `e_j e_j*`, for each row `j`,
which leads from `K'` to `K`. Then adding a multiple of one row to another, done to the thing at `i`
alone, leads from `K` to `K`. -/
theorem hand_from_asked {K : Set (Mat N n)} {K' : Set (Mat N (n + 1))} (i : Fin n)
    (hsize : ∀ R ∈ K, ∀ t : ℝ, 0 ≤ t → t • R ∈ K)
    (halone : ∀ R ∈ K, ∀ c : Fin N → ℂ, withOneMore R (vecMulVec c (star c)) ∈ K')
    (hstep : Keeps K' (halfAt i.castSucc (Fin.last n)))
    (hheard : ∀ R ∈ K', ∀ j : Fin N,
      leftOnce (Fin.last n) R (vecMulVec (Pi.single j 1) (star (Pi.single j 1))) ∈ K)
    {a b : Fin N} (hab : a ≠ b) (s : ℂ) : Keeps K (atPlace i (transvection a b s)) := by
  -- numbers in front do not matter
  have num : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ), Keeps K (atPlace i A) →
      Keeps K (atPlace i (z • A)) := by
    intro A z hA
    rw [atPlace_smul]
    exact hA.num hsize z
  have hmul : ∀ A B : Matrix (Fin N) (Fin N) ℂ, Keeps K (atPlace i A) → Keeps K (atPlace i B) →
      Keeps K (atPlace i (A * B)) := by
    intro A B hA hB
    rw [← atPlace_mul]
    exact hA.mul hB
  have hmet : ∀ (c : Fin N → ℂ) (j : Fin N),
      Keeps K (atPlace i (StillTwo.met c (Pi.single j 1))) := by
    intro c j
    have h1 : Keeps K (atPlace i (((1 + I) / 2 : ℂ) • StillTwo.met c (Pi.single j 1))) := by
      intro R hR
      rw [← asked_hand]
      exact hheard _ (hstep _ (halone R hR c)) j
    have h2 := num _ ((1 + I) / 2 : ℂ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ StillTwo.half_ne, one_smul] at h2
  -- numbers on the diagonal
  have hdiag : ∀ S : Finset (Fin N),
      Keeps K (atPlace i (diagonal fun l : Fin N => if l ∈ S then 1 - I else 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro R hR
      simpa [atPlace_one] using hR
    | insert k S hk ih =>
      have h2 := hmul _ _ (hmet (Pi.single k 1) k) ih
      rw [StillTwo.met_self, diagonal_mul_diagonal] at h2
      convert h2 using 3
      funext l
      by_cases hl : l = k
      · subst hl; simp [hk]
      · simp [hl]
  have h3 := num _ (1 - I)⁻¹ (hmul _ _ (hmet (Pi.single b 1 + Pi.single a ((1 + I) * s)) b)
    (hdiag (Finset.univ.erase b)))
  rwa [met_mul_diagonal hab, smul_smul, inv_mul_cancel₀ one_sub_I_ne, one_smul] at h3

/-- The answer `e_j e_j*` is not below nought, nor is its opposite. -/
theorem row_answer (j : Fin N) :
    (vecMulVec (Pi.single j 1) (star (Pi.single j 1)) : Matrix (Fin N) (Fin N) ℂ).PosSemidef ∧
      (1 - vecMulVec (Pi.single j 1) (star (Pi.single j 1)) :
      Matrix (Fin N) (Fin N) ℂ).PosSemidef := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have e : (1 - vecMulVec (Pi.single j 1) (star (Pi.single j 1)) : Matrix (Fin N) (Fin N) ℂ) =
      diagonal fun l => if l = j then 0 else 1 := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hp : p = j
      · subst hp; simp [vecMulVec_apply]
      · simp [vecMulVec_apply, hp]
    · by_cases hp : p = j
      · subst hp; simp [vecMulVec_apply, hpq, Ne.symm hpq]
      · simp [vecMulVec_apply, hpq, hp]
  rw [e]
  refine Matrix.PosSemidef.diagonal fun l => ?_
  dsimp only
  split_ifs <;> simp

end HalfATrade.AnyNumber.Algebra
