import TradingPlaces.Proof.ThreeDemandsEnoughReading

/-!
# Three demands are enough: the step, read with some of the questions (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is a part of step 11 (b) and (d) of the argument by hand (a note that is not here). A step
tells what becomes of the table of two things, with all questions of the long list. Read with the
short list it is this: bring the table back to the long list, take the step, and read it with the
short list again (`stepBy`).

What is proved here, in plain words:

* `theTwoAt_sliced`: if each slice of a row lies in the space `V`, then each slice of the table of
  any two of its things lies in `V`, whatever the others are asked and answer.
* `stepBy_read`: for a table of two whose slices lie in `V`, first to read and then to take the step
  is the same as first to take the step and then to read, if the short list tells the long one.
* `stepAmong_readBy`: and so for a step of two among others.
-/

namespace HalfATrade

open AnyNumber Gather

namespace Three

variable {Q P : Type*} {n : ℕ} {V : Submodule ℝ (Way Q)}

/-! ## Tables of two and their slices -/

/-- The way of two, as a rule that goes along with sums, as a row of two. -/
def rowPair (Q : Type*) : Both Q →ₗ[ℝ] Row Q 2 where
  toFun := rowOfTwo
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A row of two, as a rule that goes along with sums, as a way of two. -/
def pairOf (Q : Type*) : Row Q 2 →ₗ[ℝ] Both Q where
  toFun w := fun p a q b => w ![p, q] ![a, b]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rowOfTwo_pairOf (w : Row Q 2) : rowOfTwo (pairOf Q w) = w := rowOfTwo_back w

/-- A table of two is sliced if what is left of it for the one lies in `V` for each answer of the
other, and the other way round. -/
theorem sliced_pair {s : Both Q} (h1 : ∀ q d, (fun p b => s p b q d) ∈ V)
    (h2 : ∀ p b, (fun q d => s p b q d) ∈ V) : Sliced V (rowOfTwo s) := by
  intro i y a
  fin_cases i
  · have e : slice (rowOfTwo s) 0 y a = fun p b => s p b (y 1) (a 1) := by
      funext p b
      simp [slice, rowOfTwo]
    exact e ▸ h1 (y 1) (a 1)
  · have e : slice (rowOfTwo s) 1 y a = fun q d => s (y 0) (a 0) q d := by
      funext q d
      simp [slice, rowOfTwo]
    exact e ▸ h2 (y 0) (a 0)

/-- **The two among others.** If each slice of a row lies in `V`, so does each slice of the table of
two different ones of its things, whatever the others are asked and answer. -/
theorem theTwoAt_sliced {w : Row Q n} (hw : Sliced V w) {i j : Fin n} (hij : i ≠ j)
    (y : Fin n → Q) (a : Fin n → Bool) : Sliced V (rowOfTwo (theTwoAt w i j y a)) := by
  refine sliced_pair (fun q d => ?_) fun p b => hw j (Function.update y i p) (Function.update a i b)
  have e : (fun p b => theTwoAt w i j y a p b q d) =
      slice w i (Function.update y j q) (Function.update a j d) := by
    funext p b
    rw [theTwoAt, slice, Function.update_comm hij, Function.update_comm hij]
  rw [e]
  exact hw i _ _

/-! ## The step, read with the short list -/

variable [Fintype P]

/-- The sums that bring the long list back, for a table of two. -/
def spreadPair (k : Q → Bool → P → Bool → ℝ) : Both P →ₗ[ℝ] Both Q :=
  pairOf Q ∘ₗ spread k ∘ₗ rowPair P

theorem rowOfTwo_spreadPair (k : Q → Bool → P → Bool → ℝ) (s : Both P) :
    rowOfTwo (spreadPair k s) = spread k (rowOfTwo s) :=
  rowOfTwo_pairOf (spread k (rowOfTwo s))

/-- Nothing is lost for tables of two whose slices lie in `V`. -/
theorem spreadPair_read {ι : P → Q} {k : Q → Bool → P → Bool → ℝ} (hk : Told ι k V) {s : Both Q}
    (hs : Sliced V (rowOfTwo s)) : spreadPair k (readPair ι s) = s := by
  refine rowOfTwo_injective ?_
  rw [rowOfTwo_spreadPair, ← readBy_two, spread_read hk hs]

/-- **The step, read with the short list:** bring the table back to the long list, take the step,
and read it with the short list. -/
def stepBy (ι : P → Q) (k : Q → Bool → P → Bool → ℝ) (T : Both Q →ₗ[ℝ] Both Q) :
    Both P →ₗ[ℝ] Both P := readPair ι ∘ₗ T ∘ₗ spreadPair k

/-- **A step goes along with reading.** Conditions: the short list tells the long one for the lists
of numbers in `V`, and each slice of the table of two lies in `V`. -/
theorem stepBy_read {ι : P → Q} {k : Q → Bool → P → Bool → ℝ} (hk : Told ι k V)
    (T : Both Q →ₗ[ℝ] Both Q) {s : Both Q} (hs : Sliced V (rowOfTwo s)) :
    stepBy ι k T (readPair ι s) = readPair ι (T s) := by
  rw [stepBy, LinearMap.comp_apply, LinearMap.comp_apply, spreadPair_read hk hs]

/-- **A step of two among others goes along with reading.** Conditions: the short list tells the
long one for the lists of numbers in `V`, each slice of the row lies in `V`, and the two are not the
same. -/
theorem stepAmong_readBy {ι : P → Q} {k : Q → Bool → P → Bool → ℝ} (hk : Told ι k V)
    (T : Both Q →ₗ[ℝ] Both Q) {w : Row Q n} (hw : Sliced V w) {i j : Fin n} (hij : i ≠ j) :
    stepAmong (stepBy ι k T) i j (readBy ι w) = readBy ι (stepAmong T i j w) := by
  funext y a
  rw [stepAmong, readBy_theTwoAt, stepBy_read hk T (theTwoAt_sliced hw hij _ a)]
  rfl

end Three

end HalfATrade
