import TradingPlaces.Proof.AnyNumberTableHeard
import TradingPlaces.Proof.FourDemandsWords
import TradingPlaces.Proof.ThingsEverySizeSome

/-!
# Four demands: several quantum things taken as one (part 5, claim W, first part)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Claim W takes `n` of the things as one. What the whole can be asked is: for some of the things, one
at least, a question each, and *yes* stands for *each one who is asked says yes*. This file reads
that for quantum things.

What is proved here, in plain words:

* `several_of_table`: `n` quantum things in a matrix with the trace one, taken as one, answer as
  one quantum thing does that is in this matrix and is asked the list `listOfMany E` (the matrices
  of the questions side by side, the matrix one for those who are not asked).
* `fullList_carried`: a full list stays full if the rows of all matrices are given other names. So
  the list for several things can be read with the rows `Fin (N ^ n)`; `severalList` is this list,
  and `fullList_severalList` says that it is full if the list for one thing is.
* `several_mem`: a way of `n` quantum things, taken as one, is a way of one quantum thing with
  `N ^ n` levels that is asked the list `severalList E n`; `several_of_way` is the way back.

The way: if one adds up the chances of all rows of answers in which each one who is asked says yes,
then for one who is not asked the matrices of yes and of no add up to the matrix one.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize
open scoped ComplexOrder

namespace Several

/-! ## Other names for the rows -/

section Carried

variable {Q a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The matrices of a list, with other names for the rows. -/
def carried (e : a ≃ b) (E : Q → Matrix b b ℂ) : Q → Matrix a a ℂ := fun q => (E q).submatrix e e

omit [Fintype a] [Fintype b] in
theorem withOne_carried (e : a ≃ b) (E : Q → Matrix b b ℂ) :
    withOne (carried e E) = Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm ∘ withOne E := by
  funext o
  rcases o with _ | q
  · exact (Matrix.submatrix_one_equiv e).symm
  · rfl

omit [Fintype a] [Fintype b] in
theorem answer_carried (e : a ≃ b) (E : Q → Matrix b b ℂ) (q : Q) (c : Bool) :
    answer (carried e E) q c = (answer E q c).submatrix e e :=
  answer_submatrix E e q c

omit [Fintype a] [Fintype b] in
/-- **Other names for the rows** make a full list of a full list. -/
theorem fullList_carried (e : a ≃ b) {E : Q → Matrix b b ℂ} (hE : FullList E) :
    FullList (carried e E) := by
  refine ⟨fun q c => ?_, ?_, ?_⟩
  · rw [answer_carried]
    exact (hE.not_below q c).submatrix e
  · rw [withOne_carried]
    exact hE.apart.map' (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap
      (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).ker
  · rw [withOne_carried, Set.range_comp]
    have h := Submodule.map_span (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap
      (Set.range (withOne E))
    rw [top_le_iff.mp hE.enough, Submodule.map_top, LinearEquiv.range] at h
    exact h.le

/-- The chances do not hang on the names of the rows. -/
theorem chances_carried (e : a ≃ b) (E : Q → Matrix b b ℂ) (r : Matrix b b ℂ) :
    chances (carried e E) (r.submatrix e e) = chances E r := by
  funext q c
  rw [chances, chances, answer_carried, trace_submatrix]

/-- The ways that density matrices give do not hang on the names of the rows. -/
theorem ways_carried (e : a ≃ b) (E : Q → Matrix b b ℂ) (x : Way Q) :
    (∃ r, Density r ∧ chances (carried e E) r = x) ↔ ∃ r, Density r ∧ chances E r = x := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r.submatrix e.symm e.symm, density_submatrix e.symm hr, ?_⟩
    rw [← chances_carried e, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
      Matrix.submatrix_id_id]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.submatrix e e, density_submatrix e hr, chances_carried e E r⟩

end Carried

/-! ## Each one who is asked says yes -/

section Yes

variable {Q : Type*} {N n : ℕ}

/-- **Each one who is asked says yes.** Add up the matrices of all rows of answers in which each
one who is asked says yes. (Those who are not asked are written down as if they were asked `q0`.)
What comes out are the matrices of the questions side by side, with the matrix one for each who is
not asked. -/
theorem sum_yes (E : Q → Matrix (Fin N) (Fin N) ℂ) (q0 : Q) (o : Fin n → Option Q) :
    (∑ a : Fin n → Bool, if ∀ i, (o i).isSome → a i = true then
      answerOfRow E (fun i => (o i).getD q0) a else 0) = sideBySide E o := by
  ext k l
  rw [Matrix.sum_apply]
  have h1 : ∀ a : Fin n → Bool, (if ∀ i, (o i).isSome → a i = true then
      answerOfRow E (fun i => (o i).getD q0) a else 0) k l =
      ∏ i, if (o i).isSome → a i = true then answer E ((o i).getD q0) (a i) (k i) (l i) else 0 := by
    intro a
    rw [Fintype.prod_ite_zero]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Fintype.prod_sum fun i b =>
    if (o i).isSome → b = true then answer E ((o i).getD q0) b (k i) (l i) else 0]
  change _ = ∏ i, withOne E (o i) (k i) (l i)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  rcases o i with _ | q
  · have h2 := congrFun (congrFun (answer_sum E q0) (k i)) (l i)
    simpa [withOne] using h2
  · simp [withOne, answer]

/-- How likely it is that each one who is asked says yes, for `n` quantum things in the matrix `R`:
the trace of `R` times the matrices of the questions side by side. -/
theorem allSayYes_table [Nonempty Q] (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n)
    (o : Fin n → Option Q) : allSayYes (tableOfRow E R) o = (R * sideBySide E o).trace.re := by
  rw [← sum_yes E (Classical.arbitrary Q) o, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rfl
  · rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- **Several quantum things taken as one.** If `n` quantum things are in a matrix `R` with the
trace one, then, taken as one, they answer as one quantum thing does that is in the matrix `R` and
is asked the questions side by side. -/
theorem several_of_table [Nonempty Q] (E : Q → Matrix (Fin N) (Fin N) ℂ) {R : Mat N n}
    (hR : R.trace = 1) :
    severalAsOne (tableOfRow E R) = chances (listOfMany (ι := Fin n) E) R := by
  funext o b
  cases b
  · change 1 - allSayYes (tableOfRow E R) o.1 = (R * (1 - sideBySide E o.1)).trace.re
    rw [allSayYes_table, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hR, Complex.sub_re,
      Complex.one_re]
  · exact allSayYes_table E R o.1

end Yes

/-! ## The list for several things -/

section List

variable {Q : Type} {N : ℕ}

/-- The rows for `n` things with `N` levels each: there are `N ^ n` of them. -/
noncomputable def rowsOf (N n : ℕ) : Fin (N ^ n) ≃ (Fin n → Fin N) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- **The list of questions to `n` quantum things taken as one:** the matrices of the questions
side by side, the rows counted through from the first to the last of the `N ^ n`. -/
noncomputable def severalList (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    OfSeveral Q n → Matrix (Fin (N ^ n)) (Fin (N ^ n)) ℂ :=
  carried (rowsOf N n) (listOfMany (ι := Fin n) E)

/-- **The questions to `n` things taken as one are a full list,** for `N ^ n` levels, if the
questions to one thing are a full and finite list for `N` levels. -/
theorem fullList_severalList [Fintype Q] {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E)
    (n : ℕ) : FullList (severalList E n) :=
  fullList_carried _ (fullList_listOfMany hE)

/-- The chances of `n` quantum things in a matrix with the trace one, taken as one, read with the
list for `N ^ n` levels. -/
theorem several_of_table_list [Nonempty Q] (E : Q → Matrix (Fin N) (Fin N) ℂ) {n : ℕ} {R : Mat N n}
    (hR : R.trace = 1) : severalAsOne (tableOfRow E R) =
      chances (severalList E n) (R.submatrix (rowsOf N n) (rowsOf N n)) := by
  rw [several_of_table E hR]
  exact (chances_carried (rowsOf N n) (listOfMany (ι := Fin n) E) R).symm

/-- **A way of `n` quantum things, taken as one, is a way of one quantum thing** with `N ^ n`
levels that is asked the list for several. -/
theorem several_mem [Nonempty Q] {E : Q → Matrix (Fin N) (Fin N) ℂ} {n : ℕ} {w : Row Q n}
    (hw : w ∈ quantumRows E n) : severalAsOne w ∈ quantumWays (severalList E n) := by
  obtain ⟨R, hR, rfl⟩ := hw
  exact ⟨_, density_submatrix (rowsOf N n) hR, (several_of_table_list E hR.trace_one).symm⟩

/-- **And each such way comes up:** each way of one quantum thing with `N ^ n` levels that is asked
the list for several is a way of `n` quantum things, taken as one. -/
theorem several_of_way [Nonempty Q] {E : Q → Matrix (Fin N) (Fin N) ℂ} {n : ℕ}
    {x : Way (OfSeveral Q n)} (hx : x ∈ quantumWays (severalList E n)) :
    ∃ w ∈ quantumRows E n, severalAsOne w = x := by
  obtain ⟨r, hr, rfl⟩ := hx
  have h1 := density_submatrix (rowsOf N n).symm hr
  refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
  rw [several_of_table_list E h1.trace_one, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
    Matrix.submatrix_id_id]

/-- `n` quantum things taken as one can be in just the ways of one quantum thing with `N ^ n`
levels that is asked the list for several. -/
theorem several_quantumRows [Nonempty Q] (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    severalAsOne '' quantumRows E n = quantumWays (severalList E n) := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact several_mem hw
  · intro hx
    obtain ⟨w, hw, h⟩ := several_of_way hx
    exact ⟨w, hw, h⟩

end List

end Several

end HalfATrade
