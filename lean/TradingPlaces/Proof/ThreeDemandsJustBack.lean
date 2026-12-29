import TradingPlaces.Proof.FourDemandsBackKinds
import TradingPlaces.Proof.FourDemandsGatheredNotLess
import TradingPlaces.Proof.ThreeDemandsWords

/-!
# Three demands: the way back, from quantum things to the demands (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is the first half of *just these* in step 12 of the argument by hand (a note that is not here).
Given is a list of matrices for the questions, in which neither the matrix of yes nor that of no is
below nought. (That the list tells all is not needed here.) The groups at the beginning are in ways
in which so many quantum things can be together, and a step is half the trade.

What is proved here, in plain words:

* `quantum_of_what_can_come`: then all that comes about is in ways in which so many quantum things
  can be together.
* `quantum_beginnings_meet_the_three`: and the three demands are met.

The way: two groups side by side have the product of their matrices, a step turns the matrix by half
the trade at two places, a toss mixes two matrices, and what is left when one has answered is again
a density matrix, once it is scaled.
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n m : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}

namespace Three

/-- **No matrix of an answer is below nought,** neither that of yes nor that of no. -/
def NotBelow (E : Q → Matrix (Fin N) (Fin N) ℂ) : Prop := ∀ q a, (answer E q a).PosSemidef

theorem answers_row (hE : NotBelow E) (x : Fin n → Q) (a : Fin n → Bool) :
    (answerOfRow E x a).PosSemidef := product_posSemidef fun i => hE (x i) (a i)

/-- The table of a density matrix of `n` things is a row of chances, if no matrix of an answer is
below nought. -/
theorem chances_of_table (hE : NotBelow E) {R : Mat N n} (hR : Density R) :
    ChancesOfRow (tableOfRow E R) where
  not_below x a := (Complex.nonneg_iff.mp (trace_mul_nonneg hR.not_below (answers_row hE x a))).1
  add_up x := by rw [sum_tableOfRow, hR.trace_one, Complex.one_re]
  others_by_themselves := others_tableOfRow E R

/-- The matrix of the two at `i` and `j` once the others have answered is Hermitian, if that of the
whole is and if the matrices of the answers are. -/
theorem pairOnce_hermitian (hE : NotBelow E) {R : Mat N n} (hR : R.IsHermitian) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) : (pairOnce E R i j x a).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext p r
  simp only [pairOnce, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    withTheTwo_conj i j _ fun m => (hE (x m) (a m)).isHermitian, Matrix.conjTranspose_single,
    star_one, Matrix.trace_mul_comm, hR.eq]

/-! ## Two groups side by side -/

/-- The matrix of two groups side by side: the product of their matrices. -/
def besideMat (R : Mat N n) (S : Mat N m) : Mat N (n + m) :=
  (R ⊗ₖ S).submatrix (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm

theorem density_besideMat {R : Mat N n} {S : Mat N m} (hR : Density R) (hS : Density S) :
    Density (besideMat R S) :=
  ⟨(hR.not_below.kronecker hS.not_below).submatrix _, by
    rw [besideMat, trace_submatrix_equiv, Matrix.trace_kronecker, hR.trace_one, hS.trace_one,
      one_mul]⟩

theorem answerOfRow_beside (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin (n + m) → Q)
    (a : Fin (n + m) → Bool) : answerOfRow E x a =
      besideMat (answerOfRow E (fun i => x (Fin.castAdd m i)) fun i => a (Fin.castAdd m i))
        (answerOfRow E (fun j => x (Fin.natAdd n j)) fun j => a (Fin.natAdd n j)) := by
  ext u v
  rw [answerOfRow_eq, product_apply, Fin.prod_univ_add]
  rfl

/-- **Two groups side by side** have the product of the two matrices. Condition: both matrices are
Hermitian, and no matrix of an answer is below nought. -/
theorem table_besideMat (hE : NotBelow E) {R : Mat N n} {S : Mat N m} (hR : R.IsHermitian)
    (hS : S.IsHermitian) :
    tableOfRow E (besideMat R S) = sideBySideRows (tableOfRow E R) (tableOfRow E S) := by
  funext x a
  have h1 := ofReal_trace_mul hR
    (answers_row hE (fun i => x (Fin.castAdd m i)) fun i => a (Fin.castAdd m i)).isHermitian
  have h2 := ofReal_trace_mul hS
    (answers_row hE (fun j => x (Fin.natAdd n j)) fun j => a (Fin.natAdd n j)).isHermitian
  rw [tableOfRow, answerOfRow_beside, besideMat, besideMat, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← h1, ← h2,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

/-- Two things, each on its own, have the product of the two matrices, under the same
conditions. -/
theorem own_table (hE : NotBelow E) {r s : Matrix (Fin N) (Fin N) ℂ} (hr : r.IsHermitian)
    (hs : s.IsHermitian) : onTheirOwn (chances E r) (chances E s) = table E (r ⊗ₖ s) := by
  funext p a q b
  have h1 := ofReal_trace_mul hr (hE p a).isHermitian
  have h2 := ofReal_trace_mul hs (hE q b).isHermitian
  simp only [onTheirOwn, chances, table]
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← h1, ← h2, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]

/-- A way of one thing among the ways of a row of one quantum thing. -/
theorem byItself_quantum {w : Row Q 1} (h : w ∈ quantumRows E 1) :
    ∃ r, Density r ∧ chances E r = byItself w := by
  obtain ⟨R, hR, rfl⟩ := h
  refine ⟨toOne R, toOne_density.mpr hR, rowOfOne_injective ?_⟩
  rw [table_toOne]
  exact (rowOfOne_back _).symm

end Three

open Three

/-! ## What comes about is quantum -/

/-- **What can come about is quantum.** Conditions: neither the matrix of yes nor that of no is
below nought, for each question; a step is half the trade; and the groups that are there at the
beginning are in ways in which so many quantum things can be together that are asked these
questions. Then all that can come about for `n` of the things is so, too. -/
theorem quantum_of_what_can_come (hE : ∀ q a, (answer E q a).PosSemidef)
    (hT : StepIsHalfTheTrade E W.step) (hG : ∀ n, W.groups n ⊆ quantumRows E n) {n : ℕ}
    {w : Row Q n} (h : CanComeAbout W n w) : w ∈ quantumRows E n := by
  induction h with
  | there h => exact hG _ h
  | beside _ _ ihw ihv =>
    obtain ⟨R, hR, rfl⟩ := ihw
    obtain ⟨S, hS, rfl⟩ := ihv
    exact ⟨_, density_besideMat hR hS,
      table_besideMat hE hR.not_below.isHermitian hS.not_below.isHermitian⟩
  | step i j hij _ ih =>
    obtain ⟨R, hR, rfl⟩ := ih
    exact ⟨_, density_halfAt_turn i j hR, (Gather.stepAmong_table E R hij W.step fun y a =>
      hT _ (pairOnce_hermitian hE hR.not_below.isHermitian i j y a)).symm⟩
  | toss c h0 h1 _ _ ihw ihv =>
    obtain ⟨R, hR, rfl⟩ := ihw
    obtain ⟨S, hS, rfl⟩ := ihv
    exact ⟨_, hR.mix hS h0 h1, tableOfRow_toss E R S c⟩
  | heard i q b m hm _ hs ih =>
    obtain ⟨R, hR, rfl⟩ := ih
    have h1 : (leftOnce i R (answer E q b)).trace.re = m := by
      rw [← sum_andTheOneAt E i R q b fun _ => q]
      exact hs _
    rw [andTheOneAt_scaled]
    refine ⟨_, ?_, rfl⟩
    rw [← h1] at hm ⊢
    exact density_leftOnce i hR.not_below (hE q b) hm

/-! ## The demands -/

/-- **From quantum things back to the three demands.** Conditions: neither the matrix of yes nor
that of no is below nought, for each question; a step is half the trade; and the groups that are
there at the beginning are in ways in which so many quantum things can be together that are asked
these questions. Then the three demands are met: whatever can come about, all answers come by
chance; two steps are the trade for any two things that are each on their own; and where a toss has
settled which of two such things is in the one way and which in the other, a step changes nothing.
(That the list of questions tells all is not needed, nor that it is finite, nor that a thing can be
in more than one way.) -/
theorem quantum_beginnings_meet_the_three (hE : ∀ q a, (answer E q a).PosSemidef)
    (hT : StepIsHalfTheTrade E W.step) (hG : ∀ n, W.groups n ⊆ quantumRows E n) :
    ∀ i, AsksOfAny W i := by
  intro i
  fin_cases i
  · intro n w hw
    obtain ⟨R, hR, rfl⟩ := quantum_of_what_can_come hE hT hG hw
    exact chances_of_table hE hR
  · intro v w hv hw
    obtain ⟨r, hr, h1⟩ := byItself_quantum (quantum_of_what_can_come hE hT hG hv)
    obtain ⟨s, hs, h2⟩ := byItself_quantum (quantum_of_what_can_come hE hT hG hw)
    have hr' := hr.not_below.isHermitian
    have hs' := hs.not_below.isHermitian
    have h3 := hr.kronecker hs
    rw [← h1, ← h2, own_table hE hr' hs', own_table hE hs' hr', hT _ h3.not_below.isHermitian,
      hT _ h3.turn.not_below.isHermitian, Gather.turn_twice]
  · intro v w hv hw
    obtain ⟨r, hr, h1⟩ := byItself_quantum (quantum_of_what_can_come hE hT hG hv)
    obtain ⟨s, hs, h2⟩ := byItself_quantum (quantum_of_what_can_come hE hT hG hw)
    have h3 := (hr.kronecker hs).mix (hs.kronecker hr) (c := 1 / 2) (by norm_num) (by norm_num)
    rw [← h1, ← h2, eitherWay, own_table hE hr.not_below.isHermitian hs.not_below.isHermitian,
      own_table hE hs.not_below.isHermitian hr.not_below.isHermitian, ← table_toss,
      hT _ h3.not_below.isHermitian, halfSwap_leaves]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, swap_kronecker]
    rw [add_comm]
    norm_num

end HalfATrade
