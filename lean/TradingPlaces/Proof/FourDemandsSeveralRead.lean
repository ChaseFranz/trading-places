import TradingPlaces.Proof.FourDemandsSeveralGroups

/-!
# Four demands: what single things tell of the wholes (part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

There are `m * n` single things, and one takes them as `m` wholes of `n` things each. If one knows
how likely each row of answers of the single things is, one also knows how likely each row of
answers of the wholes is: a whole says yes if each one of its things who is asked says yes, and no
if not.

What is proved here, in plain words:

* `Several.readWholes_table`: for quantum things this reading is the table of the same matrix, read
  with the list for several things.
* `Several.readWholes_tells`: nothing is lost by the reading: what is told of the wholes tells what
  is told of the single things.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several

namespace Several

/-- **What single things tell of the wholes.** There are `m` wholes of `n` things each, and `w`
tells how likely each row of answers of the single things is. The whole at `j` is asked `o j`, a
question each for some of its things. It says yes if each one who is asked says yes, and no if not.
This is how likely the row `a` of answers of the wholes is. (Those who are not asked are written
down as if they were asked some question or other and nobody had listened.) -/
noncomputable def readWholes {Q : Type*} [Nonempty Q] (m n : ℕ) (w : Row Q (m * n)) :
    Row (OfSeveral Q n) m := fun o a =>
  ∑ c : Fin (m * n) → Bool,
    if ∀ j, (a j = true ↔ ∀ i, ((o j).1 i).isSome → c (finProdFinEquiv (j, i)) = true) then
      w (fun t => ((o (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2).getD
        (Classical.arbitrary Q)) c else 0

section Answers

variable {Q : Type*} {N m n : ℕ}

/-- The matrices of all rows of answers of `n` things with which the whole says `b`, added up. -/
theorem sum_says (E : Q → Matrix (Fin N) (Fin N) ℂ) (q0 : Q) (o : OfSeveral Q n) (b : Bool) :
    (∑ c : Fin n → Bool, if (b = true ↔ ∀ i, (o.1 i).isSome → c i = true) then
      answerOfRow E (fun i => (o.1 i).getD q0) c else 0) =
        answer (listOfMany (ι := Fin n) E) o b := by
  have h1 := sum_yes E q0 o.1
  cases b
  · have h2 := sum_answerOfRow E fun i => (o.1 i).getD q0
    change _ = 1 - EverySize.sideBySide E o.1
    rw [← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : ∀ i, (o.1 i).isSome → c i = true
    · rw [ite_eq_left h, ite_eq_right fun h' => Bool.false_ne_true (h'.mpr h), sub_self]
    · rw [ite_eq_right h, ite_eq_left
        ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => absurd h' h⟩, sub_zero]
  · refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : ∀ i, (o.1 i).isSome → c i = true
    · rw [ite_eq_left h, ite_eq_left ⟨fun _ => h, fun _ => rfl⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h'.mp rfl)]

/-- A row for `m * n` things as a row for `m` wholes of `n` things each. -/
noncomputable def wholesRows (N m n : ℕ) : (Fin (m * n) → Fin N) ≃ (Fin m → Fin (N ^ n)) :=
  ((Equiv.curry (Fin m) (Fin n) (Fin N)).symm.trans
    (finProdFinEquiv.arrowCongr (Equiv.refl (Fin N)))).symm.trans
      ((Equiv.refl (Fin m)).arrowCongr (rowsOf N n).symm)

theorem wholesRows_apply (k : Fin (m * n) → Fin N) (j : Fin m) :
    rowsOf N n (wholesRows N m n k j) = fun i => k (finProdFinEquiv (j, i)) := by
  change rowsOf N n ((rowsOf N n).symm fun i => k (finProdFinEquiv (j, i))) = _
  rw [Equiv.apply_symm_apply]

/-- The matrix of an answer of a whole, with the rows of the list for several. -/
theorem answer_severalList {Q : Type} (E : Q → Matrix (Fin N) (Fin N) ℂ) (o : OfSeveral Q n)
    (b : Bool) : answer (severalList E n) o b =
      (answer (listOfMany (ι := Fin n) E) o b).submatrix (rowsOf N n) (rowsOf N n) :=
  answer_carried _ _ _ _

end Answers

section Table

variable {Q : Type} [Nonempty Q] {N m n : ℕ}

/-- **What quantum things tell of the wholes** is the table of the same matrix, the rows read as
rows for wholes, and the list for one thing changed for the list for several. This holds for any
matrix. -/
theorem readWholes_table (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N (m * n)) :
    readWholes m n (tableOfRow E R) = tableOfRow (severalList E n)
      (R.submatrix (wholesRows N m n).symm (wholesRows N m n).symm) := by
  funext o a
  -- the matrices of the rows of answers of the single things, added up
  have key : (∑ c : Fin (m * n) → Bool,
      if ∀ j, (a j = true ↔ ∀ i, ((o j).1 i).isSome → c (finProdFinEquiv (j, i)) = true) then
        answerOfRow E (fun t => ((o (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2).getD
          (Classical.arbitrary Q)) c else 0) =
      (answerOfRow (severalList E n) o a).submatrix (wholesRows N m n) (wholesRows N m n) := by
    ext k l
    let e : (Fin m → Fin n → Bool) ≃ (Fin (m * n) → Bool) :=
      (Equiv.curry (Fin m) (Fin n) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))
    have he : ∀ c j i, e c (finProdFinEquiv (j, i)) = c j i := by
      intro c j i
      change c (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 = c j i
      rw [Equiv.symm_apply_apply]
    rw [Matrix.sum_apply, ← e.sum_comp]
    have h1 : ∀ c : Fin m → Fin n → Bool,
        (if ∀ j, (a j = true ↔ ∀ i, ((o j).1 i).isSome → e c (finProdFinEquiv (j, i)) = true) then
          answerOfRow E (fun t => ((o (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2).getD
            (Classical.arbitrary Q)) (e c) else 0) k l =
        ∏ j, (if (a j = true ↔ ∀ i, ((o j).1 i).isSome → c j i = true) then
          answerOfRow E (fun i => ((o j).1 i).getD (Classical.arbitrary Q)) (c j) else 0)
            (fun i => k (finProdFinEquiv (j, i))) (fun i => l (finProdFinEquiv (j, i))) := by
      intro c
      have h2 : ∀ j, (if (a j = true ↔ ∀ i, ((o j).1 i).isSome → c j i = true) then
          answerOfRow E (fun i => ((o j).1 i).getD (Classical.arbitrary Q)) (c j) else 0)
            (fun i => k (finProdFinEquiv (j, i))) (fun i => l (finProdFinEquiv (j, i))) =
          if (a j = true ↔ ∀ i, ((o j).1 i).isSome → c j i = true) then
            answerOfRow E (fun i => ((o j).1 i).getD (Classical.arbitrary Q)) (c j)
              (fun i => k (finProdFinEquiv (j, i)))
                (fun i => l (finProdFinEquiv (j, i))) else 0 := by
        intro j
        split_ifs <;> rfl
      rw [Finset.prod_congr rfl fun j _ => h2 j, Fintype.prod_ite_zero]
      simp only [he]
      by_cases h : ∀ j, (a j = true ↔ ∀ i, ((o j).1 i).isSome → c j i = true)
      · rw [ite_eq_left h, ite_eq_left h]
        change ∏ t, answer E _ (e c t) (k t) (l t) = _
        rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
        rw [he, Equiv.symm_apply_apply]
      · rw [ite_eq_right h, ite_eq_right h]
        rfl
    rw [Finset.sum_congr rfl fun c _ => h1 c, ← Fintype.prod_sum fun j (b : Fin n → Bool) =>
      (if (a j = true ↔ ∀ i, ((o j).1 i).isSome → b i = true) then
        answerOfRow E (fun i => ((o j).1 i).getD (Classical.arbitrary Q)) b else 0)
          (fun i => k (finProdFinEquiv (j, i))) (fun i => l (finProdFinEquiv (j, i)))]
    change _ = ∏ j, answer (severalList E n) (o j) (a j) (wholesRows N m n k j)
      (wholesRows N m n l j)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Matrix.sum_apply, sum_says, answer_severalList, Matrix.submatrix_apply, wholesRows_apply,
      wholesRows_apply]
  have h3 : readWholes m n (tableOfRow E R) o a = (R * (∑ c : Fin (m * n) → Bool,
      if ∀ j, (a j = true ↔ ∀ i, ((o j).1 i).isSome → c (finProdFinEquiv (j, i)) = true) then
        answerOfRow E (fun t => ((o (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2).getD
          (Classical.arbitrary Q)) c else 0)).trace.re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rfl
    · rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  rw [h3, key, tableOfRow, ← trace_submatrix (wholesRows N m n), Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- **Nothing is lost by the reading.** For a full and finite list for one thing, one question at
least, and wholes of one thing or more: if two Hermitian matrices of `m * n` things tell the same of
the wholes, they are the same. -/
theorem readWholes_tells [Fintype Q] {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E)
    {R S : Mat N (m * (n + 1))} (hR : R.IsHermitian) (hS : S.IsHermitian)
    (h : readWholes m (n + 1) (tableOfRow E R) = readWholes m (n + 1) (tableOfRow E S)) :
    R = S := by
  rw [readWholes_table, readWholes_table] at h
  have h1 := table_tells (fullList_severalList hE (n + 1)) (hR.submatrix _) (hS.submatrix _) h
  have h2 := congrArg (fun X : Matrix _ _ ℂ => X.submatrix (wholesRows N m (n + 1))
    (wholesRows N m (n + 1))) h1
  simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using h2

end Table

end Several

end HalfATrade
