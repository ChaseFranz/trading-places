import TradingPlaces.Proof.AnyNumberTableMore

/-!
# Any number of things: two among many are two (part 4)

**What is proved here.** More than the claims need, for later use.

* `AnyNumber.pairOnce_leftOnce`: the pair that is left once all the others have answered is left,
  too, if they answer one after the other.
* `AnyNumber.two_among_many`: so, if the demands 0 and 4 are met and the trade of a way of two is a
  way of two, any two among many are in one of the ways of two, once the others have answered.
* `AnyNumber.trade_mem_two`: the trade of a way of two is a way of two, by the demands 0, 5 and 6.
* `AnyNumber.step_in_many`: if a step does half the trade to all ways of two, a step of two among
  many is half the trade of the two, by the demands 0, 4, 5 and 6.

**The way, in plain words.** If there are more than two, there is a third. When it has answered,
the others are one fewer, and by the demand 4 they are in one of the ways of so many. So one goes
down to two. There the two may come in the other order, and for this the trade is needed: it is two
steps.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## The pair and the rest, taken in another order -/

theorem prod_others (i j : Fin n) (f : Fin n → ℂ) :
    ∏ m : {m : Fin n // m ≠ i ∧ m ≠ j}, f m = ∏ m, if m ≠ i ∧ m ≠ j then f m else 1 := by
  rw [← Finset.prod_filter]
  exact (Finset.prod_subtype _ (fun m => by simp) f).symm

/-- The two at `j` and `i` are the two at `i` and `j`, traded. -/
theorem withTheTwo_comm (i j : Fin n) (M : PairMat N) (B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    withTheTwo j i M B = withTheTwo i j (swap (Fin N) * M * swap (Fin N)) B := by
  ext k l
  rw [withTheTwo_apply, withTheTwo_apply, Levels.swap_mul, Levels.mul_swap,
    prod_others j i fun m => B m (k m) (l m), prod_others i j fun m => B m (k m) (l m)]
  simp only [Matrix.submatrix_apply, Prod.swap_prod_mk, id_eq, and_comm]

theorem pairOnce_comm (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) :
    pairOnce E R j i x a = swap (Fin N) * pairOnce E R i j x a * swap (Fin N) := by
  refine eq_of_trace_mul fun M => ?_
  rw [trace_pairOnce_mul, withTheTwo_comm, ← trace_pairOnce_mul]
  have h := Matrix.trace_mul_comm (swap (Fin N)) (pairOnce E R i j x a * (swap (Fin N) * M))
  simp only [Matrix.mul_assoc] at h ⊢
  exact h.symm

/-- The one at `m`, which is neither of the two, has its answer, and the pair is left with the
others. -/
theorem putAt_withTheTwo (m : Fin (n + 1)) (i j : Fin n) (M : PairMat N)
    (B : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) :
    putAt m (B m) (withTheTwo i j M fun k => B (m.succAbove k)) =
      withTheTwo (m.succAbove i) (m.succAbove j) M B := by
  ext k l
  rw [putAt_apply, withTheTwo_apply, withTheTwo_apply,
    prod_others i j fun r => B (m.succAbove r) (k (m.succAbove r)) (l (m.succAbove r)),
    prod_others (m.succAbove i) (m.succAbove j) fun r => B r (k r) (l r),
    Fin.prod_univ_succAbove _ m]
  have h : m ≠ m.succAbove i ∧ m ≠ m.succAbove j :=
    ⟨(Fin.succAbove_ne m i).symm, (Fin.succAbove_ne m j).symm⟩
  simp only [ite_eq_left h, ne_eq, Fin.succAbove_right_inj]
  ring

/-- **One after the other.** The pair that is left once all the others have answered is left, too,
if first the one at `m` answers and then the rest. This holds for any matrix. -/
theorem pairOnce_leftOnce (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N (n + 1)) (m : Fin (n + 1))
    (i j : Fin n) (x : Fin (n + 1) → Q) (a : Fin (n + 1) → Bool) :
    pairOnce E (leftOnce m R (answer E (x m) (a m))) i j (fun k => x (m.succAbove k))
      (fun k => a (m.succAbove k)) = pairOnce E R (m.succAbove i) (m.succAbove j) x a := by
  refine eq_of_trace_mul fun M => ?_
  rw [trace_pairOnce_mul, trace_pairOnce_mul, trace_leftOnce_mul]
  exact congrArg (fun Z => (R * Z).trace)
    (putAt_withTheTwo m i j M fun k => answer E (x k) (a k))

theorem pairOnce_smul (E : Q → Matrix (Fin N) (Fin N) ℂ) (c : ℝ) (R : Mat N n) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) : pairOnce E (c • R) i j x a = c • pairOnce E R i j x a := by
  refine eq_of_trace_mul fun M => ?_
  rw [trace_pairOnce_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    trace_pairOnce_mul]

/-- With two things there are no others, and the pair is all there is. -/
theorem pairOnce_two (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N 2) (x : Fin 2 → Q)
    (a : Fin 2 → Bool) : pairOnce E R 0 1 x a = toTwo R := by
  refine eq_of_trace_mul fun M => ?_
  have h : (withTheTwo 0 1 M fun m => answer E (x m) (a m)) = ofTwo M := by
    ext k l
    rw [withTheTwo_apply, prod_others 0 1 fun m => answer E (x m) (a m) (k m) (l m),
      Fin.prod_univ_two, ofTwo_apply]
    simp
  rw [trace_pairOnce_mul, h, ← ofTwo_toTwo R, ofTwo_mul, trace_ofTwo, toTwo_ofTwo]

/-! ## Two among many are two -/

/-- The step of a row of two is the step of the two, if the four chances add up to one. -/
theorem step_of_two_row (step : Both Q → Both Q) {s : Both Q}
    (h : ∀ p q, ∑ b, ∑ d, s p b q d = 1) :
    stepOfTwo step 0 1 (rowOfTwo s) = rowOfTwo (step s) := by
  have h1 : ∀ x a, theTwoAt (rowOfTwo s) 0 1 x a = s := by
    intro x a
    funext p b q d
    simp [theTwoAt, rowOfTwo]
  funext x a
  rw [stepOfTwo, othersAnswer, h1, h]
  simp [rowOfTwo]

/-- By the demands 0 and 5 a step leads from a way of two to a way of two. -/
theorem step_mem_two (M : Many Q) (d0 : Asked M 0) (d5 : Asked M 5) {s : Both Q} (hs : s ∈ M.two) :
    M.step s ∈ M.two := by
  have h1 : rowOfTwo s ∈ M.rows 2 := hs
  have h2 : ∀ p q, ∑ b, ∑ d, s p b q d = 1 := by
    intro p q
    have h3 := (d0 2 _ h1).add_up ![p, q]
    rw [← h3, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have h4 := d5 2 _ h1 0 1 (by decide)
  rwa [step_of_two_row M.step h2] at h4

/-- By the demands 0, 5 and 6 the trade of a way of two is a way of two. -/
theorem trade_mem_two (M : Many Q) (d0 : Asked M 0) (d5 : Asked M 5) (d6 : Asked M 6) {s : Both Q}
    (hs : s ∈ M.two) : trade s ∈ M.two := by
  have h := step_mem_two M d0 d5 (step_mem_two M d0 d5 hs)
  rwa [d6 s hs] at h

/-- If one of the two is not the other and there are three places at least, there is a third place.
-/
theorem exists_third {i j : Fin (n + 3)} : ∃ m, m ≠ i ∧ m ≠ j := by
  by_contra h
  push Not at h
  have h1 : (Finset.univ : Finset (Fin (n + 3))) ⊆ {i, j} := by
    intro m _
    by_cases hm : m = i
    · simp [hm]
    · simp [h m hm]
  have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **Two among many are two.** Let the demands 0 and 4 be met, and let the trade of a way of two
be a way of two. Take a full list and a Hermitian matrix `R` whose table is a way of `n` things. If
`i` is not `j` and the others, asked as in `x`, can answer as in `a`, then the two at `i` and `j`
are together in one of the ways in which two can be. -/
theorem two_among_many (hE : FullList E) (M : Many Q) (d0 : Asked M 0) (d4 : Asked M 4)
    (ht : ∀ s ∈ M.two, trade s ∈ M.two) : ∀ (n : ℕ) (R : Mat N n), R.IsHermitian →
      tableOfRow E R ∈ M.rows n → ∀ (i j : Fin n), i ≠ j → ∀ x a,
        (pairOnce E R i j x a).trace.re ≠ 0 →
          table E ((pairOnce E R i j x a).trace.re⁻¹ • pairOnce E R i j x a) ∈ M.two
  | 0, _, _, _, i, _, _, _, _, _ => i.elim0
  | 1, _, _, _, i, j, hij, _, _, _ => absurd (Subsingleton.elim i j) hij
  | 2, R, hR, hw, i, j, hij, x, a, _ => by
    have h1 : R.trace.re = 1 := by rw [← sum_tableOfRow E R x, (d0 2 _ hw).add_up x]
    have h2 : table E (toTwo R) ∈ M.two := by
      rw [mem_two, table_toTwo]
      exact hw
    have h3 : (toTwo R).trace.re = 1 := by rw [trace_toTwo, h1]
    have h4 : pairOnce E R 1 0 x a = swap (Fin N) * toTwo R * swap (Fin N) := by
      rw [pairOnce_comm, pairOnce_two]
    have h5 : (swap (Fin N) * toTwo R * swap (Fin N)).trace.re = 1 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Levels.swap_mul_swap, Matrix.one_mul, h3]
    have h6 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pairOnce_two, h3, inv_one, one_smul]
      exact h2
    · rw [h4, h5, inv_one, one_smul, table_swap]
      exact ht _ h2
  | n + 3, R, hR, hw, i, j, hij, x, a, h => by
    have : Nonempty Q := ⟨x i⟩
    obtain ⟨m, hi, hj⟩ := exists_third (i := i) (j := j)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    have hij' : i ≠ j := fun e => hij (congrArg _ e)
    rw [← pairOnce_leftOnce] at h ⊢
    obtain ⟨S, hS⟩ : ∃ S, S = leftOnce m R (answer E (x m) (a m)) := ⟨_, rfl⟩
    have hSH : S.IsHermitian := hS ▸ leftOnce_isHermitian m hR (answer_isHermitian hE _ _)
    have hSt : tableOfRow E S = andTheOneAt m (tableOfRow E R) (x m) (a m) := by
      rw [andTheOneAt_table, hS]
    rw [← hS] at h ⊢
    have hS0 : ∀ y b, 0 ≤ tableOfRow E S y b := by
      intro y b
      rw [hSt]
      exact (d0 _ _ hw).not_below _ _
    have hm : S.trace.re ≠ 0 := by
      intro h0
      refine h ?_
      have h1 : S = 0 := by
        refine table_tells hE hSH Matrix.isHermitian_zero ?_
        funext y b
        have h2 := sum_tableOfRow E S y
        rw [h0] at h2
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun b _ => hS0 y b).mp h2 b (Finset.mem_univ b)]
        simp [tableOfRow]
      rw [h1]
      have h3 := pairOnce_smul E 0 (0 : Mat N (n + 2)) i j (fun k => x (m.succAbove k))
        fun k => a (m.succAbove k)
      rw [zero_smul, zero_smul] at h3
      rw [h3, Matrix.trace_zero, Complex.zero_re]
    have h4 : tableOfRow E (S.trace.re⁻¹ • S) ∈ M.rows (n + 2) := by
      have h5 := d4 (n + 2) _ hw m (x m) (a m) S.trace.re hm fun y => by
        rw [← hSt, sum_tableOfRow]
      rw [← hSt] at h5
      convert h5 using 1
      funext y b
      rw [tableOfRow_smul, div_eq_inv_mul]
    have h6 := two_among_many hE M d0 d4 ht (n + 2) _ (hSH.smul (IsSelfAdjoint.all _)) h4 i j hij'
      (fun k => x (m.succAbove k)) fun k => a (m.succAbove k)
    rw [pairOnce_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h6
    have h7 := h6 (mul_ne_zero (inv_ne_zero hm) h)
    rwa [smul_smul, mul_inv, inv_inv, mul_assoc, mul_comm (_⁻¹) (S.trace.re⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hm, one_mul] at h7

/-- **The step of two among many, for a kind of thing that meets the demands.** Let the demands 0,
4, 5 and 6 be met, and let a step of two make of the table of a Hermitian matrix of pairs, if this
is a way of two, the table of half the trade. Take a full list, a Hermitian matrix `R` whose table
is a way of `n` things, and `i` not `j`. Then a step of the two at `i` and `j` is half the trade of
the two in `R`, and what comes out is a way of `n` things. -/
theorem step_in_many (hE : FullList E) (M : Many Q) (d0 : Asked M 0) (d4 : Asked M 4)
    (d5 : Asked M 5) (d6 : Asked M 6)
    (hs : ∀ T : PairMat N, T.IsHermitian → table E T ∈ M.two →
      M.step (table E T) = table E (halfSwap (Fin N) * T * (halfSwap (Fin N))ᴴ))
    {R : Mat N n} (hR : R.IsHermitian) (hw : tableOfRow E R ∈ M.rows n) {i j : Fin n}
    (hij : i ≠ j) :
    stepOfTwo M.step i j (tableOfRow E R) = tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) ∧
      tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) ∈ M.rows n := by
  have h1 : stepOfTwo M.step i j (tableOfRow E R) =
      tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) := by
    refine step_of_row E R hij M.step (fun x a h => ?_) fun x a h => ?_
    · exact hs _ ((pairOnce_isHermitian hE hR i j x a).smul (IsSelfAdjoint.all _))
        (two_among_many hE M d0 d4 (fun s => trade_mem_two M d0 d5 d6) n R hR hw i j hij x a h)
    · exact pairOnce_eq_zero_of_chances hE hR (d0 n _ hw).not_below hij x a h
  exact ⟨h1, h1 ▸ d5 n _ hw i j hij⟩

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
