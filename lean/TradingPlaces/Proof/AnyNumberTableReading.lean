import TradingPlaces.Proof.AnyNumberTableProducts

/-!
# Any number of things: from matrices to rows of chances and back (part 4)

**What is proved here.** Common ground for the parts of the proof, file 2 of 4. The list of
questions is full.

* `AnyNumber.table_tells`: two Hermitian matrices of `n` things with the same table are the same.
  The list has one question at least. (Without a question a table tells nothing:
  `no_question_tells_nothing`. With two levels or more there is a question: `question_of_levels`.)
* `AnyNumber.exists_matrix`: a row of numbers in which how likely the answers of the others are
  does not hang on what the one is asked is the table of a Hermitian matrix.
* `AnyNumber.table_withOneMore`: one more on its own, in matrices and in chances.
* `AnyNumber.andTheOneAt_table`: one of them answers, in matrices and in chances.
* `AnyNumber.sum_tableOfRow`: the chances of all rows of answers add up to the trace.

**The way, in plain words.** One thing after the other. If the last thing has answered, the others
are `n` things, and for these it is known. The answers of the last make up all matrices, so what is
left for the others after each answer tells the whole matrix. And the other way round: to each
question to the last there is a matrix for the others after a yes, and one matrix for the others if
the last is not asked. Put side by side with matrices that read off one question each
(`exists_reading`), they give the whole matrix.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## The answers of a full list -/

/-- With two levels at least a full list has a question. -/
theorem question_of_levels [Fintype Q] (hE : FullList E) (hN : 2 ≤ N) : Nonempty Q := by
  have h := hE.card_add_one
  rw [Fintype.card_fin] at h
  have h2 : 2 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  exact Fintype.card_pos_iff.mp (by omega)

theorem answer_isHermitian (hE : FullList E) (q : Q) (b : Bool) : (answer E q b).IsHermitian :=
  (hE.not_below q b).isHermitian

/-- The matrices of the answers of a full list with one question at least make up all matrices. -/
theorem answers_enough [Nonempty Q] (hE : FullList E) :
    Submodule.span ℂ (Set.range fun p : Q × Bool => answer E p.1 p.2) = ⊤ := by
  rw [← top_le_iff]
  refine hE.enough.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨_ | q, rfl⟩
  · obtain ⟨q⟩ := ‹Nonempty Q›
    rw [SetLike.mem_coe]
    have h : withOne E none = answer E q true + answer E q false := (answer_sum E q).symm
    rw [h]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨(q, true), rfl⟩)
      (Submodule.subset_span ⟨(q, false), rfl⟩)
  · exact Submodule.subset_span ⟨(q, true), rfl⟩

/-- Two linear maps that agree on the answers of a full list, with one question at least, are the
same. -/
theorem eq_on_answers [Nonempty Q] (hE : FullList E) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] V} (h : ∀ q b, f (answer E q b) = g (answer E q b)) :
    f = g :=
  LinearMap.ext_on (answers_enough hE) (by rintro _ ⟨p, rfl⟩; exact h p.1 p.2)

/-- For a full list there are Hermitian matrices, one for the matrix one and one for each question,
whose trace with the matrix of the same name is one, and nought with the others. -/
theorem exists_reading [Fintype Q] (hE : FullList E) :
    ∃ D : Option Q → Matrix (Fin N) (Fin N) ℂ, (∀ o, (D o).IsHermitian) ∧
      (D none).trace = 1 ∧ (∀ q, (D none * E q).trace = 0) ∧ (∀ q, (D (some q)).trace = 0) ∧
      (∀ q, (D (some q) * E q).trace = 1) ∧ ∀ p q, p ≠ q → (D (some p) * E q).trace = 0 := by
  classical
  choose D hD h0 h2 hp using exists_direction hE
  have hn := hE.nonempty
  have hN : (N : ℝ) ≠ 0 := by
    have := Fin.pos_iff_nonempty.mpr hn
    positivity
  have hr : ((N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)
  let r : Matrix (Fin N) (Fin N) ℂ := (N : ℝ)⁻¹ • 1
  let c : Q → ℝ := fun q => (r * E q).trace.re / 2
  have hc : ∀ q, ((c q : ℝ) : ℂ) * 2 = (r * E q).trace := by
    intro q
    have h : ((r * E q).trace.re : ℂ) = (r * E q).trace :=
      ofReal_trace_mul hr (answer_isHermitian hE q true)
    rw [← h]
    simp only [c]
    push_cast
    ring
  refine ⟨fun o => o.elim (r - ∑ q, c q • D q) fun q => (2 : ℝ)⁻¹ • D q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | q)
    · refine hr.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun q _ => ((hD q).smul (IsSelfAdjoint.all (c q))).eq
    · exact (hD q).smul (IsSelfAdjoint.all _)
  · change (r - ∑ q, c q • D q).trace = 1
    rw [Matrix.trace_sub, Matrix.trace_sum]
    simp only [Matrix.trace_smul, h0, smul_zero, Finset.sum_const_zero, sub_zero, r,
      Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hN)
  · intro q
    change ((r - ∑ q, c q • D q) * E q).trace = 0
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum,
      Finset.sum_eq_single q]
    · have h : (c q • D q * E q).trace = (r * E q).trace := by
        rw [Matrix.smul_mul, Matrix.trace_smul, h2, Complex.real_smul, hc]
      rw [h, sub_self]
    · intro p _ hpq
      rw [Matrix.smul_mul, Matrix.trace_smul, hp p q hpq.symm, smul_zero]
    · simp
  · intro q
    change ((2 : ℝ)⁻¹ • D q).trace = 0
    rw [Matrix.trace_smul, h0, smul_zero]
  · intro q
    change (((2 : ℝ)⁻¹ • D q) * E q).trace = 1
    rw [Matrix.smul_mul, Matrix.trace_smul, h2, Complex.real_smul]
    push_cast
    norm_num
  · intro p q hpq
    change (((2 : ℝ)⁻¹ • D p) * E q).trace = 0
    rw [Matrix.smul_mul, Matrix.trace_smul, hp p q hpq.symm, smul_zero]

/-! ## The matrix of a row of answers -/

theorem answerOfRow_eq (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) (a : Fin n → Bool) :
    answerOfRow E x a = product fun i => answer E (x i) (a i) := rfl

theorem answerOfRow_posSemidef (hE : FullList E) (x : Fin n → Q) (a : Fin n → Bool) :
    (answerOfRow E x a).PosSemidef :=
  product_posSemidef fun i => hE.not_below (x i) (a i)

theorem answerOfRow_isHermitian (hE : FullList E) (x : Fin n → Q) (a : Fin n → Bool) :
    (answerOfRow E x a).IsHermitian :=
  (answerOfRow_posSemidef hE x a).isHermitian

/-- For no things there is one row of answers, and its matrix is one. -/
theorem answerOfRow_zero (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin 0 → Q) (a : Fin 0 → Bool) :
    answerOfRow E x a = 1 := by
  rw [answerOfRow_eq, ← product_one]
  exact congrArg product (funext fun i => i.elim0)

/-- The one at `i` is asked `q` and says `b`, the others are asked `x` and say `a`. -/
theorem answerOfRow_insertNth (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (q : Q)
    (b : Bool) (x : Fin n → Q) (a : Fin n → Bool) :
    answerOfRow E (Fin.insertNth (α := fun _ => Q) i q x)
      (Fin.insertNth (α := fun _ => Bool) i b a) = putAt i (answer E q b) (answerOfRow E x a) := by
  rw [answerOfRow_eq, answerOfRow_eq, putAt_product]
  refine congrArg product (funext fun j => ?_)
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · simp only [Fin.insertNth_apply_same]
  · simp only [Fin.insertNth_apply_succAbove]

theorem answerOfRow_last (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin (n + 1) → Q)
    (a : Fin (n + 1) → Bool) : answerOfRow E x a =
      putAt (Fin.last n) (answer E (x (Fin.last n)) (a (Fin.last n)))
        (answerOfRow E (fun i => x i.castSucc) (fun i => a i.castSucc)) := by
  ext k l
  rw [putAt_apply]
  simp only [answerOfRow, Matrix.of_apply, Fin.succAbove_last]
  rw [Fin.prod_univ_castSucc, mul_comm]

/-- For Hermitian matrices the chances are the traces themselves. -/
theorem tableOfRow_ofReal (hE : FullList E) {R : Mat N n} (hR : R.IsHermitian) (x : Fin n → Q)
    (a : Fin n → Bool) : (tableOfRow E R x a : ℂ) = (R * answerOfRow E x a).trace :=
  ofReal_trace_mul hR (answerOfRow_isHermitian hE x a)

theorem tableOfRow_add (E : Q → Matrix (Fin N) (Fin N) ℂ) (R S : Mat N n) (x : Fin n → Q)
    (a : Fin n → Bool) : tableOfRow E (R + S) x a = tableOfRow E R x a + tableOfRow E S x a := by
  simp only [tableOfRow, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

theorem tableOfRow_sub (E : Q → Matrix (Fin N) (Fin N) ℂ) (R S : Mat N n) (x : Fin n → Q)
    (a : Fin n → Bool) : tableOfRow E (R - S) x a = tableOfRow E R x a - tableOfRow E S x a := by
  simp only [tableOfRow, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

theorem tableOfRow_smul (E : Q → Matrix (Fin N) (Fin N) ℂ) (c : ℝ) (R : Mat N n) (x : Fin n → Q)
    (a : Fin n → Bool) : tableOfRow E (c • R) x a = c * tableOfRow E R x a := by
  simp only [tableOfRow, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem tableOfRow_toss (E : Q → Matrix (Fin N) (Fin N) ℂ) (R S : Mat N n) (c : ℝ) :
    tableOfRow E (c • R + (1 - c) • S) = tossRow c (tableOfRow E R) (tableOfRow E S) := by
  funext x a
  rw [tableOfRow_add, tableOfRow_smul, tableOfRow_smul]
  rfl

/-! ## One of them answers, and one more on its own -/

/-- **The one at `i` answers.** How likely it is that the one at `i`, asked `q`, says `b`, and the
others answer as they do, is told by what is left for the others in the matrix. This holds for any
matrix. -/
theorem andTheOneAt_table (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (R : Mat N (n + 1))
    (q : Q) (b : Bool) :
    andTheOneAt i (tableOfRow E R) q b = tableOfRow E (leftOnce i R (answer E q b)) := by
  funext x a
  simp only [andTheOneAt, tableOfRow]
  rw [answerOfRow_insertNth, trace_leftOnce_mul]

/-- **One more, on its own.** For Hermitian matrices `R` and `r` the table of the two side by side
is that of `R` with one more in the chances of `r`, each on its own. -/
theorem table_withOneMore (hE : FullList E) {R : Mat N n} {r : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (hr : r.IsHermitian) :
    tableOfRow E (withOneMore R r) = oneMoreAlone (tableOfRow E R) (chances E r) := by
  funext x a
  have h1 := tableOfRow_ofReal hE hR (fun i => x i.castSucc) (fun i => a i.castSucc)
  have h2 := ofReal_trace_mul hr (answer_isHermitian hE (x (Fin.last n)) (a (Fin.last n)))
  simp only [oneMoreAlone, chances]
  rw [tableOfRow, answerOfRow_last, withOneMore_eq, putAt_mul, trace_putAt, ← h2, ← h1,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, mul_comm]

/-! ## The chances tell the matrix -/

/-- **The chances tell the matrix.** For a full list with one question at least, two Hermitian
matrices of `n` things that give the same chances to all rows of answers are the same. -/
theorem table_tells [Nonempty Q] (hE : FullList E) : ∀ {n : ℕ} {R S : Mat N n}, R.IsHermitian →
    S.IsHermitian → tableOfRow E R = tableOfRow E S → R = S
  | 0, R, S, hR, hS, h => by
    have h1 := congrFun (congrFun h fun i => i.elim0) fun i => i.elim0
    have h2 := tableOfRow_ofReal hE hR (fun i => i.elim0) fun i => i.elim0
    have h3 := tableOfRow_ofReal hE hS (fun i => i.elim0) fun i => i.elim0
    rw [answerOfRow_zero, Matrix.mul_one] at h2 h3
    have h4 : R.trace = S.trace := by rw [← h2, ← h3, h1]
    ext k l
    simpa [Matrix.trace, Subsingleton.elim k default, Subsingleton.elim l default] using h4
  | n + 1, R, S, hR, hS, h => by
    refine eq_of_leftOnce (Fin.last n) fun A => ?_
    have h1 : leftOnceMap (Fin.last n) R = leftOnceMap (Fin.last n) S := by
      refine eq_on_answers hE fun q b => ?_
      refine table_tells hE (leftOnce_isHermitian _ hR (answer_isHermitian hE q b))
        (leftOnce_isHermitian _ hS (answer_isHermitian hE q b)) ?_
      rw [leftOnceMap_apply, leftOnceMap_apply, ← andTheOneAt_table, ← andTheOneAt_table, h]
    exact LinearMap.congr_fun h1 A

/-- **Without a question a table tells nothing.** For things with one level the list with no
question at all is full, and there are two Hermitian matrices of one such thing that have the same
table and are not the same. So `table_tells` needs one question at least. -/
theorem no_question_tells_nothing : ∃ E : Fin (1 ^ 2 - 1) → Matrix (Fin 1) (Fin 1) ℂ, FullList E ∧
    ∃ R S : Mat 1 1, R.IsHermitian ∧ S.IsHermitian ∧ tableOfRow E R = tableOfRow E S ∧ R ≠ S := by
  obtain ⟨E, hE, -⟩ := exists_fullList 1 le_rfl
  exact ⟨E, hE, 1, 0, Matrix.isHermitian_one, Matrix.isHermitian_zero,
    funext fun x => (x 0).elim0, one_ne_zero⟩

/-! ## Each row of chances has a matrix -/

/-- How likely the answers of the others are does not hang on what the one at `i` is asked. (This
is one of the three things that `ChancesOfRow` asks for.) -/
def OthersByThemselves (w : Row Q n) : Prop :=
  ∀ i x a q, ∑ b, w (Function.update x i q) (Function.update a i b) =
    ∑ b, w x (Function.update a i b)

/-- To take the one at `i` out of a row and to put it back changes nothing. -/
theorem taken_back {α : Type*} (i : Fin (n + 1)) (k : Fin (n + 1) → α) :
    Fin.insertNth (α := fun _ => α) i (k i) (fun j => k (i.succAbove j)) = k :=
  Fin.insertNth_self_removeNth i k

theorem others_andTheOneAt {w : Row Q (n + 1)} (h : OthersByThemselves w) (i : Fin (n + 1)) (q : Q)
    (b : Bool) : OthersByThemselves (andTheOneAt i w q b) := by
  intro j x a p
  have h1 := h (i.succAbove j) (Fin.insertNth (α := fun _ => Q) i q x)
    (Fin.insertNth (α := fun _ => Bool) i b a) p
  simpa only [andTheOneAt, Fin.insertNth_update] using h1

/-- **Each row of chances has a matrix.** Take a full list of questions. If how likely the answers
of the others are never hangs on what the one is asked, there is a Hermitian matrix that has this
row of chances. -/
theorem exists_matrix [Fintype Q] (hE : FullList E) : ∀ {n : ℕ} (w : Row Q n),
    OthersByThemselves w → ∃ R : Mat N n, R.IsHermitian ∧ tableOfRow E R = w
  | 0, w, _ => by
    refine ⟨w (fun i => i.elim0) (fun i => i.elim0) • 1,
      Matrix.isHermitian_one.smul (IsSelfAdjoint.all _), ?_⟩
    funext x a
    rw [tableOfRow_smul, tableOfRow, answerOfRow_zero, Subsingleton.elim x fun i => i.elim0,
      Subsingleton.elim a fun i => i.elim0]
    simp
  | n + 1, w, h => by
    classical
    rcases isEmpty_or_nonempty Q with hQ | hQ
    · exact ⟨0, Matrix.isHermitian_zero, funext fun x => hQ.elim (x 0)⟩
    choose R hR hRw using fun p : Q × Bool => exists_matrix hE
      (andTheOneAt (Fin.last n) w p.1 p.2) (others_andTheOneAt h _ _ _)
    let o : Q := Classical.arbitrary Q
    obtain ⟨S, hSo⟩ : ∃ S, S = R (o, true) + R (o, false) := ⟨_, rfl⟩
    have hS : S.IsHermitian := hSo ▸ (hR _).add (hR _)
    have hsum : ∀ q, R (q, true) + R (q, false) = S := by
      intro q
      refine table_tells hE ((hR _).add (hR _)) hS ?_
      funext x a
      rw [hSo, tableOfRow_add, tableOfRow_add, hRw, hRw, hRw, hRw]
      have h1 := h (Fin.last n) (Fin.insertNth (α := fun _ => Q) (Fin.last n) o x)
        (Fin.insertNth (α := fun _ => Bool) (Fin.last n) true a) q
      simp only [Fin.update_insertNth, Fintype.sum_bool] at h1
      exact h1
    obtain ⟨D, hD, d1, d2, d3, d4, d5⟩ := exists_reading hE
    obtain ⟨T, hTo⟩ : ∃ T, T = withOneMore S (D none) +
      ∑ q, withOneMore (R (q, true)) (D (some q)) := ⟨_, rfl⟩
    have hT : T.IsHermitian := by
      rw [hTo]
      refine (withOneMore_isHermitian hS (hD none)).add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun q _ => (withOneMore_isHermitian (hR _) (hD _)).eq
    have key : ∀ A, leftOnce (Fin.last n) T A =
        (D none * A).trace • S + ∑ q, (D (some q) * A).trace • R (q, true) := by
      intro A
      rw [hTo, leftOnce_add, leftOnce_sum, leftOnce_withOneMore]
      simp only [leftOnce_withOneMore]
    have h0 : leftOnce (Fin.last n) T 1 = S := by
      rw [key]
      simp only [Matrix.mul_one, d1, d3, zero_smul, Finset.sum_const_zero, add_zero, one_smul]
    have ht : ∀ q, leftOnce (Fin.last n) T (E q) = R (q, true) := by
      intro q
      rw [key, d2, zero_smul, zero_add, Finset.sum_eq_single q]
      · rw [d4, one_smul]
      · intro p _ hpq
        rw [d5 p q hpq, zero_smul]
      · simp
    have hb : ∀ q b, leftOnce (Fin.last n) T (answer E q b) = R (q, b) := by
      rintro q (_ | _)
      · simp only [answer]
        rw [leftOnce_sub_answer, h0, ht, ← hsum q, add_sub_cancel_left]
      · exact ht q
    refine ⟨T, hT, ?_⟩
    funext x a
    have h2 := congrFun (congrFun (andTheOneAt_table E (Fin.last n) T (x (Fin.last n))
      (a (Fin.last n))) fun j => x ((Fin.last n).succAbove j)) fun j => a ((Fin.last n).succAbove j)
    rw [hb, hRw] at h2
    simp only [andTheOneAt] at h2
    rwa [taken_back, taken_back] at h2

/-- For a full list with one question at least, each row of chances is the table of just one
Hermitian matrix. -/
theorem exists_one_matrix [Fintype Q] [Nonempty Q] (hE : FullList E) {w : Row Q n}
    (hw : ChancesOfRow w) : ∃! R : Mat N n, R.IsHermitian ∧ tableOfRow E R = w := by
  obtain ⟨R, hR, h⟩ := exists_matrix hE w hw.others_by_themselves
  exact ⟨R, ⟨hR, h⟩, fun S hS => table_tells hE hS.1 hR (hS.2.trans h.symm)⟩

/-! ## The sum over all rows of answers -/

/-- If each question to a row of things is answered in some way or other, the matrices of the
answers add up to one. -/
theorem sum_answerOfRow (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) :
    ∑ a, answerOfRow E x a = 1 := by
  ext k l
  rw [Matrix.sum_apply, ← product_one, product_apply]
  simp only [answerOfRow, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i b => answer E (x i) b (k i) (l i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, ← Matrix.add_apply, answer_sum]

/-- **The chances of all rows of answers add up to the trace** of the matrix. -/
theorem sum_tableOfRow (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (x : Fin n → Q) :
    ∑ a, tableOfRow E R x a = R.trace.re := by
  simp only [tableOfRow]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_answerOfRow, Matrix.mul_one]

/-- The answer of the one at `i` divided out: the others are then in the table of what is left for
them, divided by the same number. -/
theorem andTheOneAt_scaled (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (R : Mat N (n + 1))
    (q : Q) (b : Bool) (m : ℝ) : (fun x a => andTheOneAt i (tableOfRow E R) q b x a / m) =
      tableOfRow E (m⁻¹ • leftOnce i R (answer E q b)) := by
  funext x a
  rw [andTheOneAt_table, tableOfRow_smul, div_eq_inv_mul]

theorem sum_andTheOneAt (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (R : Mat N (n + 1))
    (q : Q) (b : Bool) (x : Fin n → Q) : ∑ a, andTheOneAt i (tableOfRow E R) q b x a =
      (leftOnce i R (answer E q b)).trace.re := by
  rw [andTheOneAt_table, sum_tableOfRow]

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
