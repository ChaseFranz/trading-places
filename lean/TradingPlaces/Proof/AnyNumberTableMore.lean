import TradingPlaces.Proof.AnyNumberTableFew

/-!
# Any number of things: reading the matrix off, and questions one could think of (part 4)

**What is proved here.** More than the claims need, for later use.

* `AnyNumber.exists_read_row`: a continuous linear way from rows of numbers to Hermitian matrices
  that gives each Hermitian matrix back from its table.
* `AnyNumber.thought E f`: the matrix of a question one could think of. Each Hermitian matrix is
  one (`exists_thought`); how likely its yes is (`thinkable_chances`); and what is left for the
  others when one of them is asked it (`andYesAt_table`).
* `AnyNumber.posSemidef_of_density`: a Hermitian matrix is not below nought if its trace with no
  density matrix is below nought.

**The way, in plain words.** From the Hermitian matrices to their tables there is a real linear map
that loses nothing, and with finitely many questions there are finitely many numbers only. So it
can be undone by a linear map, and this is continuous. The matrix one and the matrices of the
questions are a basis, and the coordinates of a Hermitian matrix in it are real numbers.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## Reading the matrix off -/

/-- **The matrix is read off from the chances,** and small changes of the chances make small
changes of the matrix. For a full list with one question at least there is a continuous linear way
to get from each row of numbers to a Hermitian matrix, and it gives each Hermitian matrix back from
its table. -/
theorem exists_read_row [Fintype Q] [Nonempty Q] (hE : FullList E) (n : ℕ) :
    ∃ G : Row Q n →ₗ[ℝ] Mat N n, Continuous G ∧ (∀ w, (G w).IsHermitian) ∧
      ∀ R : Mat N n, R.IsHermitian → G (tableOfRow E R) = R := by
  classical
  let T : selfAdjoint.submodule ℝ (Mat N n) →ₗ[ℝ] Row Q n :=
    { toFun := fun R => tableOfRow E R.1
      map_add' := fun R S => funext fun x => funext fun a => tableOfRow_add E R.1 S.1 x a
      map_smul' := fun c R => funext fun x => funext fun a => tableOfRow_smul E c R.1 x a }
  have hT : LinearMap.ker T = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun R S h => Subtype.ext (table_tells hE R.2 S.2 h)
  obtain ⟨G, hG⟩ := T.exists_leftInverse_of_injective hT
  refine ⟨(selfAdjoint.submodule ℝ (Mat N n)).subtype ∘ₗ G,
    LinearMap.continuous_of_finiteDimensional _, fun w => (G w).2, fun R hR => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hG ⟨R, hR⟩)

/-! ## Questions one could think of -/

section Thoughts

variable [Fintype Q]

/-- The matrix of a question one could think of. -/
noncomputable def thought (E : Q → Matrix (Fin N) (Fin N) ℂ) (f : Option Q → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  f none • 1 + ∑ q, f (some q) • E q

theorem thought_isHermitian (hE : FullList E) (f : Option Q → ℝ) : (thought E f).IsHermitian := by
  refine (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun q _ =>
    ((answer_isHermitian hE q true).smul (IsSelfAdjoint.all (f (some q)))).eq

/-- For a full list each Hermitian matrix is that of a question one could think of. -/
theorem exists_thought (hE : FullList E) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∃ f, thought E f = A := by
  classical
  obtain ⟨D, hD, d1, d2, d3, d4, d5⟩ := exists_reading hE
  have hsum := (Module.Basis.mk hE.apart hE.enough).sum_repr A
  obtain ⟨c, hc⟩ : ∃ c : Option Q → ℂ, c = (Module.Basis.mk hE.apart hE.enough).repr A := ⟨_, rfl⟩
  rw [← hc, Fintype.sum_option] at hsum
  simp only [Module.Basis.mk_apply] at hsum
  have hsum' : A = c none • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ q, c (some q) • E q := hsum.symm
  have h0 : (D none * A).trace = c none := by
    rw [hsum', Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one,
      d1, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, d2, mul_zero, Finset.sum_const_zero, add_zero,
      smul_eq_mul, mul_one]
  have h1 : ∀ q, (D (some q) * A).trace = c (some q) := by
    intro q
    rw [hsum', Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one,
      d3, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single q]
    · rw [Matrix.mul_smul, Matrix.trace_smul, d4, smul_zero, zero_add, smul_eq_mul, mul_one]
    · intro p _ hpq
      rw [Matrix.mul_smul, Matrix.trace_smul, d5 q p hpq.symm, smul_zero]
    · simp
  have hr : ∀ o, ((c o).re : ℂ) = c o := by
    rintro (_ | q)
    · rw [← h0, ofReal_trace_mul (hD none) hA]
    · rw [← h1, ofReal_trace_mul (hD (some q)) hA]
  refine ⟨fun o => (c o).re, ?_⟩
  rw [thought, hsum']
  simp only [← Complex.coe_smul, hr]

/-- How likely the yes to a question one could think of is, in the chances of a matrix with the
trace one. -/
theorem thinkable_chances (E : Q → Matrix (Fin N) (Fin N) ℂ) (f : Option Q → ℝ)
    {r : Matrix (Fin N) (Fin N) ℂ} (hr : r.trace = 1) :
    thinkable f (chances E r) = (r * thought E f).trace.re := by
  rw [thought, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_one, hr, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, thinkable]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    rfl

/-- **The one at `i` is asked whatever one could think of.** How likely its yes is, together with
the answers of the others, is told by what is left for the others in the matrix. This holds for any
matrix. -/
theorem andYesAt_table (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (R : Mat N (n + 1))
    (f : Option Q → ℝ) (q : Q) :
    andYesAt i (tableOfRow E R) f q = tableOfRow E (leftOnce i R (thought E f)) := by
  funext x a
  have h : leftOnce i R (thought E f) = f none • (leftOnce i R (answer E q true) +
      leftOnce i R (answer E q false)) + ∑ q, f (some q) • leftOnce i R (answer E q true) := by
    rw [← leftOnce_add_answer, answer_sum, thought, leftOnce_add_answer, ← leftOnceMap_apply,
      ← leftOnceMap_apply, map_sum]
    simp only [← Complex.coe_smul, map_smul]
    rfl
  have hs : ∀ (s : Finset Q) (S : Q → Mat N n), tableOfRow E (∑ q ∈ s, S q) x a =
      ∑ q ∈ s, tableOfRow E (S q) x a := by
    intro s S
    simp only [tableOfRow, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [h, tableOfRow_add, tableOfRow_smul, tableOfRow_add, hs, andYesAt]
  simp only [andTheOneAt_table, tableOfRow_smul]

theorem andYesAt_scaled (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (R : Mat N (n + 1))
    (f : Option Q → ℝ) (q : Q) (m : ℝ) :
    (fun x a => andYesAt i (tableOfRow E R) f q x a / m) =
      tableOfRow E (m⁻¹ • leftOnce i R (thought E f)) := by
  funext x a
  rw [andYesAt_table, tableOfRow_smul, div_eq_inv_mul]

theorem sum_andYesAt (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Fin (n + 1)) (R : Mat N (n + 1))
    (f : Option Q → ℝ) (q : Q) (x : Fin n → Q) : ∑ a, andYesAt i (tableOfRow E R) f q x a =
      (leftOnce i R (thought E f)).trace.re := by
  rw [andYesAt_table, sum_tableOfRow]

end Thoughts

/-- A Hermitian matrix is not below nought if its trace with no density matrix is below nought. -/
theorem posSemidef_of_density {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (h : ∀ r : Matrix m m ℂ, Density r → 0 ≤ (r * A).trace.re) :
    A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro v
  have hP := Matrix.posSemidef_vecMulVec_self_star v
  obtain ⟨P, hPv⟩ : ∃ P, P = vecMulVec v (star v) := ⟨_, rfl⟩
  rw [← hPv] at hP
  have key : 0 ≤ (P * A).trace.re := by
    by_cases h0 : P.trace.re = 0
    · have h1 : P.trace = 0 :=
        Complex.ext h0 (Complex.nonneg_iff.mp hP.trace_nonneg).2.symm
      rw [hP.trace_eq_zero_iff.mp h1, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    · have h1 := h _ (density_scaled hP h0)
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h1
      have h2 := (Complex.nonneg_iff.mp hP.trace_nonneg).1
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr (lt_of_le_of_ne h2 (Ne.symm h0)))).mp h1
  have h3 := Complex.zero_le_real.mpr key
  rwa [ofReal_trace_mul hP.isHermitian hA, Matrix.trace_mul_comm, hPv, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm] at h3

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
