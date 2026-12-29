import TradingPlaces.Proof.AnyNumberTableReading

/-!
# Any number of things: two among many, and their step (part 4)

**What is proved here.** Common ground for the parts of the proof, file 3 of 4.

* `AnyNumber.pairOnce E R i j x a`: the matrix of the two at `i` and `j` once the others have
  answered, with its size. It is Hermitian if `R` is, and not below nought if `R` is not
  (`pairOnce_isHermitian`, `pairOnce_posSemidef`). Its table is what the two do (`theTwoAt_table`),
  its trace is how likely the answers of the others are (`othersAnswer_table`).
* `AnyNumber.pairOnce_halfAt`: half the trade of two among many is half the trade of this pair.
* `AnyNumber.step_of_row`, `AnyNumber.step_of_row_trace`: if a step does half the trade to each of
  these pairs, a step of the two among many is half the trade of the two.
* `AnyNumber.quantum_step_of_row`: so it is for the step of the quantum world.

**The way, in plain words.** All is told by traces: the trace of the pair with a matrix `M` is the
trace of the whole with `M` at the two places and the answers at the others (`trace_pairOnce_mul`).
The trade of two places changes nothing at the others, so it can be moved from the whole to `M`.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- The matrices of two things with `N` levels each, as pairs. -/
abbrev PairMat (N : ℕ) := Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ

/-! ## Two places and the others -/

theorem prod_apart {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℂ) :
    ∏ m, f m = f i * f j * ∏ m : {m : Fin n // m ≠ i ∧ m ≠ j}, f m := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
  congr 2
  refine Finset.prod_subtype _ (fun m => ?_) f
  simp [and_comm]

/-- `M` for the two at `i` and `j`, and the matrices `B m` for the others. -/
def withTheTwo (i j : Fin n) (M : PairMat N) (B : Fin n → Matrix (Fin N) (Fin N) ℂ) : Mat N n :=
  (M ⊗ₖ product fun m : {m : Fin n // m ≠ i ∧ m ≠ j} => B m).submatrix
    (fun k => ((k i, k j), fun m => k m)) (fun k => ((k i, k j), fun m => k m))

theorem withTheTwo_apply (i j : Fin n) (M : PairMat N) (B : Fin n → Matrix (Fin N) (Fin N) ℂ)
    (k l : Fin n → Fin N) : withTheTwo i j M B k l = M (k i, k j) (l i, l j) *
      ∏ m : {m : Fin n // m ≠ i ∧ m ≠ j}, B m (k m) (l m) := rfl

theorem withTheTwo_add (i j : Fin n) (M M' : PairMat N) (B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    withTheTwo i j (M + M') B = withTheTwo i j M B + withTheTwo i j M' B := by
  ext k l
  simp only [withTheTwo_apply, Matrix.add_apply, add_mul]

theorem withTheTwo_smul (i j : Fin n) (c : ℂ) (M : PairMat N)
    (B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    withTheTwo i j (c • M) B = c • withTheTwo i j M B := by
  ext k l
  simp only [withTheTwo_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem withTheTwo_posSemidef (i j : Fin n) {M : PairMat N}
    {B : Fin n → Matrix (Fin N) (Fin N) ℂ} (hM : M.PosSemidef) (hB : ∀ m, (B m).PosSemidef) :
    (withTheTwo i j M B).PosSemidef :=
  (hM.kronecker (product_posSemidef fun m : {m : Fin n // m ≠ i ∧ m ≠ j} => hB m)).submatrix _

theorem withTheTwo_conj (i j : Fin n) (M : PairMat N) {B : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ m, (B m).IsHermitian) : (withTheTwo i j M B)ᴴ = withTheTwo i j Mᴴ B := by
  have h : (product fun m : {m : Fin n // m ≠ i ∧ m ≠ j} => B m)ᴴ =
      product fun m : {m : Fin n // m ≠ i ∧ m ≠ j} => B m :=
    (product_isHermitian fun m : {m : Fin n // m ≠ i ∧ m ≠ j} => hB m).eq
  rw [withTheTwo, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, h, withTheTwo]

/-- A product with `A` at `i` and `C` at `j`. -/
theorem product_two {i j : Fin n} (hij : i ≠ j) (B : Fin n → Matrix (Fin N) (Fin N) ℂ)
    (A C : Matrix (Fin N) (Fin N) ℂ) :
    product (Function.update (Function.update B i A) j C) = withTheTwo i j (A ⊗ₖ C) B := by
  ext k l
  rw [product_apply, prod_apart hij, withTheTwo_apply, Matrix.kroneckerMap_apply]
  rw [Function.update_self, Function.update_of_ne hij, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Function.update_of_ne m.2.2, Function.update_of_ne m.2.1]

/-! ## The trade at two places -/

theorem swapAt_mul (i j : Fin n) (Z : Mat N n) (k l : Fin n → Fin N) :
    ((swapAt i j : Mat N n) * Z) k l = Z (fun m => k (Equiv.swap i j m)) l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun m => k (Equiv.swap i j m)]
  · simp [swapAt]
  · intro t _ ht
    have h : ¬k = fun m => t (Equiv.swap i j m) := by
      rintro rfl
      exact ht (by simp)
    simp [swapAt, h]
  · simp

theorem mul_swapAt (i j : Fin n) (Z : Mat N n) (k l : Fin n → Fin N) :
    (Z * (swapAt i j : Mat N n)) k l = Z k (fun m => l (Equiv.swap i j m)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun m => l (Equiv.swap i j m)]
  · simp [swapAt]
  · intro t _ ht
    simp [swapAt, ht]
  · simp

theorem swapAt_conj (i j : Fin n) : (swapAt i j : Mat N n)ᴴ = swapAt i j := by
  ext k l
  have h : (l = fun m => k (Equiv.swap i j m)) ↔ (k = fun m => l (Equiv.swap i j m)) := by
    constructor <;> (rintro rfl; simp)
  simp only [Matrix.conjTranspose_apply, swapAt, Matrix.of_apply, h, apply_ite star, star_one,
    star_zero]

theorem swapAt_mul_swapAt (i j : Fin n) : (swapAt i j * swapAt i j : Mat N n) = 1 := by
  ext k l
  rw [swapAt_mul, Matrix.one_apply]
  have h : ((fun m => k (Equiv.swap i j m)) = fun m => l (Equiv.swap i j m)) ↔ k = l := by
    constructor
    · intro h
      funext m
      simpa using congrFun h (Equiv.swap i j m)
    · rintro rfl
      rfl
  simp only [swapAt, Matrix.of_apply, h]

theorem swapAt_withTheTwo (i j : Fin n) (M : PairMat N) (B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    swapAt i j * withTheTwo i j M B = withTheTwo i j (swap (Fin N) * M) B := by
  ext k l
  rw [swapAt_mul, withTheTwo_apply, withTheTwo_apply, Levels.swap_mul]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.submatrix_apply,
    Prod.swap_prod_mk, id_eq]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Equiv.swap_apply_of_ne_of_ne m.2.1 m.2.2]

theorem withTheTwo_swapAt (i j : Fin n) (M : PairMat N) (B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    withTheTwo i j M B * swapAt i j = withTheTwo i j (M * swap (Fin N)) B := by
  ext k l
  rw [mul_swapAt, withTheTwo_apply, withTheTwo_apply, Levels.mul_swap]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.submatrix_apply,
    Prod.swap_prod_mk, id_eq]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Equiv.swap_apply_of_ne_of_ne m.2.1 m.2.2]

theorem halfAt_conj (i j : Fin n) : (halfAt i j : Mat N n)ᴴ =
    ((1 - Complex.I) / 2) • (1 : Mat N n) + ((1 + Complex.I) / 2) • swapAt i j := by
  simp [halfAt, swapAt_conj, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, sub_eq_add_neg]

/-- Half the trade can be undone. -/
theorem halfAt_unitary (i j : Fin n) : (halfAt i j * (halfAt i j)ᴴ : Mat N n) = 1 := by
  rw [halfAt_conj, halfAt]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, swapAt_mul_swapAt, smul_add, smul_smul]
  have e1 : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 / 2 := quarter_four
  have e2 : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = Complex.I / 2 := quarter_one
  have e3 : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -(Complex.I / 2) := quarter_two
  have e4 : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) = 1 / 2 := quarter_three
  rw [e1, e2, e3, e4]
  module

theorem halfAt_unitary' (i j : Fin n) : ((halfAt i j)ᴴ * halfAt i j : Mat N n) = 1 :=
  mul_eq_one_comm.mp (halfAt_unitary i j)

theorem halfAt_withTheTwo (i j : Fin n) (M : PairMat N) (B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    withTheTwo i j M B * halfAt i j = withTheTwo i j (M * halfSwap (Fin N)) B := by
  rw [halfAt, halfSwap, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, withTheTwo_swapAt, Matrix.mul_one, Matrix.mul_one,
    withTheTwo_add, withTheTwo_smul, withTheTwo_smul]

theorem halfAt_conj_withTheTwo (i j : Fin n) (M : PairMat N)
    (B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    (halfAt i j)ᴴ * withTheTwo i j M B = withTheTwo i j ((halfSwap (Fin N))ᴴ * M) B := by
  rw [halfAt_conj, halfSwap_conj, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, swapAt_withTheTwo, Matrix.one_mul, Matrix.one_mul,
    withTheTwo_add, withTheTwo_smul, withTheTwo_smul]

/-! ## The two at `i` and `j` once the others have answered -/

/-- **The two at `i` and `j` once the others have answered.** The matrix of pairs that is left for
the two at `i` and `j` when the others, asked as in `x`, answer as in `a`, with its size: its trace
is the chance of these answers. (What `x` and `a` say at `i` and `j` does not matter.) -/
def pairOnce (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i j : Fin n) (x : Fin n → Q)
    (a : Fin n → Bool) : PairMat N :=
  Matrix.of fun p r =>
    (R * withTheTwo i j (Matrix.single r p 1) fun m => answer E (x m) (a m)).trace

/-- The trace of the pair with a matrix `M` is that of the whole with `M` at `i` and `j` and the
answers at the other places. -/
theorem trace_pairOnce_mul (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) (M : PairMat N) : (pairOnce E R i j x a * M).trace =
      (R * withTheTwo i j M fun m => answer E (x m) (a m)).trace := by
  let f : PairMat N →ₗ[ℂ] ℂ :=
    { toFun := fun M => (R * withTheTwo i j M fun m => answer E (x m) (a m)).trace
      map_add' := fun M M' => by rw [withTheTwo_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M => by
        rw [withTheTwo_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  change _ = f M
  have h1 : f M = ∑ r, ∑ p, M r p * f (Matrix.single r p 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
    have e : Matrix.single r p (M r p) = M r p • Matrix.single r p (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_eq_mul]
  rw [h1, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Two matrices whose traces with every matrix agree are the same. -/
theorem eq_of_trace_mul {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ}
    (h : ∀ M : Matrix m m ℂ, (A * M).trace = (B * M).trace) : A = B := by
  ext i j
  have h1 := h (Matrix.single j i 1)
  rw [Matrix.trace_mul_single, Matrix.trace_mul_single] at h1
  simpa using h1

theorem pairOnce_conj (hE : FullList E) (R : Mat N n) (i j : Fin n) (x : Fin n → Q)
    (a : Fin n → Bool) : (pairOnce E R i j x a)ᴴ = pairOnce E Rᴴ i j x a := by
  ext p r
  simp only [pairOnce, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    withTheTwo_conj i j _ fun m => answer_isHermitian hE (x m) (a m), Matrix.conjTranspose_single,
    star_one, Matrix.trace_mul_comm]

/-- The matrix of the pair is Hermitian if that of the whole is. -/
theorem pairOnce_isHermitian (hE : FullList E) {R : Mat N n} (hR : R.IsHermitian) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) : (pairOnce E R i j x a).IsHermitian := by
  rw [Matrix.IsHermitian, pairOnce_conj hE, hR.eq]

/-- The matrix of the pair is not below nought if that of the whole is not. -/
theorem pairOnce_posSemidef (hE : FullList E) {R : Mat N n} (hR : R.PosSemidef) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) : (pairOnce E R i j x a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro v
  have h := trace_mul_nonneg hR (withTheTwo_posSemidef i j
    (Matrix.posSemidef_vecMulVec_self_star v) fun m => hE.not_below (x m) (a m))
  rwa [← trace_pairOnce_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h

/-- The trace of the pair is a real number, if the matrix of the whole is Hermitian. -/
theorem trace_pairOnce_ofReal (hE : FullList E) {R : Mat N n} (hR : R.IsHermitian) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) :
    ((pairOnce E R i j x a).trace.re : ℂ) = (pairOnce E R i j x a).trace := by
  have h := ofReal_trace_mul (pairOnce_isHermitian hE hR i j x a) Matrix.isHermitian_one
  rwa [Matrix.mul_one] at h

theorem answerOfRow_two (E : Q → Matrix (Fin N) (Fin N) ℂ) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Q) (a : Fin n → Bool) (p : Q) (b : Bool) (q : Q) (d : Bool) :
    answerOfRow E (Function.update (Function.update x i p) j q)
      (Function.update (Function.update a i b) j d) =
        withTheTwo i j (answer E p b ⊗ₖ answer E q d) fun m => answer E (x m) (a m) := by
  rw [← product_two hij, answerOfRow_eq]
  refine congrArg product (funext fun m => ?_)
  by_cases hj : m = j
  · subst hj
    simp only [Function.update_self]
  · by_cases hi : m = i
    · subst hi
      simp only [Function.update_of_ne hj, Function.update_self]
    · simp only [Function.update_of_ne hj, Function.update_of_ne hi]

/-- **What the two do.** The two at `i` and `j`, `i` not `j`, have the table of the matrix
`pairOnce`. This holds for any matrix `R`. -/
theorem theTwoAt_table (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Q) (a : Fin n → Bool) :
    theTwoAt (tableOfRow E R) i j x a = table E (pairOnce E R i j x a) := by
  funext p b q d
  simp only [theTwoAt, tableOfRow, table]
  rw [answerOfRow_two E hij, trace_pairOnce_mul]

/-- The four chances for two questions add up to the trace. -/
theorem sum_table (E : Q → Matrix (Fin N) (Fin N) ℂ) (T : PairMat N) (p q : Q) :
    ∑ b, ∑ d, table E T p b q d = T.trace.re := by
  simp only [Fintype.sum_bool]
  rw [table_one, table_one, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add,
    ← Matrix.add_kronecker, answer_sum, Matrix.one_kronecker_one, Matrix.mul_one]

/-- **What the others say.** How likely it is that the others, asked as in `x`, answer as in `a`,
is the trace of `pairOnce`, for `i` not `j` and any matrix `R`. -/
theorem othersAnswer_table (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) {i j : Fin n}
    (hij : i ≠ j) (x : Fin n → Q) (a : Fin n → Bool) :
    othersAnswer (tableOfRow E R) i j x a = (pairOnce E R i j x a).trace.re := by
  rw [othersAnswer, theTwoAt_table E R hij, sum_table]

theorem updated_back {α : Type*} (y : Fin n → α) (i j : Fin n) :
    Function.update (Function.update y i (y i)) j (y j) = y := by
  rw [Function.update_eq_self, Function.update_eq_self]

/-- The table of a row is read off from the two at `i` and `j`. -/
theorem table_of_the_two (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) {i j : Fin n}
    (hij : i ≠ j) (x : Fin n → Q) (a : Fin n → Bool) :
    tableOfRow E R x a = table E (pairOnce E R i j x a) (x i) (a i) (x j) (a j) := by
  rw [← theTwoAt_table E R hij, theTwoAt, updated_back, updated_back]

/-! ## The step -/

/-- **Half the trade of the two at `i` and `j` is half the trade of the pair**, whatever the others
have answered. This holds for any matrix `R`. -/
theorem pairOnce_halfAt (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) :
    pairOnce E (halfAt i j * R * (halfAt i j)ᴴ) i j x a =
      halfSwap (Fin N) * pairOnce E R i j x a * (halfSwap (Fin N))ᴴ := by
  refine eq_of_trace_mul fun M => ?_
  rw [trace_pairOnce_mul, Matrix.mul_assoc, halfAt_conj_withTheTwo, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, halfAt_withTheTwo, ← trace_pairOnce_mul,
    ← Matrix.mul_assoc, ← Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem table_smul (E : Q → Matrix (Fin N) (Fin N) ℂ) (c : ℝ) (T : PairMat N) (p : Q) (b : Bool)
    (q : Q) (d : Bool) : table E (c • T) p b q d = c * table E T p b q d := by
  simp only [table, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

/-- For a full list with one question at least, two Hermitian matrices of pairs that have the same
table are the same. -/
theorem pair_table_tells [Nonempty Q] (hE : FullList E) {T T' : PairMat N} (hT : T.IsHermitian)
    (hT' : T'.IsHermitian) (h : table E T = table E T') : T = T' := by
  have key : ∀ p b q d, ((T - T') * (answer E p b ⊗ₖ answer E q d)).trace = 0 := by
    intro p b q d
    have hK : (answer E p b ⊗ₖ answer E q d).IsHermitian :=
      ((hE.not_below p b).kronecker (hE.not_below q d)).isHermitian
    have h1 : (T * (answer E p b ⊗ₖ answer E q d)).trace.re =
        (T' * (answer E p b ⊗ₖ answer E q d)).trace.re :=
      congrFun (congrFun (congrFun (congrFun h p) b) q) d
    rw [Matrix.sub_mul, Matrix.trace_sub, ← ofReal_trace_mul hT hK, ← ofReal_trace_mul hT' hK, h1,
      sub_self]
  have left : ∀ b q, ((T - T') * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ answer E q b)).trace = 0 := by
    intro b q
    rw [← answer_sum E q, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add, key, key,
      add_zero]
  refine sub_eq_zero.mp (eq_zero_of_products hE ?_)
  rintro (_ | p) (_ | q)
  · obtain ⟨q⟩ := ‹Nonempty Q›
    have e : withOne E none ⊗ₖ withOne E none =
        (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ answer E q true + 1 ⊗ₖ answer E q false := by
      rw [← Matrix.kronecker_add, answer_sum]
      rfl
    rw [e, Matrix.mul_add, Matrix.trace_add, left, left, add_zero]
  · exact left true q
  · have e : withOne E (some p) ⊗ₖ withOne E none =
        answer E p true ⊗ₖ answer E p true + answer E p true ⊗ₖ answer E p false := by
      rw [← Matrix.kronecker_add, answer_sum]
      rfl
    rw [e, Matrix.mul_add, Matrix.trace_add, key, key, add_zero]
  · exact key p true q true

/-- If all chances of the row are not below nought, and the others cannot answer as in `a`, then
nothing is left for the two. This is for a full list and a Hermitian matrix. -/
theorem pairOnce_eq_zero_of_chances (hE : FullList E) {R : Mat N n} (hR : R.IsHermitian)
    (hw : ∀ x a, 0 ≤ tableOfRow E R x a) {i j : Fin n} (hij : i ≠ j) (x : Fin n → Q)
    (a : Fin n → Bool) (h : (pairOnce E R i j x a).trace.re = 0) : pairOnce E R i j x a = 0 := by
  have : Nonempty Q := ⟨x i⟩
  refine pair_table_tells hE (pairOnce_isHermitian hE hR i j x a) Matrix.isHermitian_zero ?_
  have h1 : ∀ p b q d, 0 ≤ table E (pairOnce E R i j x a) p b q d := by
    intro p b q d
    rw [← theTwoAt_table E R hij]
    exact hw _ _
  funext p b q d
  have h2 := sum_table E (pairOnce E R i j x a) p q
  rw [h] at h2
  have h3 : ∀ b, ∑ d, table E (pairOnce E R i j x a) p b q d = 0 := fun b =>
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Finset.sum_nonneg fun d _ => h1 p b q d).mp h2 b
      (Finset.mem_univ b)
  rw [(Finset.sum_eq_zero_iff_of_nonneg fun d _ => h1 p b q d).mp (h3 b) d (Finset.mem_univ d)]
  simp [table]

/-- If the matrix of the whole is not below nought and the pair has the trace nought, nothing is
left for the two. -/
theorem pairOnce_eq_zero (hE : FullList E) {R : Mat N n} (hR : R.PosSemidef) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) (h : (pairOnce E R i j x a).trace.re = 0) :
    pairOnce E R i j x a = 0 := by
  have h1 := trace_pairOnce_ofReal hE hR.isHermitian i j x a
  rw [h, Complex.ofReal_zero] at h1
  exact (pairOnce_posSemidef hE hR i j x a).trace_eq_zero_iff.mp h1.symm

/-- If the matrix of the whole is not below nought and the trace of the pair is not nought, the
pair, scaled to the trace one, is a density matrix. -/
theorem density_pairOnce (hE : FullList E) {R : Mat N n} (hR : R.PosSemidef) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) (h : (pairOnce E R i j x a).trace.re ≠ 0) :
    Density ((pairOnce E R i j x a).trace.re⁻¹ • pairOnce E R i j x a) :=
  density_scaled (pairOnce_posSemidef hE hR i j x a) h

/-- What the two at `i` and `j` do, once the others have answered, scaled by the chance of these
answers, is the table of the matrix of the pair, scaled to the trace one. -/
theorem theTwoAt_scaled (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Q) (a : Fin n → Bool) :
    (fun p b q d => theTwoAt (tableOfRow E R) i j x a p b q d /
      othersAnswer (tableOfRow E R) i j x a) =
        table E ((pairOnce E R i j x a).trace.re⁻¹ • pairOnce E R i j x a) := by
  funext p b q d
  rw [theTwoAt_table E R hij, othersAnswer_table E R hij, table_smul, div_eq_inv_mul]

/-- **The step of two among many.** Let `i` not be `j`. Take any matrix `R`, and any step. For all
`x` and `a` let the step make of the table of the pair, scaled to the trace one, the table of half
the trade of this pair, if the trace of the pair is not nought; and if it is nought, let nothing be
left for the two. Then the step of the two at `i` and `j`, whatever else there is, is half the
trade of the two in `R`. -/
theorem step_of_row (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) {i j : Fin n} (hij : i ≠ j)
    (step : Both Q → Both Q)
    (h : ∀ x a, (pairOnce E R i j x a).trace.re ≠ 0 →
      step (table E ((pairOnce E R i j x a).trace.re⁻¹ • pairOnce E R i j x a)) =
        table E (halfSwap (Fin N) * ((pairOnce E R i j x a).trace.re⁻¹ • pairOnce E R i j x a) *
          (halfSwap (Fin N))ᴴ))
    (h0 : ∀ x a, (pairOnce E R i j x a).trace.re = 0 → pairOnce E R i j x a = 0) :
    stepOfTwo step i j (tableOfRow E R) = tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) := by
  funext x a
  rw [stepOfTwo, theTwoAt_scaled E R hij, othersAnswer_table E R hij, table_of_the_two E _ hij,
    pairOnce_halfAt]
  by_cases ht : (pairOnce E R i j x a).trace.re = 0
  · rw [ht, h0 x a ht, zero_mul, Matrix.mul_zero, Matrix.zero_mul]
    simp [table]
  · rw [h x a ht, Matrix.mul_smul, Matrix.smul_mul, table_smul, ← mul_assoc, mul_inv_cancel₀ ht,
      one_mul]

/-- The same for a Hermitian matrix `R`, with the trace itself in the place of its real part. -/
theorem step_of_row_trace (hE : FullList E) {R : Mat N n} (hR : R.IsHermitian) {i j : Fin n}
    (hij : i ≠ j) (step : Both Q → Both Q)
    (h : ∀ x a, (pairOnce E R i j x a).trace ≠ 0 →
      step (table E ((pairOnce E R i j x a).trace⁻¹ • pairOnce E R i j x a)) =
        table E (halfSwap (Fin N) * ((pairOnce E R i j x a).trace⁻¹ • pairOnce E R i j x a) *
          (halfSwap (Fin N))ᴴ))
    (h0 : ∀ x a, (pairOnce E R i j x a).trace = 0 → pairOnce E R i j x a = 0) :
    stepOfTwo step i j (tableOfRow E R) = tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) := by
  refine step_of_row E R hij step (fun x a ht => ?_) fun x a ht => h0 x a ?_
  · have e : (pairOnce E R i j x a).trace.re⁻¹ • pairOnce E R i j x a =
        (pairOnce E R i j x a).trace⁻¹ • pairOnce E R i j x a := by
      rw [← Complex.coe_smul, Complex.ofReal_inv, trace_pairOnce_ofReal hE hR]
    rw [e]
    refine h x a fun h1 => ht ?_
    rw [h1, Complex.zero_re]
  · rw [← trace_pairOnce_ofReal hE hR, ht, Complex.ofReal_zero]

/-- **The step of the quantum world, among many.** For a full list, a matrix `R` that is not below
nought and `i` not `j`, the step of the quantum world, done to the two at `i` and `j`, is half the
trade of the two in `R`. -/
theorem quantum_step_of_row (hE : FullList E) {R : Mat N n} (hR : R.PosSemidef) {i j : Fin n}
    (hij : i ≠ j) : stepOfTwo (quantum E).step i j (tableOfRow E R) =
      tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) :=
  step_of_row E R hij _ (fun x a ht => step_table hE (density_pairOnce hE hR i j x a ht))
    fun x a ht => pairOnce_eq_zero hE hR i j x a ht

/-! ## Half the trade of two places keeps what is not below nought, and the trace -/

theorem halfAt_turn_posSemidef (i j : Fin n) {R : Mat N n} (hR : R.PosSemidef) :
    (halfAt i j * R * (halfAt i j)ᴴ).PosSemidef := hR.mul_mul_conjTranspose_same _

theorem halfAt_turn_isHermitian (i j : Fin n) {R : Mat N n} (hR : R.IsHermitian) :
    (halfAt i j * R * (halfAt i j)ᴴ).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ hR

theorem trace_halfAt_turn (i j : Fin n) (R : Mat N n) :
    (halfAt i j * R * (halfAt i j)ᴴ).trace = R.trace := by
  rw [Matrix.trace_mul_cycle, halfAt_unitary', Matrix.one_mul]

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
