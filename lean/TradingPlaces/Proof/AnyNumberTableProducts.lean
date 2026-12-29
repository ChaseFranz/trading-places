import TradingPlaces.Proof.AnyNumberJoint

/-!
# Any number of things: products of matrices, and one more thing at any place (part 4)

**What is proved here.** Common ground for the parts of the proof, file 1 of 4.

* `AnyNumber.product`: matrices side by side, with their product, trace and star; they are not
  below nought if none of them is (`product_posSemidef`).
* `AnyNumber.putAt i A M`: `A` for the thing at `i` and `M` for the others. `withOneMore` is the
  case where the new thing comes last (`withOneMore_eq`).
* `AnyNumber.trace_leftOnce_mul`: what `leftOnce` leaves for the others, told by traces of the
  whole.
* `leftOnce` and `withOneMore` lead from Hermitian matrices to Hermitian ones, and from matrices
  that are not below nought to such matrices (`leftOnce_posSemidef`, `withOneMore_posSemidef`), and
  their traces.
* `AnyNumber.eq_of_leftOnce`: a matrix is told by what is left for the others, for all answers of
  one.

**The way, in plain words.** A row of `n + 1` entries falls into the entry at `i` and the row of
the others. Read in this way, a matrix for `n + 1` things is a matrix for a pair, the one at `i`
and all the others. So what is known of two holds, and `leftOnce` is a partial trace.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

/-! ## Matrices side by side -/

section Products

variable {ι m : Type*} [Fintype ι]

/-- The matrices `A i` side by side, one for each place. -/
def product (A : ι → Matrix m m ℂ) : Matrix (ι → m) (ι → m) ℂ :=
  Matrix.of fun k l => ∏ i, A i (k i) (l i)

theorem product_apply (A : ι → Matrix m m ℂ) (k l : ι → m) :
    product A k l = ∏ i, A i (k i) (l i) := rfl

theorem product_one [DecidableEq m] :
    product (fun _ : ι => (1 : Matrix m m ℂ)) = 1 := by
  classical
  ext k l
  rw [product_apply]
  simp only [Matrix.one_apply, funext_iff]
  rw [Fintype.prod_ite_zero]
  simp

theorem product_mul [DecidableEq ι] [Fintype m] (A B : ι → Matrix m m ℂ) :
    product A * product B = product fun i => A i * B i := by
  ext k l
  rw [Matrix.mul_apply, product_apply]
  simp only [product_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm

theorem product_conj (A : ι → Matrix m m ℂ) : (product A)ᴴ = product fun i => (A i)ᴴ := by
  ext k l
  rw [Matrix.conjTranspose_apply, product_apply, product_apply, star_prod]
  rfl

theorem trace_product [DecidableEq ι] [Fintype m] (A : ι → Matrix m m ℂ) :
    (product A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, product_apply]
  rw [Fintype.prod_sum]

/-- Side by side, matrices that are not below nought give a matrix that is not below nought. -/
theorem product_posSemidef [Finite m] {A : ι → Matrix m m ℂ}
    (h : ∀ i, (A i).PosSemidef) : (product A).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  have h1 : ∀ i, ∃ B : Matrix m m ℂ, A i = Bᴴ * B := by
    intro i
    open scoped MatrixOrder in
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
    exact ⟨C, hC⟩
  choose B hB using h1
  have h2 : product A = (product B)ᴴ * product B := by
    rw [product_conj, product_mul]
    exact congrArg product (funext hB)
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem product_isHermitian {A : ι → Matrix m m ℂ} (h : ∀ i, (A i).IsHermitian) :
    (product A).IsHermitian := by
  rw [Matrix.IsHermitian, product_conj]
  exact congrArg product (funext fun i => (h i).eq)

end Products

/-- A matrix that is not below nought and has a trace other than nought, scaled by the real number
that its trace is, is a density matrix. -/
theorem density_scaled {m : Type*} [Fintype m] {X : Matrix m m ℂ} (hX : X.PosSemidef)
    (h : X.trace.re ≠ 0) : Density (X.trace.re⁻¹ • X) := by
  have h3 := Complex.nonneg_iff.mp hX.trace_nonneg
  have h2 : X.trace = (X.trace.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact h3.2.symm)
  refine ⟨hX.smul (inv_nonneg.mpr h3.1), ?_⟩
  rw [Matrix.trace_smul, h2, Complex.ofReal_re, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h)]

/-- The trace of a Hermitian matrix is a real number. -/
theorem trace_ofReal {m : Type*} [Fintype m] {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    (X.trace.re : ℂ) = X.trace := by
  classical
  have h := ofReal_trace_mul hX Matrix.isHermitian_one
  rwa [Matrix.mul_one] at h

/-! ## One more thing, at any place -/

section Places

variable {N n : ℕ}

/-- The rows for `n + 1` things fall into the row of the one at `i` and those of the others. -/
def apart (i : Fin (n + 1)) : (Fin (n + 1) → Fin N) ≃ Fin N × (Fin n → Fin N) :=
  (Fin.insertNthEquiv (fun _ => Fin N) i).symm

theorem apart_apply (i : Fin (n + 1)) (k : Fin (n + 1) → Fin N) :
    apart i k = (k i, fun j => k (i.succAbove j)) := rfl

theorem apart_symm_apply (i : Fin (n + 1)) (a : Fin N) (k : Fin n → Fin N) :
    (apart i).symm (a, k) = Fin.insertNth (α := fun _ => Fin N) i a k := rfl

/-- `A` for the thing at `i`, and `M` for the others. -/
def putAt (i : Fin (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) (M : Mat N n) : Mat N (n + 1) :=
  (A ⊗ₖ M).submatrix (apart i) (apart i)

theorem putAt_apply (i : Fin (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) (M : Mat N n)
    (k l : Fin (n + 1) → Fin N) :
    putAt i A M k l = A (k i) (l i) * M (fun j => k (i.succAbove j)) (fun j => l (i.succAbove j)) :=
  rfl

theorem withOneMore_eq (R : Mat N n) (r : Matrix (Fin N) (Fin N) ℂ) :
    withOneMore R r = putAt (Fin.last n) r R := by
  ext k l
  rw [putAt_apply]
  simp only [withOneMore, Matrix.of_apply, Fin.succAbove_last]
  exact mul_comm _ _

theorem putAt_mul (i : Fin (n + 1)) (A B : Matrix (Fin N) (Fin N) ℂ) (M M' : Mat N n) :
    putAt i A M * putAt i B M' = putAt i (A * B) (M * M') := by
  rw [putAt, putAt, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, putAt]

theorem trace_submatrix_equiv {a b : Type*} [Fintype a] [Fintype b] (e : a ≃ b) (M : Matrix b b ℂ) :
    (M.submatrix e e).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  exact e.sum_comp fun i => M.diag i

theorem trace_putAt (i : Fin (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) (M : Mat N n) :
    (putAt i A M).trace = A.trace * M.trace := by
  rw [putAt, trace_submatrix_equiv, Matrix.trace_kronecker]

theorem putAt_one (i : Fin (n + 1)) :
    putAt i (1 : Matrix (Fin N) (Fin N) ℂ) (1 : Mat N n) = 1 := by
  rw [putAt, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem putAt_conj (i : Fin (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) (M : Mat N n) :
    (putAt i A M)ᴴ = putAt i Aᴴ Mᴴ := by
  rw [putAt, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, putAt]

theorem putAt_posSemidef (i : Fin (n + 1)) {A : Matrix (Fin N) (Fin N) ℂ} {M : Mat N n}
    (hA : A.PosSemidef) (hM : M.PosSemidef) : (putAt i A M).PosSemidef :=
  (hA.kronecker hM).submatrix _

theorem putAt_isHermitian (i : Fin (n + 1)) {A : Matrix (Fin N) (Fin N) ℂ} {M : Mat N n}
    (hA : A.IsHermitian) (hM : M.IsHermitian) : (putAt i A M).IsHermitian := by
  rw [Matrix.IsHermitian, putAt_conj, hA.eq, hM.eq]

theorem putAt_product (i : Fin (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Fin n → Matrix (Fin N) (Fin N) ℂ) : putAt i A (product B) =
      product (Fin.insertNth (α := fun _ => Matrix (Fin N) (Fin N) ℂ) i A B) := by
  ext k l
  rw [putAt_apply, product_apply, product_apply, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- What is left once the one at `i` has answered, times a matrix, has the trace of the whole times
that matrix with the answer at `i`. -/
theorem trace_leftOnce_mul (i : Fin (n + 1)) (R : Mat N (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ)
    (M : Mat N n) : (leftOnce i R A * M).trace = (R * putAt i A M).trace := by
  have h1 : R = (R.submatrix (apart i).symm (apart i).symm).submatrix (apart i) (apart i) := by
    ext k l
    simp
  rw [h1, putAt, Matrix.submatrix_mul_equiv, trace_submatrix_equiv, ← h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, leftOnce,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Matrix.submatrix_apply,
    apart_symm_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) Finset.sum_comm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_)
  exact mul_assoc _ _ _

/-- `leftOnce` goes along with sums and multiples of the answer. -/
def leftOnceMap (i : Fin (n + 1)) (R : Mat N (n + 1)) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Mat N n where
  toFun A := leftOnce i R A
  map_add' A B := by
    ext k l
    simp only [leftOnce, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext k l
    simp only [leftOnce, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem leftOnceMap_apply (i : Fin (n + 1)) (R : Mat N (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) :
    leftOnceMap i R A = leftOnce i R A := rfl

theorem leftOnce_add_answer (i : Fin (n + 1)) (R : Mat N (n + 1)) (A B : Matrix (Fin N) (Fin N) ℂ) :
    leftOnce i R (A + B) = leftOnce i R A + leftOnce i R B := map_add (leftOnceMap i R) A B

theorem leftOnce_smul_answer (i : Fin (n + 1)) (R : Mat N (n + 1)) (c : ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : leftOnce i R (c • A) = c • leftOnce i R A :=
  map_smul (leftOnceMap i R) c A

theorem leftOnce_sub_answer (i : Fin (n + 1)) (R : Mat N (n + 1)) (A B : Matrix (Fin N) (Fin N) ℂ) :
    leftOnce i R (A - B) = leftOnce i R A - leftOnce i R B := map_sub (leftOnceMap i R) A B

theorem leftOnce_add (i : Fin (n + 1)) (R S : Mat N (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) :
    leftOnce i (R + S) A = leftOnce i R A + leftOnce i S A := by
  ext k l
  simp only [leftOnce, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem leftOnce_smul (i : Fin (n + 1)) (c : ℂ) (R : Mat N (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) :
    leftOnce i (c • R) A = c • leftOnce i R A := by
  ext k l
  simp only [leftOnce, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem leftOnce_sum {ι : Type*} (i : Fin (n + 1)) (s : Finset ι) (R : ι → Mat N (n + 1))
    (A : Matrix (Fin N) (Fin N) ℂ) : leftOnce i (∑ q ∈ s, R q) A = ∑ q ∈ s, leftOnce i (R q) A := by
  let f : Mat N (n + 1) →+ Mat N n :=
    { toFun := fun R => leftOnce i R A
      map_zero' := by
        ext k l
        simp [leftOnce]
      map_add' := fun R S => leftOnce_add i R S A }
  exact map_sum f R s

theorem leftOnce_real_smul (i : Fin (n + 1)) (c : ℝ) (R : Mat N (n + 1))
    (A : Matrix (Fin N) (Fin N) ℂ) : leftOnce i (c • R) A = c • leftOnce i R A := by
  rw [← Complex.coe_smul, leftOnce_smul, Complex.coe_smul]

/-- If the one at `i` is on its own in `r`, its answer changes nothing for the others but the size.
-/
theorem leftOnce_putAt (i : Fin (n + 1)) (r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n)
    (A : Matrix (Fin N) (Fin N) ℂ) : leftOnce i (putAt i r R) A = (r * A).trace • R := by
  ext k l
  simp only [leftOnce, Matrix.of_apply, putAt_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem leftOnce_withOneMore (R : Mat N n) (r A : Matrix (Fin N) (Fin N) ℂ) :
    leftOnce (Fin.last n) (withOneMore R r) A = (r * A).trace • R := by
  rw [withOneMore_eq, leftOnce_putAt]

/-- **A matrix is told by what is left for the others.** If two matrices of `n + 1` things leave
the same for the others, whatever matrix stands for the answer of the one at `i`, they are the
same. -/
theorem eq_of_leftOnce (i : Fin (n + 1)) {R S : Mat N (n + 1)}
    (h : ∀ A, leftOnce i R A = leftOnce i S A) : R = S := by
  have key : ∀ (T : Mat N (n + 1)) (a b : Fin N) (k l : Fin n → Fin N),
      leftOnce i T (Matrix.single b a 1) k l = T (Fin.insertNth (α := fun _ => Fin N) i a k)
        (Fin.insertNth (α := fun _ => Fin N) i b l) := by
    intro T a b k l
    simp only [leftOnce, Matrix.of_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      simp [hb.symm]
    · simp
    · intro a' _ ha
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [ha.symm]
    · simp
  ext k l
  have h1 := congrFun (congrFun (h (Matrix.single (l i) (k i) 1))
    (fun j => k (i.succAbove j))) (fun j => l (i.succAbove j))
  rw [key, key] at h1
  have e : ∀ k : Fin (n + 1) → Fin N,
      Fin.insertNth (α := fun _ => Fin N) i (k i) (fun j => k (i.succAbove j)) = k :=
    fun k => (apart i).symm_apply_apply k
  rwa [e, e] at h1

/-! ### What stays Hermitian, and what stays not below nought -/

theorem leftOnce_conj (i : Fin (n + 1)) (R : Mat N (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) :
    (leftOnce i R A)ᴴ = leftOnce i Rᴴ Aᴴ := by
  ext k l
  simp only [leftOnce, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum, star_mul']
  exact Finset.sum_comm

theorem leftOnce_isHermitian (i : Fin (n + 1)) {R : Mat N (n + 1)} {A : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (hA : A.IsHermitian) : (leftOnce i R A).IsHermitian := by
  rw [Matrix.IsHermitian, leftOnce_conj, hR.eq, hA.eq]

/-- What is left for the others is not below nought, if neither the matrix of all nor that of the
answer is. -/
theorem leftOnce_posSemidef (i : Fin (n + 1)) {R : Mat N (n + 1)} {A : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) (hA : A.PosSemidef) : (leftOnce i R A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have h := trace_mul_nonneg hR
    (putAt_posSemidef i hA (Matrix.posSemidef_vecMulVec_self_star x))
  rwa [← trace_leftOnce_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h

theorem withOneMore_isHermitian {R : Mat N n} {r : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (hr : r.IsHermitian) : (withOneMore R r).IsHermitian := by
  rw [withOneMore_eq]
  exact putAt_isHermitian _ hr hR

/-- One more on its own: the matrix is not below nought, if neither that of the first nor that of
the one more is. -/
theorem withOneMore_posSemidef {R : Mat N n} {r : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) (hr : r.PosSemidef) : (withOneMore R r).PosSemidef := by
  rw [withOneMore_eq]
  exact putAt_posSemidef _ hr hR

theorem trace_withOneMore (R : Mat N n) (r : Matrix (Fin N) (Fin N) ℂ) :
    (withOneMore R r).trace = R.trace * r.trace := by
  rw [withOneMore_eq, trace_putAt, mul_comm]

theorem trace_leftOnce (i : Fin (n + 1)) (R : Mat N (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) :
    (leftOnce i R A).trace = (R * putAt i A 1).trace := by
  rw [← trace_leftOnce_mul, Matrix.mul_one]

/-- If the one at `i` is not asked, the size of what is left is that of the whole. -/
theorem trace_leftOnce_one (i : Fin (n + 1)) (R : Mat N (n + 1)) :
    (leftOnce i R 1).trace = R.trace := by
  rw [trace_leftOnce, putAt_one, Matrix.mul_one]

end Places

end HalfATrade.AnyNumber
