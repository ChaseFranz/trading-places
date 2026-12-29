import TradingPlaces.Proof.AnyNumberTablePairs
import TradingPlaces.Proof.ThingsEverySizeRim

/-!
# Any number of things: one thing, two things, and density matrices (part 4)

**What is proved here.** Common ground for the parts of the proof, file 4 of 4.

* `AnyNumber.ofOne`, `toOne`, `ofTwo`, `toTwo`: between the matrices for rows of one or two and
  those of one thing or a pair, there and back, with Hermitian, not below nought, trace, density
  matrix, chances and table carried along, and half the trade (`ofTwo_turn`).
* `AnyNumber.rowOfOne`, `rowOfTwo`: the same for the ways themselves, and their rim
  (`mem_closure_one`, `mem_closure_two`). `one_of_rows`, `two_of_rows`: the ways of one and of two,
  read off from the rows, if these are given by matrices. `quantumMany_one`, `quantumMany_two`: so
  it is for quantum things.
* `AnyNumber.chances_of_row`: the table of a density matrix is a row of chances.
* `AnyNumber.closed_quantumRows`: the ways of `n` quantum things are a closed set.
* `density_withOneMore`, `density_leftOnce`, `density_halfAt_turn`: density matrices from density
  matrices.

**The way, in plain words.** Rows of one are entries and rows of two are pairs, so this is only
another way of writing. The chances of all answers of one add up to the chance without this one,
because the matrices of yes and no add up to one. The density matrices are a closed and bounded
set, and the chances go along with small changes, so nothing is missing on the rim.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## One thing -/

/-- A row for one place, and the entry at this place. -/
def oneRow (N : ℕ) : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N)

theorem oneRow_apply (k : Fin 1 → Fin N) : oneRow N k = k 0 := rfl

theorem oneRow_symm_apply (a : Fin N) : (oneRow N).symm a = fun _ => a := rfl

/-- The matrix of one thing as a matrix for a row of one. -/
def ofOne (r : Matrix (Fin N) (Fin N) ℂ) : Mat N 1 := r.submatrix (oneRow N) (oneRow N)

/-- The matrix for a row of one as the matrix of one thing. -/
def toOne (R : Mat N 1) : Matrix (Fin N) (Fin N) ℂ :=
  R.submatrix (oneRow N).symm (oneRow N).symm

theorem ofOne_apply (r : Matrix (Fin N) (Fin N) ℂ) (k l : Fin 1 → Fin N) :
    ofOne r k l = r (k 0) (l 0) := rfl

theorem toOne_apply (R : Mat N 1) (a b : Fin N) : toOne R a b = R (fun _ => a) (fun _ => b) := rfl

theorem toOne_ofOne (r : Matrix (Fin N) (Fin N) ℂ) : toOne (ofOne r) = r := rfl

theorem ofOne_toOne (R : Mat N 1) : ofOne (toOne R) = R := by
  rw [ofOne, toOne, Matrix.submatrix_submatrix]
  simp

theorem ofOne_isHermitian {r : Matrix (Fin N) (Fin N) ℂ} :
    (ofOne r).IsHermitian ↔ r.IsHermitian :=
  ⟨fun h => h.submatrix (oneRow N).symm, fun h => h.submatrix (oneRow N)⟩

theorem toOne_isHermitian {R : Mat N 1} : (toOne R).IsHermitian ↔ R.IsHermitian := by
  rw [← ofOne_isHermitian, ofOne_toOne]

theorem ofOne_posSemidef {r : Matrix (Fin N) (Fin N) ℂ} : (ofOne r).PosSemidef ↔ r.PosSemidef :=
  ⟨fun h => h.submatrix (oneRow N).symm, fun h => h.submatrix (oneRow N)⟩

theorem toOne_posSemidef {R : Mat N 1} : (toOne R).PosSemidef ↔ R.PosSemidef := by
  rw [← ofOne_posSemidef, ofOne_toOne]

theorem trace_ofOne (r : Matrix (Fin N) (Fin N) ℂ) : (ofOne r).trace = r.trace :=
  trace_submatrix_equiv _ _

theorem trace_toOne (R : Mat N 1) : (toOne R).trace = R.trace := trace_submatrix_equiv _ _

theorem ofOne_density {r : Matrix (Fin N) (Fin N) ℂ} : Density (ofOne r) ↔ Density r :=
  ⟨fun h => ⟨ofOne_posSemidef.mp h.1, trace_ofOne r ▸ h.2⟩,
    fun h => ⟨ofOne_posSemidef.mpr h.1, (trace_ofOne r).trans h.2⟩⟩

theorem toOne_density {R : Mat N 1} : Density (toOne R) ↔ Density R := by
  rw [← ofOne_density, ofOne_toOne]

/-- A way of one thing as a way of a row of one. -/
def rowOfOne (x : Way Q) : Row Q 1 := fun y a => x (y 0) (a 0)

/-- **The table of a row of one is the chances of the one.** -/
theorem table_ofOne (E : Q → Matrix (Fin N) (Fin N) ℂ) (r : Matrix (Fin N) (Fin N) ℂ) :
    tableOfRow E (ofOne r) = rowOfOne (chances E r) := by
  funext y a
  have h : answerOfRow E y a = (answer E (y 0) (a 0)).submatrix (oneRow N) (oneRow N) := by
    ext k l
    simp [answerOfRow, oneRow_apply]
  rw [tableOfRow, h, ofOne, Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
  rfl

theorem table_toOne (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N 1) :
    rowOfOne (chances E (toOne R)) = tableOfRow E R := by
  rw [← table_ofOne, ofOne_toOne]

theorem rowOfOne_injective : Function.Injective (rowOfOne (Q := Q)) := by
  intro x y h
  funext q a
  exact congrFun (congrFun h fun _ => q) fun _ => a

/-! ## Two things -/

/-- A row for two places, and the pair of its entries. -/
def twoRow (N : ℕ) : (Fin 2 → Fin N) ≃ Fin N × Fin N := finTwoArrowEquiv (Fin N)

theorem twoRow_apply (k : Fin 2 → Fin N) : twoRow N k = (k 0, k 1) := rfl

theorem twoRow_symm_apply (p : Fin N × Fin N) : (twoRow N).symm p = ![p.1, p.2] := rfl

/-- The matrix of a pair as a matrix for a row of two. -/
def ofTwo (R : PairMat N) : Mat N 2 := R.submatrix (twoRow N) (twoRow N)

/-- The matrix for a row of two as the matrix of a pair. -/
def toTwo (R : Mat N 2) : PairMat N := R.submatrix (twoRow N).symm (twoRow N).symm

theorem ofTwo_apply (R : PairMat N) (k l : Fin 2 → Fin N) :
    ofTwo R k l = R (k 0, k 1) (l 0, l 1) := rfl

theorem toTwo_apply (R : Mat N 2) (p q : Fin N × Fin N) :
    toTwo R p q = R ![p.1, p.2] ![q.1, q.2] := rfl

theorem toTwo_ofTwo (R : PairMat N) : toTwo (ofTwo R) = R := rfl

theorem ofTwo_toTwo (R : Mat N 2) : ofTwo (toTwo R) = R := by
  rw [ofTwo, toTwo, Matrix.submatrix_submatrix]
  simp

theorem ofTwo_isHermitian {R : PairMat N} : (ofTwo R).IsHermitian ↔ R.IsHermitian :=
  ⟨fun h => h.submatrix (twoRow N).symm, fun h => h.submatrix (twoRow N)⟩

theorem toTwo_isHermitian {R : Mat N 2} : (toTwo R).IsHermitian ↔ R.IsHermitian := by
  rw [← ofTwo_isHermitian, ofTwo_toTwo]

theorem ofTwo_posSemidef {R : PairMat N} : (ofTwo R).PosSemidef ↔ R.PosSemidef :=
  ⟨fun h => h.submatrix (twoRow N).symm, fun h => h.submatrix (twoRow N)⟩

theorem toTwo_posSemidef {R : Mat N 2} : (toTwo R).PosSemidef ↔ R.PosSemidef := by
  rw [← ofTwo_posSemidef, ofTwo_toTwo]

theorem trace_ofTwo (R : PairMat N) : (ofTwo R).trace = R.trace := trace_submatrix_equiv _ _

theorem trace_toTwo (R : Mat N 2) : (toTwo R).trace = R.trace := trace_submatrix_equiv _ _

theorem ofTwo_density {R : PairMat N} : Density (ofTwo R) ↔ Density R :=
  ⟨fun h => ⟨ofTwo_posSemidef.mp h.1, trace_ofTwo R ▸ h.2⟩,
    fun h => ⟨ofTwo_posSemidef.mpr h.1, (trace_ofTwo R).trans h.2⟩⟩

theorem toTwo_density {R : Mat N 2} : Density (toTwo R) ↔ Density R := by
  rw [← ofTwo_density, ofTwo_toTwo]

/-- A way of two things as a way of a row of two. -/
def rowOfTwo (s : Both Q) : Row Q 2 := fun y a => s (y 0) (a 0) (y 1) (a 1)

/-- **The table of a row of two is the table of the pair.** -/
theorem table_ofTwo (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : PairMat N) :
    tableOfRow E (ofTwo R) = rowOfTwo (table E R) := by
  funext y a
  have h : answerOfRow E y a =
      (answer E (y 0) (a 0) ⊗ₖ answer E (y 1) (a 1)).submatrix (twoRow N) (twoRow N) := by
    ext k l
    simp [answerOfRow, twoRow_apply, Fin.prod_univ_two]
  rw [tableOfRow, h, ofTwo, Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
  rfl

theorem table_toTwo (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N 2) :
    rowOfTwo (table E (toTwo R)) = tableOfRow E R := by
  rw [← table_ofTwo, ofTwo_toTwo]

theorem rowOfTwo_injective : Function.Injective (rowOfTwo (Q := Q)) := by
  intro s t h
  funext p a q b
  exact congrFun (congrFun h ![p, q]) ![a, b]

/-! ## Going between goes along with all that is done -/

theorem ofTwo_mul (R S : PairMat N) : ofTwo R * ofTwo S = ofTwo (R * S) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem ofTwo_conj (R : PairMat N) : (ofTwo R)ᴴ = ofTwo Rᴴ := rfl

theorem halfAt_two : (halfAt 0 1 : Mat N 2) = ofTwo (halfSwap (Fin N)) := by
  ext k l
  have h : (k = fun m => l (Equiv.swap 0 1 m)) ↔ (k 1, k 0) = (l 0, l 1) := by
    rw [funext_iff, Fin.forall_fin_two, Prod.mk.injEq]
    simp [and_comm]
  have h' : k = l ↔ (k 0, k 1) = (l 0, l 1) := by
    rw [funext_iff, Fin.forall_fin_two, Prod.mk.injEq]
  rw [ofTwo_apply]
  simp only [halfAt, halfSwap, Matrix.add_apply, Matrix.smul_apply, swapAt, Matrix.of_apply,
    Levels.swap_apply, Matrix.one_apply, h, h', Prod.swap_prod_mk]

/-- Half the trade of a row of two is half the trade of the pair. -/
theorem ofTwo_turn (R : PairMat N) : ofTwo (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) =
    halfAt 0 1 * ofTwo R * (halfAt 0 1)ᴴ := by
  rw [halfAt_two, ofTwo_conj, ofTwo_mul, ofTwo_mul]

theorem toTwo_turn (R : Mat N 2) : toTwo (halfAt 0 1 * R * (halfAt 0 1)ᴴ) =
    halfSwap (Fin N) * toTwo R * (halfSwap (Fin N))ᴴ := by
  rw [← toTwo_ofTwo (halfSwap (Fin N) * toTwo R * (halfSwap (Fin N))ᴴ), ofTwo_turn, ofTwo_toTwo]

/-- Two, each on its own, are one with one more. -/
theorem withOneMore_ofOne (r s : Matrix (Fin N) (Fin N) ℂ) :
    withOneMore (ofOne r) s = ofTwo (r ⊗ₖ s) := rfl

/-- One thing is one more than none. -/
theorem withOneMore_none (r : Matrix (Fin N) (Fin N) ℂ) :
    withOneMore (1 : Mat N 0) r = ofOne r := by
  ext k l
  rw [ofOne_apply]
  simp only [withOneMore, Matrix.of_apply]
  rw [Subsingleton.elim (fun i : Fin 0 => l i.castSucc) fun i => k i.castSucc, Matrix.one_apply_eq,
    one_mul]
  rfl

/-! ## The ways of one thing and of two -/

section Ways

theorem rowOfOne_back (w : Row Q 1) : rowOfOne (fun q a => w (fun _ => q) fun _ => a) = w := by
  funext y a
  have h1 : (fun _ => y 0) = y := funext fun i => by rw [Subsingleton.elim i 0]
  have h2 : (fun _ => a 0) = a := funext fun i => by rw [Subsingleton.elim i 0]
  change w (fun _ => y 0) (fun _ => a 0) = w y a
  rw [h1, h2]

theorem rowOfTwo_back (w : Row Q 2) :
    rowOfTwo (fun p a q b => w ![p, q] ![a, b]) = w := by
  funext y a
  have h1 : ![y 0, y 1] = y := by
    funext i
    fin_cases i <;> rfl
  have h2 : ![a 0, a 1] = a := by
    funext i
    fin_cases i <;> rfl
  change w ![y 0, y 1] ![a 0, a 1] = w y a
  rw [h1, h2]

/-- The ways of one thing and the ways of a row of one are the same up to the way of writing. -/
def rowOfOneHomeo (Q : Type*) : Way Q ≃ₜ Row Q 1 where
  toFun := rowOfOne
  invFun w q a := w (fun _ => q) fun _ => a
  left_inv _ := rfl
  right_inv := rowOfOne_back
  continuous_toFun := by
    refine continuous_pi fun y => continuous_pi fun a => ?_
    exact (continuous_apply (a 0)).comp (continuous_apply (y 0))
  continuous_invFun := by
    refine continuous_pi fun q => continuous_pi fun a => ?_
    exact (continuous_apply fun _ => a).comp (continuous_apply fun _ => q)

/-- The ways of two things and the ways of a row of two are the same up to the way of writing. -/
def rowOfTwoHomeo (Q : Type*) : Both Q ≃ₜ Row Q 2 where
  toFun := rowOfTwo
  invFun w p a q b := w ![p, q] ![a, b]
  left_inv _ := rfl
  right_inv := rowOfTwo_back
  continuous_toFun := by
    refine continuous_pi fun y => continuous_pi fun a => ?_
    exact (continuous_apply (a 1)).comp ((continuous_apply (y 1)).comp
      ((continuous_apply (a 0)).comp (continuous_apply (y 0))))
  continuous_invFun := by
    refine continuous_pi fun p => continuous_pi fun a => continuous_pi fun q =>
      continuous_pi fun b => ?_
    exact (continuous_apply ![a, b]).comp (continuous_apply ![p, q])

theorem mem_one (M : Many Q) (x : Way Q) : x ∈ M.one ↔ rowOfOne x ∈ M.rows 1 := Iff.rfl

theorem mem_two (M : Many Q) (s : Both Q) : s ∈ M.two ↔ rowOfTwo s ∈ M.rows 2 := Iff.rfl

/-- The rim of the ways of one thing is read off from that of the rows of one. -/
theorem mem_closure_one (M : Many Q) (x : Way Q) :
    x ∈ closure M.one ↔ rowOfOne x ∈ closure (M.rows 1) := by
  have h := (rowOfOneHomeo Q).preimage_closure (M.rows 1)
  exact (Set.ext_iff.mp h x).symm

/-- The rim of the ways of two things is read off from that of the rows of two. -/
theorem mem_closure_two (M : Many Q) (s : Both Q) :
    s ∈ closure M.two ↔ rowOfTwo s ∈ closure (M.rows 2) := by
  have h := (rowOfTwoHomeo Q).preimage_closure (M.rows 2)
  exact (Set.ext_iff.mp h s).symm

/-- **The ways of one thing, read off.** If the rows of one are the tables of the matrices of a set
`K`, then the ways of one thing are the chances of the matrices of one thing that `K` holds. -/
theorem one_of_rows (E : Q → Matrix (Fin N) (Fin N) ℂ) {W : Set (Row Q 1)} {K : Set (Mat N 1)}
    (h : W = {w | ∃ R ∈ K, tableOfRow E R = w}) (x : Way Q) :
    rowOfOne x ∈ W ↔ ∃ r, ofOne r ∈ K ∧ chances E r = x := by
  rw [h]
  constructor
  · rintro ⟨R, hR, hw⟩
    refine ⟨toOne R, by rwa [ofOne_toOne], rowOfOne_injective ?_⟩
    rw [table_toOne, hw]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨ofOne r, hr, table_ofOne E r⟩

/-- **The ways of two things, read off.** If the rows of two are the tables of the matrices of a
set `K`, then the ways of two things are the tables of the matrices of pairs that `K` holds. -/
theorem two_of_rows (E : Q → Matrix (Fin N) (Fin N) ℂ) {W : Set (Row Q 2)} {K : Set (Mat N 2)}
    (h : W = {w | ∃ R ∈ K, tableOfRow E R = w}) (s : Both Q) :
    rowOfTwo s ∈ W ↔ ∃ R, ofTwo R ∈ K ∧ table E R = s := by
  rw [h]
  constructor
  · rintro ⟨R, hR, hw⟩
    refine ⟨toTwo R, by rwa [ofTwo_toTwo], rowOfTwo_injective ?_⟩
    rw [table_toTwo, hw]
  · rintro ⟨R, hR, rfl⟩
    exact ⟨ofTwo R, hR, table_ofTwo E R⟩

/-- One of any number of quantum things is a quantum thing. -/
theorem quantumMany_one (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    (quantumMany E).one = (quantum E).one := by
  ext x
  rw [mem_one]
  refine (one_of_rows E (K := {R | Density R}) rfl x).trans ?_
  simp only [Set.mem_ofPred_eq, ofOne_density]
  rfl

/-- Two of any number of quantum things are two quantum things. -/
theorem quantumMany_two (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    (quantumMany E).two = (quantum E).two := by
  ext s
  rw [mem_two]
  refine (two_of_rows E (K := {R | Density R}) rfl s).trans ?_
  simp only [Set.mem_ofPred_eq, ofTwo_density]
  rfl

end Ways

/-! ## The chances of any number of quantum things -/

section Quantum

theorem product_update_add (B : Fin n → Matrix (Fin N) (Fin N) ℂ) (i : Fin n)
    (A C : Matrix (Fin N) (Fin N) ℂ) : product (Function.update B i (A + C)) =
      product (Function.update B i A) + product (Function.update B i C) := by
  have h : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (k l : Fin n → Fin N),
      product (Function.update B i X) k l =
        X (k i) (l i) * ∏ m ∈ Finset.univ.erase i, B m (k m) (l m) := by
    intro X k l
    rw [product_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  ext k l
  rw [Matrix.add_apply, h, h, h, Matrix.add_apply, add_mul]

theorem answerOfRow_update (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) (a : Fin n → Bool)
    (i : Fin n) (q : Q) (b : Bool) :
    answerOfRow E (Function.update x i q) (Function.update a i b) =
      product (Function.update (fun m => answer E (x m) (a m)) i (answer E q b)) := by
  rw [answerOfRow_eq]
  refine congrArg product (funext fun m => ?_)
  by_cases h : m = i
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- If the one at `i` answers in some way or other, what it was asked does not matter. -/
theorem sum_answer_at (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) (a : Fin n → Bool)
    (i : Fin n) (q : Q) :
    ∑ b, answerOfRow E (Function.update x i q) (Function.update a i b) =
      product (Function.update (fun m => answer E (x m) (a m)) i 1) := by
  rw [Fintype.sum_bool, answerOfRow_update, answerOfRow_update, ← product_update_add, answer_sum]

/-- In the table of any matrix the answers of the others do not hang on what the one is asked. -/
theorem others_tableOfRow (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) :
    OthersByThemselves (tableOfRow E R) := by
  have h : ∀ (i : Fin n) (x : Fin n → Q) (a : Fin n → Bool) (q : Q),
      ∑ b, tableOfRow E R (Function.update x i q) (Function.update a i b) =
        (R * product (Function.update (fun m => answer E (x m) (a m)) i 1)).trace.re := by
    intro i x a q
    simp only [tableOfRow]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_answer_at]
  intro i x a q
  have h1 := h i x a (x i)
  rw [Function.update_eq_self] at h1
  rw [h, h1]

/-- The chances of a matrix that is not below nought are not below nought. -/
theorem tableOfRow_nonneg (hE : FullList E) {R : Mat N n} (hR : R.PosSemidef) (x : Fin n → Q)
    (a : Fin n → Bool) : 0 ≤ tableOfRow E R x a :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg hR (answerOfRow_posSemidef hE x a))).1

/-- **Quantum things answer by chance.** For a full list, the table of a density matrix of `n`
things is a row of chances. -/
theorem chances_of_row (hE : FullList E) {R : Mat N n} (hR : Density R) :
    ChancesOfRow (tableOfRow E R) where
  not_below := tableOfRow_nonneg hE hR.not_below
  add_up x := by rw [sum_tableOfRow, hR.trace_one, Complex.one_re]
  others_by_themselves := others_tableOfRow E R

/-! ### What is closed -/

theorem continuous_tableOfRow (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    Continuous (tableOfRow E : Mat N n → Row Q n) := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  exact Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)

/-- **The rim is counted in from the start.** The ways of `n` quantum things are a closed set. -/
theorem closed_quantumRows (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    IsClosed (quantumRows E n) := by
  have h : quantumRows E n = tableOfRow E '' {R : Mat N n | Density R} := by
    ext w
    rfl
  rw [h]
  exact (EverySize.isCompact_density.image (continuous_tableOfRow E)).isClosed

theorem closed_posSemidef (N n : ℕ) : IsClosed {R : Mat N n | R.PosSemidef} :=
  isClosed_setOfPred_posSemidef

theorem closed_isHermitian (N n : ℕ) : IsClosed {R : Mat N n | R.IsHermitian} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_id

theorem continuous_leftOnce (i : Fin (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun R : Mat N (n + 1) => leftOnce i R A := by
  refine continuous_matrix fun k l => ?_
  have h : ∀ a b, Continuous fun R : Mat N (n + 1) =>
      R (Fin.insertNth (α := fun _ => Fin N) i a k) (Fin.insertNth (α := fun _ => Fin N) i b l) *
        A b a := fun a b => (continuous_id.matrix_elem _ _).mul continuous_const
  have h1 := continuous_finsetSum Finset.univ fun a _ =>
    continuous_finsetSum Finset.univ fun b _ => h a b
  exact h1

theorem continuous_withOneMore (r : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun R : Mat N n => withOneMore R r :=
  continuous_matrix fun _ _ => (continuous_id.matrix_elem _ _).mul continuous_const

theorem continuous_turn (W : Mat N n) : Continuous fun R : Mat N n => W * R * Wᴴ :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-! ### Density matrices from density matrices -/

theorem density_withOneMore {R : Mat N n} {r : Matrix (Fin N) (Fin N) ℂ} (hR : Density R)
    (hr : Density r) : Density (withOneMore R r) :=
  ⟨withOneMore_posSemidef hR.not_below hr.not_below, by
    rw [trace_withOneMore, hR.trace_one, hr.trace_one, one_mul]⟩

theorem density_halfAt_turn (i j : Fin n) {R : Mat N n} (hR : Density R) :
    Density (halfAt i j * R * (halfAt i j)ᴴ) :=
  ⟨halfAt_turn_posSemidef i j hR.not_below, by rw [trace_halfAt_turn, hR.trace_one]⟩

/-- What is left for the others, scaled by the chance of the answer, is a density matrix, if
neither the matrix of all nor that of the answer is below nought and the chance is not nought. -/
theorem density_leftOnce (i : Fin (n + 1)) {R : Mat N (n + 1)} {A : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) (hA : A.PosSemidef) (h : (leftOnce i R A).trace.re ≠ 0) :
    Density ((leftOnce i R A).trace.re⁻¹ • leftOnce i R A) :=
  density_scaled (leftOnce_posSemidef i hR hA) h

end Quantum

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
