import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TradingPlaces.Proof.HalfATradeJoint

/-!
# Two things can trade places in two equal steps: quantum things with N levels (part 1)

**What was asked.** The last demand says that yes and no are only names. Is there more than the
quantum bit if it is left out? There is: quantum things with N levels, for each N from two on.

* `HalfATrade.each_number_of_levels`: for each N from two on there is a world with N times N less
  one questions that meets all the demands but the last.
* `HalfATrade.without_names`: so there is a world that meets all the demands but the last and is not
  as claim B says. The one found here has three levels and eight questions.

**The way, in plain words.** A quantum thing with N levels is in a density matrix: a matrix with N
rows that is not below nought and has the trace one. A question has a matrix, too; neither it nor
what is missing to one is below nought, and the chance of yes is the trace of the two matrices
multiplied. A list of questions is full if the matrix one and the matrices of the questions are a
basis of all matrices. Then

* there are N times N less one questions, and there are such lists: each Hermitian matrix lies
  between two multiples of the matrix one, so with a shift and a scale it can stand for a question,
  and a basis that holds the matrix one can be taken from these;
* the chances tell the density matrix, and to each question there are two density matrices that
  differ in the answer to this question alone.

Two things together are in a density matrix of pairs. The chance of two answers is the trace of this
matrix with the product of the matrices of the two answers, and all these chances tell the matrix of
pairs. When the other has answered, what is left for the one is a partial trace. It is not below
nought, because the trace of a product of two matrices that are not below nought is not below
nought. A step turns the matrix of pairs by *half the trade*: half of 1 + i times the matrix one,
and half of 1 - i times the matrix that trades the two. Done twice this is the trade, and two that
are alike are left as they are.

**Beside it.**

* `Levels.quantum_meets`: this holds for each full list of questions.
* `Levels.names_iff`: such a world, with two levels or more, meets the last demand if and only if
  there are two levels and yes and no share each question evenly.
* `Levels.two_levels`: with two levels and even questions all nine demands are met. This is claim C.
* `Levels.only_the_names_fail`: for each N from two on there is a world as above in which the last
  demand is not met.
* `Levels.with_three_questions_too`: also with three questions the other demands are not enough for
  the words of claim B. There the things have two levels, but the questions are uneven.
* `Levels.undone_step`, `Levels.undone_meets`: if in a world a step leads from pairs to pairs and
  two steps are the trade, then the step can be undone, and with the step undone the world meets
  each demand that it met. `Levels.undone_differs`: if there is a question, and the demands 0, 2 and
  3 are met as well, the step undone is another step.
* `Levels.one_step_only`: if the ways of one thing and the ways of two are those of quantum things
  with any number of levels, there is one such step only, and the same step undone.
* `Levels.after_any_answer`: the one is still a thing after any yes-or-no answer of the other, not
  only after those of the list.

**Not shown here.** That only quantum things with N levels meet all the demands but the last;
see part 2. And `Levels.one_step_only` takes for granted that the ways of one thing and the
ways of two are those of quantum things.
-/

namespace HalfATrade
namespace Levels

open Matrix
open scoped Kronecker ComplexOrder

variable {Q n : Type*}

/-! ## The words -/

/-- **A density matrix:** not below nought, and with the trace one. -/
structure Density [Fintype n] (r : Matrix n n ℂ) : Prop where
  not_below : r.PosSemidef
  trace_one : r.trace = 1

/-- The matrix one, and then the matrices of the questions. -/
def withOne [DecidableEq n] (E : Q → Matrix n n ℂ) : Option Q → Matrix n n ℂ
  | none => 1
  | some q => E q

/-- The matrix of an answer: that of the question for yes, and what is missing to one for no. -/
def answer [DecidableEq n] (E : Q → Matrix n n ℂ) (q : Q) : Bool → Matrix n n ℂ
  | true => E q
  | false => 1 - E q

/-- **A full list of questions.** Each question has a matrix. Neither the matrix of yes nor that of
no is below nought. The matrix one and the matrices of the questions are a basis: none of them is
made of the others, and all matrices are made of them. -/
structure FullList [DecidableEq n] (E : Q → Matrix n n ℂ) : Prop where
  not_below : ∀ q a, (answer E q a).PosSemidef
  apart : LinearIndependent ℂ (withOne E)
  enough : ⊤ ≤ Submodule.span ℂ (Set.range (withOne E))

/-- How likely each answer of one thing is that is in the density matrix `r`. -/
def chances [Fintype n] [DecidableEq n] (E : Q → Matrix n n ℂ) (r : Matrix n n ℂ) : Way Q :=
  fun q a => (r * answer E q a).trace.re

/-- How likely each pair of answers of two things is that are in the density matrix `R` of pairs. -/
def table [Fintype n] [DecidableEq n] (E : Q → Matrix n n ℂ)
    (R : Matrix (n × n) (n × n) ℂ) : Both Q :=
  fun p a q b => (R * (answer E p a ⊗ₖ answer E q b)).trace.re

/-- The matrix that trades the two things. -/
def swap (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  (1 : Matrix (n × n) (n × n) ℂ).submatrix (Equiv.prodComm n n) (Equiv.refl _)

/-- **Half the trade.** Done twice it is the matrix that trades the two. -/
noncomputable def halfSwap (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  ((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • swap n

/-- **The quantum world** of a list of questions. One thing can be in each density matrix, two
together in each density matrix of pairs. A step takes the density matrix that has the given table -
there is one at the most, see `table_injective` - and turns it by half the trade. (To a table that
two things cannot have it gives something, and nobody asks what.) -/
noncomputable def quantum [Fintype n] [DecidableEq n] (E : Q → Matrix n n ℂ) : World Q where
  one := chances E '' {r | Density r}
  two := table E '' {R | Density R}
  step := fun s => table E (halfSwap n *
    (Classical.epsilon fun R => Density R ∧ table E R = s) * (halfSwap n)ᴴ)

/-! ## Traces -/

section Traces

variable [Fintype n]

/-- The trace of the product of two matrices that are not below nought is not below nought. -/
theorem trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  open scoped MatrixOrder in
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [hC, star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact h

/-- For two Hermitian matrices the trace of the product is real. -/
theorem ofReal_trace_mul {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  rw [← Complex.conj_eq_iff_re]
  have h := Matrix.trace_conjTranspose (A * B)
  rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm] at h
  exact h.symm

/-- A matrix that is not below nought and has a trace other than nought can be scaled to a density
matrix. -/
theorem density_of {X : Matrix n n ℂ} (hX : X.PosSemidef) (h : X.trace ≠ 0) :
    Density (X.trace⁻¹ • X) := by
  refine ⟨hX.smul (inv_nonneg.mpr hX.trace_nonneg), ?_⟩
  rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h]

end Traces

/-! ## The matrix that trades, and half of it -/

section Swap

theorem quarter_one : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = Complex.I / 2 := by
  linear_combination Complex.I_mul_I / 4

theorem quarter_two : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -(Complex.I / 2) := by
  linear_combination Complex.I_mul_I / 4

theorem quarter_three : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) = 1 / 2 := by
  linear_combination -Complex.I_mul_I / 4

theorem quarter_four : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 / 2 := by
  linear_combination -Complex.I_mul_I / 4

variable [DecidableEq n]

theorem swap_apply (i j : n × n) : swap n i j = if i.swap = j then 1 else 0 := by
  simp [swap, Matrix.one_apply]

theorem swap_conj : (swap n)ᴴ = swap n := by
  ext i j
  rw [Matrix.conjTranspose_apply, swap_apply, swap_apply]
  have : (j.swap = i) ↔ (i.swap = j) := by
    constructor <;> (rintro rfl; simp)
  simp [this, apply_ite]

/-- Up to a factor half the trade is one less i times the trade. (The factor falls out when a
density matrix is turned.) -/
theorem halfSwap_eq : halfSwap n = ((1 + Complex.I) / 2) • (1 - Complex.I • swap n) := by
  have e : (1 - Complex.I) / 2 = -((1 + Complex.I) / 2 * Complex.I) := by
    linear_combination Complex.I_mul_I / 2
  rw [halfSwap, e]
  module

theorem halfSwap_conj :
    (halfSwap n)ᴴ = ((1 - Complex.I) / 2) • 1 + ((1 + Complex.I) / 2) • swap n := by
  simp [halfSwap, swap_conj, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, sub_eq_add_neg]

variable [Fintype n]

theorem swap_mul {m : Type*} (M : Matrix (n × n) m ℂ) :
    swap n * M = M.submatrix Prod.swap id := by
  rw [swap, Matrix.one_submatrix_mul]
  rfl

theorem mul_swap (M : Matrix (n × n) (n × n) ℂ) :
    M * swap n = M.submatrix id Prod.swap := by
  have h := swap_mul (n := n) Mᴴ
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, swap_conj, Matrix.conjTranspose_conjTranspose] at h2
  rw [h2]
  ext i j
  simp

theorem swap_mul_swap : swap n * swap n = 1 := by
  rw [swap_mul]
  ext i j
  simp [swap_apply, Matrix.one_apply]

theorem swap_kronecker (A B : Matrix n n ℂ) :
    swap n * (A ⊗ₖ B) * swap n = B ⊗ₖ A := by
  rw [swap_mul, mul_swap]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kroneckerMap_apply, mul_comm]

/-- Half the trade, done twice, is the trade. -/
theorem halfSwap_mul_halfSwap : halfSwap n * halfSwap n = swap n := by
  simp only [halfSwap, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, swap_mul_swap, smul_add, smul_smul]
  rw [quarter_one, quarter_two, quarter_three, quarter_four]
  module

/-- What half the trade makes of a matrix, written out. -/
theorem halfSwap_turn (M : Matrix (n × n) (n × n) ℂ) :
    halfSwap n * M * (halfSwap n)ᴴ = (1 / 2 : ℂ) • (M + swap n * M * swap n) +
      (Complex.I / 2) • (M * swap n - swap n * M) := by
  rw [halfSwap_conj]
  simp only [halfSwap, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
  rw [quarter_one, quarter_two, quarter_three, quarter_four]
  module

/-- What half the trade undone makes of a matrix, written out. -/
theorem halfSwap_turn_back (M : Matrix (n × n) (n × n) ℂ) :
    (halfSwap n)ᴴ * M * halfSwap n = (1 / 2 : ℂ) • (M + swap n * M * swap n) -
      (Complex.I / 2) • (M * swap n - swap n * M) := by
  rw [halfSwap_conj]
  simp only [halfSwap, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
  rw [quarter_one, quarter_two, quarter_three, quarter_four]
  module

/-- Half the trade can be undone. -/
theorem halfSwap_unitary : halfSwap n * (halfSwap n)ᴴ = 1 := by
  have h := halfSwap_turn (n := n) 1
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, swap_mul_swap, sub_self, smul_zero,
    add_zero] at h
  rw [h]
  module

theorem halfSwap_unitary' : (halfSwap n)ᴴ * halfSwap n = 1 :=
  mul_eq_one_comm.mp halfSwap_unitary

theorem swap_mul_halfSwap : swap n * halfSwap n = (halfSwap n)ᴴ := by
  rw [halfSwap_conj, halfSwap, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    swap_mul_swap, add_comm]

theorem halfSwap_conj_mul_swap : (halfSwap n)ᴴ * swap n = halfSwap n := by
  rw [halfSwap_conj, halfSwap, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    swap_mul_swap, add_comm]

/-- Two that are alike, each on its own, are left as they are. -/
theorem halfSwap_alike (r : Matrix n n ℂ) :
    halfSwap n * (r ⊗ₖ r) * (halfSwap n)ᴴ = r ⊗ₖ r := by
  have h : swap n * (r ⊗ₖ r) = (r ⊗ₖ r) * swap n := by
    have h := congrArg (· * swap n) (swap_kronecker r r)
    simpa [Matrix.mul_assoc, swap_mul_swap] using h
  rw [halfSwap_turn, swap_kronecker, h, sub_self, smul_zero, add_zero]
  module

end Swap

/-! ## There are full lists of questions -/

section Lists

variable [Fintype n] [DecidableEq n]

/-- A Hermitian matrix lies between two multiples of the matrix one. -/
theorem exists_bound {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ c : ℝ, 0 < c ∧ (c • (1 : Matrix n n ℂ) + H).PosSemidef ∧
      (c • (1 : Matrix n n ℂ) - H).PosSemidef := by
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self H hH.isSelfAdjoint
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  have h2 := IsSelfAdjoint.neg_algebraMap_norm_le_self H hH.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h1 h2
  open scoped Matrix.Norms.L2Operator in
  refine ⟨‖H‖ + 1, by positivity, ?_, ?_⟩
  · have h := h2.add (Matrix.PosSemidef.one (n := n) (R := ℂ))
    convert h using 1
    module
  · have h := h1.add (Matrix.PosSemidef.one (n := n) (R := ℂ))
    convert h using 1
    module

/-- The matrix one, and the matrices that can stand for a question which yes and no share evenly. -/
def evenOnes (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℂ) :=
  {X | X.PosSemidef ∧ (1 - X).PosSemidef ∧ (X = 1 ∨ X.trace = Fintype.card n / 2)}

theorem one_mem_evenOnes : (1 : Matrix n n ℂ) ∈ evenOnes n :=
  ⟨.one, by simpa using Matrix.PosSemidef.zero, .inl rfl⟩

/-- Each Hermitian matrix is a sum of multiples of such matrices. -/
theorem hermitian_mem_span [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : H ∈ Submodule.span ℂ (evenOnes n) := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := by simp
  set H' : Matrix n n ℂ := H - (H.trace / Fintype.card n) • 1 with hH'
  have htr : star H.trace = H.trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  have hherm : H'.IsHermitian := by
    rw [hH', Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    congr 2
    rw [star_div₀, htr]
    simp
  have h0 : H'.trace = 0 := by
    rw [hH', Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ hN, sub_self]
  obtain ⟨c, hc, h1, h2⟩ := exists_bound hherm
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hmem : ((2 * c)⁻¹ : ℝ) • (c • (1 : Matrix n n ℂ) + H') ∈ evenOnes n := by
    refine ⟨h1.smul (by positivity), ?_, .inr ?_⟩
    · have h := h2.smul (a := ((2 * c)⁻¹ : ℝ)) (by positivity)
      convert h using 1
      have e : (1 : Matrix n n ℂ) = ((2 * c)⁻¹ * (2 * c) : ℝ) • 1 := by
        rw [inv_mul_cancel₀ (by positivity), one_smul]
      nth_rewrite 1 [e]
      module
    · rw [Matrix.trace_smul, Matrix.trace_add, h0, Matrix.trace_smul, Matrix.trace_one, add_zero,
        smul_smul, Complex.real_smul]
      push_cast
      field_simp
  have e : H = ((2 * c : ℝ) : ℂ) • (((2 * c)⁻¹ : ℝ) • (c • (1 : Matrix n n ℂ) + H')) +
      (H.trace / Fintype.card n - c) • (1 : Matrix n n ℂ) := by
    rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, hH', sub_smul,
      Complex.coe_smul]
    abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hmem))
    (Submodule.smul_mem _ _ (Submodule.subset_span one_mem_evenOnes))

/-- All matrices are sums of multiples of such matrices. -/
theorem span_evenOnes [Nonempty n] : Submodule.span ℂ (evenOnes n) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [← realPart_add_I_smul_imaginaryPart X]
  exact Submodule.add_mem _ (hermitian_mem_span (realPart X).2)
    (Submodule.smul_mem _ _ (hermitian_mem_span (imaginaryPart X).2))

/-- **There is a full list of questions** for each number of levels from one on. It has one question
less than the number of levels times itself, and each of its questions is shared evenly by yes and
no: its matrix has half the number of levels for its trace. -/
theorem exists_fullList (N : ℕ) (hN : 1 ≤ N) :
    ∃ E : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ ∀ q, (E q).trace = N / 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hs : LinearIndepOn ℂ id ({1} : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    LinearIndepOn.singleton (by simp)
  obtain ⟨b, hbt, hsb, htb, hb⟩ := exists_linearIndepOn_id_extension hs
    (Set.singleton_subset_iff.mpr (one_mem_evenOnes (n := Fin N)))
  have h1b : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ b := hsb rfl
  have hspan : ⊤ ≤ Submodule.span ℂ b := by
    rw [← span_evenOnes (n := Fin N)]
    exact Submodule.span_le.mpr htb
  have hspan' : ⊤ ≤ Submodule.span ℂ
      (Set.range fun x : b => (x : Matrix (Fin N) (Fin N) ℂ)) := by
    simpa using hspan
  let B := Module.Basis.mk (v := fun x : b => (x : Matrix (Fin N) (Fin N) ℂ)) hb hspan'
  have hcard : Nat.card b = N ^ 2 := by
    rw [← Module.finrank_eq_nat_card_basis B, Module.finrank_matrix]
    simp [sq]
  have hfin : Finite b := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hcard' : Nat.card ↥(b \ {1}) = N ^ 2 - 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem h1b, ← Nat.card_coe_set_eq, hcard]
  have hfin' : Finite ↥(b \ {1}) := (b.toFinite.subset Set.sdiff_subset).to_subtype
  let e := Finite.equivFinOfCardEq hcard'
  let φ : Option (Fin (N ^ 2 - 1)) → b :=
    fun o => o.elim ⟨1, h1b⟩ fun q => ⟨(e.symm q).1, (e.symm q).2.1⟩
  have hφ : withOne (fun q => (e.symm q).1) =
      (fun x : b => (x : Matrix (Fin N) (Fin N) ℂ)) ∘ φ := by
    funext o
    cases o <;> rfl
  have hinj : Function.Injective φ := by
    rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (e.symm q).2.2
    · exact absurd (congrArg Subtype.val h) (e.symm p).2.2
    · have h' : (e.symm p).1 = (e.symm q).1 := congrArg (fun x : b => x.1) h
      have h'' : e.symm p = e.symm q := Subtype.ext h'
      rw [e.symm.injective h'']
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    by_cases h : x = 1
    · exact ⟨none, Subtype.ext h.symm⟩
    · exact ⟨some (e ⟨x, hx, h⟩), by simp [φ]⟩
  refine ⟨fun q => (e.symm q).1, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro q (_ | _)
    · exact (hbt (e.symm q).2.1).2.1
    · exact (hbt (e.symm q).2.1).1
  · rw [hφ]
    exact LinearIndependent.comp hb φ hinj
  · rw [hφ, hsurj.range_comp]
    exact hspan'
  · intro q
    have h := (hbt (e.symm q).2.1).2.2
    simpa using h.resolve_left (e.symm q).2.2

/-- **How many questions.** A full list has one question less than the number of levels times
itself. -/
theorem FullList.card_add_one [Fintype Q] {E : Q → Matrix n n ℂ} (hE : FullList E) :
    Fintype.card Q + 1 = Fintype.card n ^ 2 := by
  have h := Module.finrank_eq_card_basis (Module.Basis.mk hE.apart hE.enough)
  rw [Module.finrank_matrix, Fintype.card_option] at h
  simp only [Module.finrank_self, mul_one] at h
  rw [← h, sq]

omit [Fintype n] in
/-- A full list needs a level. -/
theorem FullList.nonempty {E : Q → Matrix n n ℂ} (hE : FullList E) : Nonempty n := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hE.apart.ne_zero none (Subsingleton.elim _ _)

omit [Fintype n] in
/-- With half of each matrix a full list is a full list still. -/
theorem FullList.halve {E : Q → Matrix n n ℂ} (hE : FullList E) :
    FullList fun q => (1 / 2 : ℂ) • E q := by
  let w : Option Q → ℂˣ := fun o => o.elim 1 fun _ => Units.mk0 (1 / 2 : ℂ) (by norm_num)
  let B := (Module.Basis.mk hE.apart hE.enough).unitsSMul w
  have hB : (B : Option Q → Matrix n n ℂ) = withOne fun q => (1 / 2 : ℂ) • E q := by
    funext o
    rw [Module.Basis.unitsSMul_apply, Module.Basis.mk_apply]
    cases o with
    | none => simp [w, withOne]
    | some q => rfl
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (0 : ℂ) ≤ 1 / 2 := by
      rw [Complex.nonneg_iff]
      norm_num
    rintro q (_ | _)
    · have h := (((hE.not_below q false).add .one)).smul h0
      convert h using 1
      simp only [answer]
      module
    · exact (hE.not_below q true).smul h0
  · rw [← hB]
    exact B.linearIndependent
  · rw [← hB]
    exact B.span_eq.ge

end Lists

/-! ## What the chances tell -/

section Tables

variable [Fintype n] [DecidableEq n] {E : Q → Matrix n n ℂ}

omit [Fintype n] in
theorem answer_sum (E : Q → Matrix n n ℂ) (q : Q) : answer E q true + answer E q false = 1 := by
  simp [answer]

omit [DecidableEq n] in
theorem Density.kronecker {r r' : Matrix n n ℂ} (h : Density r) (h' : Density r') :
    Density (r ⊗ₖ r') :=
  ⟨h.not_below.kronecker h'.not_below, by
    rw [Matrix.trace_kronecker, h.trace_one, h'.trace_one, one_mul]⟩

omit [DecidableEq n] in
theorem Density.mix {r r' : Matrix n n ℂ} (h : Density r) (h' : Density r') {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) : Density (c • r + (1 - c) • r') := by
  refine ⟨(h.not_below.smul h0).add (h'.not_below.smul (sub_nonneg.mpr h1)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h.trace_one, h'.trace_one,
    ← add_smul, add_sub_cancel, one_smul]

theorem Density.turn {R : Matrix (n × n) (n × n) ℂ} (h : Density R) :
    Density (halfSwap n * R * (halfSwap n)ᴴ) := by
  refine ⟨h.not_below.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_mul_cycle, halfSwap_unitary', Matrix.one_mul, h.trace_one]

/-- If the trace with each matrix of a full list is nought, the matrix is nought. -/
theorem eq_zero_of_list (hE : FullList E) {r : Matrix n n ℂ}
    (h : ∀ i, (r * withOne E i).trace = 0) : r = 0 := by
  have h0 : (Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ r) = 0 := by
    refine (Module.Basis.mk hE.apart hE.enough).ext fun i => ?_
    rw [Module.Basis.mk_apply]
    exact h i
  ext i j
  have h1 : (r * Matrix.single j i 1).trace = 0 := LinearMap.congr_fun h0 (Matrix.single j i 1)
  rw [Matrix.trace_mul_single] at h1
  simpa using h1

/-- If the trace with each product of two matrices of a full list is nought, the matrix of pairs is
nought. -/
theorem eq_zero_of_products (hE : FullList E) {R : Matrix (n × n) (n × n) ℂ}
    (h : ∀ i j, (R * (withOne E i ⊗ₖ withOne E j)).trace = 0) : R = 0 := by
  let B := Module.Basis.mk hE.apart hE.enough
  have hB : ∀ i, B i = withOne E i := fun i => by simp [B]
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ :=
    (Matrix.kroneckerBilinear (R := ℂ)).compr₂
      ((Matrix.traceLinearMap (n × n) ℂ ℂ).comp (LinearMap.mulLeft ℂ R))
  have hφ : ∀ A C, φ A C = (R * (A ⊗ₖ C)).trace := fun A C => rfl
  have h0 : φ = 0 := by
    refine LinearMap.ext_basis B B fun i j => ?_
    rw [hφ, hB, hB, h]
    rfl
  ext ⟨i, j⟩ ⟨k, l⟩
  have h1 : φ (Matrix.single k i 1) (Matrix.single l j 1) = 0 := by rw [h0]; rfl
  rw [hφ, Matrix.single_kronecker_single, Matrix.trace_mul_single] at h1
  simpa using h1

/-- **The chances of one thing tell its density matrix**, if the list of questions is full. -/
theorem chances_injective (hE : FullList E) {r r' : Matrix n n ℂ} (hr : Density r)
    (hr' : Density r') (h : chances E r = chances E r') : r = r' := by
  refine sub_eq_zero.mp (eq_zero_of_list hE ?_)
  rintro (_ | q)
  · simp only [withOne]
    rw [Matrix.mul_one, Matrix.trace_sub, hr.trace_one, hr'.trace_one, sub_self]
  · simp only [withOne]
    have e1 : ((r * E q).trace.re : ℂ) = (r * E q).trace :=
      ofReal_trace_mul hr.not_below.isHermitian (hE.not_below q true).isHermitian
    have e2 : ((r' * E q).trace.re : ℂ) = (r' * E q).trace :=
      ofReal_trace_mul hr'.not_below.isHermitian (hE.not_below q true).isHermitian
    have h1 : (r * E q).trace.re = (r' * E q).trace.re := congrFun (congrFun h q) true
    rw [Matrix.sub_mul, Matrix.trace_sub, ← e1, ← e2, h1, sub_self]

/-- **The chances of the pairs of answers tell the density matrix of the pair**, if the list of
questions is full. -/
theorem table_injective (hE : FullList E) {R R' : Matrix (n × n) (n × n) ℂ} (hR : Density R)
    (hR' : Density R') (h : table E R = table E R') : R = R' := by
  have key : ∀ p a q b, ((R - R') * (answer E p a ⊗ₖ answer E q b)).trace = 0 := by
    intro p a q b
    have hK : (answer E p a ⊗ₖ answer E q b).IsHermitian :=
      ((hE.not_below p a).kronecker (hE.not_below q b)).isHermitian
    have h1 := congrFun (congrFun (congrFun (congrFun h p) a) q) b
    rw [Matrix.sub_mul, Matrix.trace_sub, ← ofReal_trace_mul hR.not_below.isHermitian hK,
      ← ofReal_trace_mul hR'.not_below.isHermitian hK]
    simp only [table] at h1
    rw [h1, sub_self]
  refine sub_eq_zero.mp (eq_zero_of_products hE ?_)
  rintro (_ | p) (_ | q)
  · simp only [withOne]
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.trace_sub, hR.trace_one, hR'.trace_one,
      sub_self]
  · have e : withOne E none ⊗ₖ withOne E (some q) =
        answer E q true ⊗ₖ answer E q true + answer E q false ⊗ₖ answer E q true := by
      rw [← Matrix.add_kronecker, answer_sum]
      rfl
    rw [e, Matrix.mul_add, Matrix.trace_add, key, key, add_zero]
  · have e : withOne E (some p) ⊗ₖ withOne E none =
        answer E p true ⊗ₖ answer E p true + answer E p true ⊗ₖ answer E p false := by
      rw [← Matrix.kronecker_add, answer_sum]
      rfl
    rw [e, Matrix.mul_add, Matrix.trace_add, key, key, add_zero]
  · exact key p true q true

/-- **What a step does:** the density matrix of the pair is turned by half the trade. -/
theorem step_table (hE : FullList E) {R : Matrix (n × n) (n × n) ℂ} (hR : Density R) :
    (quantum E).step (table E R) = table E (halfSwap n * R * (halfSwap n)ᴴ) := by
  have h : ∃ R', Density R' ∧ table E R' = table E R := ⟨R, hR, rfl⟩
  have h' := Classical.epsilon_spec h
  have h'' := table_injective hE h'.1 hR h'.2
  simp only [quantum]
  rw [h'']

end Tables

/-! ## The demands -/

section Demands

variable [Fintype n] [DecidableEq n] {E : Q → Matrix n n ℂ}

theorem chances_toss (E : Q → Matrix n n ℂ) (r r' : Matrix n n ℂ) (c : ℝ) :
    chances E (c • r + (1 - c) • r') = tossOne c (chances E r) (chances E r') := by
  funext q a
  simp only [chances, tossOne, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

theorem table_toss (E : Q → Matrix n n ℂ) (R R' : Matrix (n × n) (n × n) ℂ) (c : ℝ) :
    table E (c • R + (1 - c) • R') = toss c (table E R) (table E R') := by
  funext p a q b
  simp only [table, toss, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

theorem table_one (E : Q → Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) (p : Q) (a : Bool)
    (q : Q) : table E R p a q true + table E R p a q false =
      (R * (answer E p a ⊗ₖ (1 : Matrix n n ℂ))).trace.re := by
  rw [← answer_sum E q, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  rfl

theorem table_other (E : Q → Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) (p : Q) (q : Q)
    (b : Bool) : table E R p true q b + table E R p false q b =
      (R * ((1 : Matrix n n ℂ) ⊗ₖ answer E q b)).trace.re := by
  rw [← answer_sum E p, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  rfl

theorem chances_of_one (hE : FullList E) {r : Matrix n n ℂ} (hr : Density r) :
    ChancesOfOne (chances E r) where
  not_below q a := (Complex.nonneg_iff.mp (trace_mul_nonneg hr.not_below (hE.not_below q a))).1
  add_up q := by
    simp only [chances]
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, answer_sum, Matrix.mul_one,
      hr.trace_one, Complex.one_re]

theorem chances_of_two (hE : FullList E) {R : Matrix (n × n) (n × n) ℂ} (hR : Density R) :
    ChancesOfTwo (table E R) where
  not_below p a q b := (Complex.nonneg_iff.mp (trace_mul_nonneg hR.not_below
    ((hE.not_below p a).kronecker (hE.not_below q b)))).1
  add_up p q := by
    have h1 := table_one E R p true q
    have h2 := table_one E R p false q
    have h3 : (R * (answer E p true ⊗ₖ (1 : Matrix n n ℂ))).trace.re +
        (R * (answer E p false ⊗ₖ (1 : Matrix n n ℂ))).trace.re = 1 := by
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.add_kronecker,
        answer_sum, Matrix.one_kronecker_one, Matrix.mul_one, hR.trace_one, Complex.one_re]
    linarith
  one_by_itself p a q r := by rw [table_one, table_one]
  other_by_itself q b p r := by rw [table_other, table_other]

/-- For each question of a full list there is a direction in which only the answer to it changes. -/
theorem exists_direction (hE : FullList E) (q : Q) :
    ∃ D : Matrix n n ℂ, D.IsHermitian ∧ D.trace = 0 ∧ (D * E q).trace = 2 ∧
      ∀ p, p ≠ q → (D * E p).trace = 0 := by
  classical
  let B := Module.Basis.mk hE.apart hE.enough
  have hB : ∀ i, B i = withOne E i := fun i => by simp [B]
  let f : Matrix n n ℂ →ₗ[ℂ] ℂ := B.coord (some q)
  have hf : ∀ i, f (withOne E i) = if i = some q then 1 else 0 := by
    intro i
    rw [← hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let D₀ : Matrix n n ℂ := Matrix.of fun i j => f (Matrix.single j i 1)
  have h0 : ∀ X, (D₀ * X).trace = f X := by
    intro X
    conv_rhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h1 : ∀ X : Matrix n n ℂ, X.IsHermitian →
      ((D₀ + D₀ᴴ) * X).trace = f X + star (f X) := by
    intro X hX
    rw [Matrix.add_mul, Matrix.trace_add, h0]
    congr 1
    rw [← h0 X, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq,
      Matrix.trace_mul_comm]
  have hherm : ∀ p, (E p).IsHermitian := fun p => (hE.not_below p true).isHermitian
  have h2 : (D₀ + D₀ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  refine ⟨D₀ + D₀ᴴ, h2, ?_, ?_, ?_⟩
  · have h2 := h1 1 Matrix.isHermitian_one
    have h3 : f 1 = 0 := (hf none).trans (by simp)
    rwa [Matrix.mul_one, h3, star_zero, add_zero] at h2
  · have h3 : f (E q) = 1 := (hf (some q)).trans (by simp)
    rw [h1 _ (hherm q), h3, star_one]
    norm_num
  · intro p hp
    have h3 : f (E p) = 0 := (hf (some p)).trans (by simp [hp])
    rw [h1 _ (hherm p), h3, star_zero, add_zero]

/-- To each question of a full list there are two density matrices that differ in the answer to this
question alone. -/
theorem differ_in_one (hE : FullList E) (q : Q) :
    ∃ r r' : Matrix n n ℂ, Density r ∧ Density r' ∧ chances E r q ≠ chances E r' q ∧
      ∀ p, p ≠ q → chances E r p = chances E r' p := by
  obtain ⟨D, hD, h0, hq, hp⟩ := exists_direction hE q
  obtain ⟨c, hc, h1, -⟩ := exists_bound hD
  have hn := hE.nonempty
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have d1 : Density ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) := by
    refine ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hN.ne')
  have d2 : Density ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) +
      (Fintype.card n * c : ℝ)⁻¹ • D) := by
    refine ⟨?_, ?_⟩
    · have h2 := h1.smul (a := (Fintype.card n * c : ℝ)⁻¹) (by positivity)
      convert h2 using 1
      rw [smul_add, smul_smul]
      congr 2
      field_simp
    · rw [Matrix.trace_add, d1.trace_one, Matrix.trace_smul, h0, smul_zero, add_zero]
  have hd : ∀ p a, chances E ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) +
      (Fintype.card n * c : ℝ)⁻¹ • D) p a =
        chances E ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) p a +
          (Fintype.card n * c : ℝ)⁻¹ * (D * answer E p a).trace.re := by
    intro p a
    simp only [chances, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
  refine ⟨_, _, d1, d2, ?_, ?_⟩
  · intro h
    have h2 := congrFun h true
    rw [hd] at h2
    have h3 : (D * answer E q true).trace.re = 2 := by
      simp only [answer]
      rw [hq]
      rfl
    rw [h3] at h2
    have h4 : 0 < (Fintype.card n * c : ℝ)⁻¹ * 2 := by positivity
    linarith
  · intro p hpq
    funext a
    have h3 : (D * answer E p a).trace = 0 := by
      cases a
      · simp only [answer]
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, h0, hp p hpq, sub_zero]
      · exact hp p hpq
    rw [hd, h3, Complex.zero_re, mul_zero, add_zero]

/-- Two, each on its own, are in the product of the two density matrices. -/
theorem on_their_own (hE : FullList E) {r r' : Matrix n n ℂ} (hr : Density r) (hr' : Density r') :
    onTheirOwn (chances E r) (chances E r') = table E (r ⊗ₖ r') := by
  funext p a q b
  have h1 := ofReal_trace_mul hr.not_below.isHermitian (hE.not_below p a).isHermitian
  have h2 := ofReal_trace_mul hr'.not_below.isHermitian (hE.not_below q b).isHermitian
  simp only [onTheirOwn, chances, table]
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← h1, ← h2, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]

/-- What is left for the one, once the other has given the answer that has the matrix `F`. -/
def rest (R : Matrix (n × n) (n × n) ℂ) (F : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑ k, ∑ l, R (i, k) (j, l) * F l k

omit [DecidableEq n] in
theorem trace_rest_mul (R : Matrix (n × n) (n × n) ℂ) (F A : Matrix n n ℂ) :
    (rest R F * A).trace = (R * (A ⊗ₖ F)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, rest,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq n] in
/-- What is left is not below nought. -/
theorem rest_posSemidef {R : Matrix (n × n) (n × n) ℂ} {F : Matrix n n ℂ} (hR : R.PosSemidef)
    (hF : F.PosSemidef) : (rest R F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have h := trace_mul_nonneg hR ((Matrix.posSemidef_vecMulVec_self_star x).kronecker hF)
  rwa [← trace_rest_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h

/-- **After any answer the one is still a thing**, not only after the answers of the list. Let two
things be in a density matrix of pairs, and let the other give an answer that has any matrix not
below nought and a chance that is not nought. Then the one is left in a density matrix, and how
likely an answer of the one is then, is the chance of the two answers together over the chance of
the one that was given. -/
theorem after_any_answer {R : Matrix (n × n) (n × n) ℂ} (hR : Density R) {F : Matrix n n ℂ}
    (hF : F.PosSemidef) (h : (R * ((1 : Matrix n n ℂ) ⊗ₖ F)).trace ≠ 0) :
    ∃ r, Density r ∧ ∀ A, (r * A).trace =
      (R * (A ⊗ₖ F)).trace / (R * ((1 : Matrix n n ℂ) ⊗ₖ F)).trace := by
  have hs : (rest R F).trace = (R * ((1 : Matrix n n ℂ) ⊗ₖ F)).trace := by
    rw [← trace_rest_mul, Matrix.mul_one]
  rw [← hs] at h ⊢
  refine ⟨_, density_of (rest_posSemidef hR.not_below hF) h, fun A => ?_⟩
  rw [Matrix.smul_mul, Matrix.trace_smul, trace_rest_mul, smul_eq_mul, div_eq_inv_mul]

theorem still_a_thing (hE : FullList E) {R : Matrix (n × n) (n × n) ℂ} (hR : Density R) (q : Q)
    (b : Bool) (h : otherSays (table E R) q b ≠ 0) :
    ∃ r, Density r ∧ chances E r = onceHeard (table E R) q b := by
  have hs : otherSays (table E R) q b =
      (R * ((1 : Matrix n n ℂ) ⊗ₖ answer E q b)).trace.re := by
    rw [otherSays, table_other]
  have hre := ofReal_trace_mul hR.not_below.isHermitian
    ((Matrix.PosSemidef.one (n := n) (R := ℂ)).kronecker (hE.not_below q b)).isHermitian
  have h0 : (R * ((1 : Matrix n n ℂ) ⊗ₖ answer E q b)).trace ≠ 0 := by
    intro h1
    rw [hs, h1] at h
    exact h rfl
  obtain ⟨r, hr, h1⟩ := after_any_answer hR (hE.not_below q b) h0
  refine ⟨r, hr, ?_⟩
  funext p a
  simp only [chances, onceHeard]
  rw [hs, h1, ← hre, Complex.div_ofReal_re, Complex.ofReal_re]
  rfl

theorem table_swap (E : Q → Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) :
    table E (swap n * R * swap n) = trade (table E R) := by
  funext p a q b
  simp only [table, trade]
  rw [← swap_kronecker (answer E p a) (answer E q b), Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Quantum things with any number of levels, asked any full list of questions, and half a trade,
meet all the demands but the last.** -/
theorem quantum_meets (hE : FullList E) : ∀ i, i ≠ 8 → Demand (quantum E) i := by
  intro i hi
  fin_cases i
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact chances_of_one hE hr
    · rintro _ ⟨R, hR, rfl⟩
      exact chances_of_two hE hR
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ c h0 h1
      exact ⟨_, hr.mix hr' h0 h1, chances_toss E r r' c⟩
    · rintro _ ⟨R, hR, rfl⟩ _ ⟨R', hR', rfl⟩ c h0 h1
      refine ⟨⟨_, hR.mix hR' h0 h1, table_toss E R R' c⟩, ?_⟩
      rw [← table_toss, step_table hE (hR.mix hR' h0 h1), step_table hE hR, step_table hE hR',
        ← table_toss]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · intro q
    obtain ⟨r, r', hr, hr', h1, h2⟩ := differ_in_one hE q
    exact ⟨_, ⟨r, hr, rfl⟩, _, ⟨r', hr', rfl⟩, h1, h2⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
    exact ⟨_, hr.kronecker hr', (on_their_own hE hr hr').symm⟩
  · rintro _ ⟨R, hR, rfl⟩ q b h
    obtain ⟨r, hr, h'⟩ := still_a_thing hE hR q b h
    exact ⟨r, hr, h'⟩
  · rintro _ ⟨R, hR, rfl⟩
    rw [step_table hE hR]
    exact ⟨_, hR.turn, rfl⟩
  · rintro _ ⟨R, hR, rfl⟩
    rw [step_table hE hR, step_table hE hR.turn, ← table_swap]
    congr 1
    have h : (halfSwap n)ᴴ * (halfSwap n)ᴴ = swap n := by
      rw [← Matrix.conjTranspose_mul, halfSwap_mul_halfSwap, swap_conj]
    calc halfSwap n * (halfSwap n * R * (halfSwap n)ᴴ) * (halfSwap n)ᴴ
        = (halfSwap n * halfSwap n) * R * ((halfSwap n)ᴴ * (halfSwap n)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = swap n * R * swap n := by rw [halfSwap_mul_halfSwap, h]
  · rintro _ ⟨r, hr, rfl⟩
    rw [on_their_own hE hr hr, step_table hE (hr.kronecker hr), halfSwap_alike]
  · exact absurd rfl hi

end Demands

end Levels

/-! ## What is claimed -/

/-- **Each number of levels.** For each whole number from two on there is a world that has one
question less than this number times itself and meets all the demands but the last, that yes and no
are only names. -/
theorem each_number_of_levels (N : ℕ) (hN : 2 ≤ N) :
    ∃ W : World (Fin (N ^ 2 - 1)), ∀ i, i ≠ 8 → Demand W i := by
  obtain ⟨E, hE, -⟩ := Levels.exists_fullList N (by omega)
  exact ⟨Levels.quantum E, Levels.quantum_meets hE⟩

/-- **Without the names of yes and no.** There is a world with finitely many questions, one at
least, that meets all the demands but the last, that yes and no are only names, and in which it is
not so that there are three questions and the things are quantum bits half traded. (The one shown
here has eight questions.) -/
theorem without_names :
    ∃ (n : ℕ) (W : World (Fin (n + 1))),
      (∀ j, j ≠ 8 → Demand W j) ∧ ¬(n + 1 = 3 ∧ QuantumBitsHalfTraded W) := by
  obtain ⟨W, hW⟩ := each_number_of_levels 3 (by norm_num)
  exact ⟨7, W, hW, fun h => absurd h.1 (by norm_num)⟩

namespace Levels

open Matrix
open scoped Kronecker ComplexOrder

variable {Q n : Type*}

/-! ## When yes and no are only names -/

section Names

variable [Fintype n] [DecidableEq n] {E : Q → Matrix n n ℂ}

/-- No density matrix is above the matrix one. -/
theorem Density.one_sub {r : Matrix n n ℂ} (hr : Density r) : (1 - r).PosSemidef := by
  have hH := hr.not_below.isHermitian
  open scoped MatrixOrder in
  have h : r ≤ algebraMap ℝ (Matrix n n ℂ) 1 := by
    refine le_algebraMap_of_spectrum_le ?_ hH.isSelfAdjoint
    rw [hH.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    have h1 : ∑ j, hH.eigenvalues j = 1 := by
      have h2 := hH.trace_eq_sum_eigenvalues
      rw [hr.trace_one] at h2
      have h3 := congrArg Complex.re h2
      rw [Complex.re_sum] at h3
      simpa using h3.symm
    rw [← h1]
    exact Finset.single_le_sum (fun j _ => hr.not_below.eigenvalues_nonneg j) (Finset.mem_univ i)
  rwa [map_one] at h

/-- If yes and no are only names, there is one matrix with the trace two that is above the matrix
one and in which each question has the trace one: a density matrix and its partner add up to it. -/
theorem names_need (hE : FullList E) (h : Demand (quantum E) 8) :
    ∃ M : Matrix n n ℂ, M.trace = 2 ∧ (∀ q, (M * E q).trace = 1) ∧ (M - 1).PosSemidef := by
  have partner : ∀ r : Matrix n n ℂ, Density r → ∃ r', Density r' ∧ (r + r').trace = 2 ∧
      ∀ q, ((r + r') * E q).trace = 1 := by
    intro r hr
    obtain ⟨r', hr', h'⟩ := h _ ⟨r, hr, rfl⟩
    refine ⟨r', hr', ?_, fun q => ?_⟩
    · rw [Matrix.trace_add, hr.trace_one, hr'.trace_one]
      norm_num
    · have h2 : chances E r' q true = chances E r q false := congrFun (congrFun h' q) true
      have h3 := (chances_of_one hE hr).add_up q
      have h1 : (r' * E q).trace.re = 1 - (r * E q).trace.re := by
        change chances E r' q true = 1 - chances E r q true
        linarith
      have e1 : ((r * E q).trace.re : ℂ) = (r * E q).trace :=
        ofReal_trace_mul hr.not_below.isHermitian (hE.not_below q true).isHermitian
      have e2 : ((r' * E q).trace.re : ℂ) = (r' * E q).trace :=
        ofReal_trace_mul hr'.not_below.isHermitian (hE.not_below q true).isHermitian
      rw [Matrix.add_mul, Matrix.trace_add, ← e1, ← e2, h1]
      push_cast
      ring
  obtain ⟨i₀⟩ := hE.nonempty
  have hr₀ : Density (Matrix.single i₀ i₀ (1 : ℂ)) := by
    refine ⟨?_, by simp⟩
    rw [← Matrix.diagonal_single]
    refine Matrix.PosSemidef.diagonal fun i => ?_
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi]
  obtain ⟨r₀', hr₀', ht, hq⟩ := partner _ hr₀
  refine ⟨_, ht, hq, ?_⟩
  set M := Matrix.single i₀ i₀ (1 : ℂ) + r₀' with hM
  have above : ∀ r, Density r → (M - r).PosSemidef := by
    intro r hr
    obtain ⟨r', hr', ht', hq'⟩ := partner r hr
    have e : M = r + r' := by
      refine sub_eq_zero.mp (eq_zero_of_list hE ?_)
      rintro (_ | q)
      · simp only [withOne]
        rw [Matrix.mul_one, Matrix.trace_sub, ht, ht', sub_self]
      · simp only [withOne]
        rw [Matrix.sub_mul, Matrix.trace_sub, hq, hq', sub_self]
    rw [e, add_sub_cancel_left]
    exact hr'.not_below
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hs : 0 < star x ⬝ᵥ x := by
    simpa using (Matrix.PosDef.one (n := n) (R := ℂ)).dotProduct_mulVec_pos hx
  have hs' := Complex.pos_iff.mp hs
  have hsr : ((star x ⬝ᵥ x).re : ℂ) = star x ⬝ᵥ x := Complex.ext (by simp) (by simp [hs'.2])
  have hsi : (((star x ⬝ᵥ x).re⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ x) = 1 := by
    rw [Complex.ofReal_inv, hsr, inv_mul_cancel₀ hs.ne']
  have hd : Density ((star x ⬝ᵥ x).re⁻¹ • Matrix.vecMulVec x (star x)) := by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star x).smul (inv_nonneg.mpr hs'.1.le), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm x (star x),
      Complex.real_smul, hsi]
  have h1 := (above _ hd).dotProduct_mulVec_nonneg x
  have h2 : star x ⬝ᵥ ((M - (star x ⬝ᵥ x).re⁻¹ • Matrix.vecMulVec x (star x)) *ᵥ x) =
      star x ⬝ᵥ ((M - 1) *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
      Complex.real_smul]
    congr 1
    rw [op_smul_eq_mul, ← mul_assoc, hsi, one_mul]
  rwa [h2] at h1

/-- **When yes and no are only names.** Take quantum things with two levels or more, asked a full
list of questions, and half a trade. The last demand, that yes and no are only names, is met if and
only if there are two levels and the matrix of each question has the trace one, that is, if yes and
no share each question evenly. -/
theorem names_iff (hE : FullList E) (hn : 2 ≤ Fintype.card n) :
    Demand (quantum E) 8 ↔ Fintype.card n = 2 ∧ ∀ q, (E q).trace = 1 := by
  constructor
  · intro h
    obtain ⟨M, ht, hq, hM⟩ := names_need hE h
    have h0 := hM.trace_nonneg
    have h1 : (M - 1).trace = ((2 - Fintype.card n : ℝ) : ℂ) := by
      rw [Matrix.trace_sub, ht, Matrix.trace_one]
      push_cast
      rfl
    have hc : Fintype.card n = 2 := by
      rw [h1] at h0
      have h2 : (0 : ℝ) ≤ 2 - Fintype.card n := by exact_mod_cast h0
      have h3 : (Fintype.card n : ℝ) ≤ 2 := by linarith
      have h4 : Fintype.card n ≤ 2 := by exact_mod_cast h3
      omega
    refine ⟨hc, fun q => ?_⟩
    have h2 : (M - 1).trace = 0 := by
      rw [h1, hc]
      norm_num
    have h3 : M = 1 := sub_eq_zero.mp (hM.trace_eq_zero_iff.mp h2)
    have h4 := hq q
    rwa [h3, Matrix.one_mul] at h4
  · rintro ⟨hc, hq⟩
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨1 - r, ⟨hr.one_sub, ?_⟩, ?_⟩
    · rw [Matrix.trace_sub, Matrix.trace_one, hr.trace_one, hc]
      norm_num
    · have h1 : ∀ q a, (answer E q a).trace = 1 := by
        intro q a
        cases a
        · simp only [answer]
          rw [Matrix.trace_sub, Matrix.trace_one, hq q, hc]
          norm_num
        · exact hq q
      have h2 := chances_of_one hE hr
      funext q a
      have h3 : chances E (1 - r) q a = 1 - chances E r q a := by
        simp only [chances]
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, h1, Complex.sub_re, Complex.one_re]
      rw [h3, otherNames]
      have h4 := h2.add_up q
      cases a
      · simp only [Bool.not_false]
        linarith
      · simp only [Bool.not_true]
        linarith

/-- **All nine demands with two levels.** There is a world with three questions that meets all nine
demands. (This is claim C. The things are quantum things with two levels, and the questions are
even.) -/
theorem two_levels : ∃ W : World (Fin 3), ∀ i, Demand W i := by
  obtain ⟨E, hE, ht⟩ := exists_fullList 2 (by norm_num)
  refine ⟨quantum E, fun i => ?_⟩
  by_cases hi : i = 8
  · subst hi
    refine (names_iff hE (by simp)).mpr ⟨by simp, fun q => ?_⟩
    rw [ht]
    norm_num
  · exact quantum_meets hE i hi

/-- **Only the last demand fails.** For each whole number from two on there is a world that has one
question less than this number times itself, that meets each demand but the last, and that does not
meet the last. -/
theorem only_the_names_fail (N : ℕ) (hN : 2 ≤ N) :
    ∃ W : World (Fin (N ^ 2 - 1)), ∀ i, Demand W i ↔ i ≠ 8 := by
  obtain ⟨E, hE, ht⟩ := exists_fullList N (by omega)
  refine ⟨quantum fun q => (1 / 2 : ℂ) • E q, fun i => ⟨?_, quantum_meets hE.halve i⟩⟩
  rintro h rfl
  obtain ⟨hc, hq⟩ := (names_iff hE.halve (by simpa using hN)).mp h
  have hN2 : N = 2 := by simpa using hc
  subst hN2
  have h1 := hq (⟨0, by norm_num⟩ : Fin (2 ^ 2 - 1))
  rw [Matrix.trace_smul, ht] at h1
  norm_num at h1

/-- **With three questions, too, the last demand is needed.** There is a world with three questions
that meets all the demands but the last, that yes and no are only names, and in which it is not so
that the things are quantum bits half traded as claim B has it. (In the one shown here they are
quantum things with two levels all the same. But yes and no share no question evenly, and claim B
puts even chances in the middle of the ball.) -/
theorem with_three_questions_too :
    ∃ W : World (Fin 3), (∀ j, j ≠ 8 → Demand W j) ∧ ¬QuantumBitsHalfTraded W := by
  obtain ⟨E, hE, -⟩ := exists_fullList 2 (by norm_num)
  refine ⟨quantum fun q => (1 / 2 : ℂ) • E q, quantum_meets hE.halve, ?_⟩
  rintro ⟨g, hball, -⟩
  -- yes is never likelier than no
  have hle : ∀ x ∈ (quantum fun q => (1 / 2 : ℂ) • E q).one, ∀ q, leaning x q ≤ 0 := by
    rintro _ ⟨r, hr, rfl⟩ q
    have h1 := (chances_of_one hE hr).add_up q
    have h2 := (chances_of_one hE hr).not_below q false
    have h3 := (chances_of_one hE.halve hr).add_up q
    have h4 : chances (fun q => (1 / 2 : ℂ) • E q) r q true = 1 / 2 * chances E r q true := by
      simp only [chances, answer]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [e, Complex.re_ofReal_mul]
    simp only [leaning]
    linarith
  have hcl : IsClosed {v : Fin 3 → ℝ | ∀ q, g.symm v q ≤ 0} := by
    have hg : Continuous g.symm := LinearMap.continuous_of_finiteDimensional g.symm.toLinearMap
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_le ((continuous_apply q).comp hg) continuous_const
  have hsub : {v : Fin 3 → ℝ | ∑ i, v i ^ 2 ≤ 1} ⊆ {v | ∀ q, g.symm v q ≤ 0} := by
    rw [← hball]
    refine closure_minimal ?_ hcl
    rintro _ ⟨x, hx, rfl⟩ q
    simpa using hle x hx q
  -- but the ball holds with each place the one across
  have h1 : (Pi.single 0 1 : Fin 3 → ℝ) ∈ {v : Fin 3 → ℝ | ∑ i, v i ^ 2 ≤ 1} := by
    change ∑ i, (Pi.single 0 1 : Fin 3 → ℝ) i ^ 2 ≤ 1
    simp [Fin.sum_univ_three]
  have h2 : (-Pi.single 0 1 : Fin 3 → ℝ) ∈ {v : Fin 3 → ℝ | ∑ i, v i ^ 2 ≤ 1} := by
    change ∑ i, (-Pi.single 0 1 : Fin 3 → ℝ) i ^ 2 ≤ 1
    simp [Fin.sum_univ_three]
  have h3 : g.symm (Pi.single 0 1) = 0 := by
    funext q
    have a1 := hsub h1 q
    have a2 := hsub h2 q
    rw [map_neg, Pi.neg_apply] at a2
    exact le_antisymm a1 (neg_nonpos.mp a2)
  have h4 : (Pi.single 0 1 : Fin 3 → ℝ) = 0 := by
    rw [← g.apply_symm_apply (Pi.single 0 1), h3, map_zero]
  have h5 := congrFun h4 0
  simp at h5

/-- **Two levels or more is not needed.** For each whole number there is a world as in
`each_number_of_levels`. (With nought or one there is no question, and next to nothing to show.) -/
theorem any_number (N : ℕ) : ∃ W : World (Fin (N ^ 2 - 1)), ∀ i, i ≠ 8 → Demand W i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨E, hE, -⟩ := exists_fullList 1 le_rfl
    exact ⟨quantum E, quantum_meets hE⟩
  · obtain ⟨E, hE, -⟩ := exists_fullList N hN
    exact ⟨quantum E, quantum_meets hE⟩

end Names

/-! ## The step undone -/

/-- The same world with the step undone: a step, and then the trade. -/
def undone (W : World Q) : World Q where
  one := W.one
  two := W.two
  step := fun s => trade (W.step s)

/-- **It is the step undone.** If in a world a step leads from pairs to pairs and two steps are the
trade, then for each way in which the two can be, a step and then the step undone change nothing,
nor do the step undone and then a step. -/
theorem undone_step (W : World Q) (d5 : Demand W 5) (d6 : Demand W 6) :
    ∀ s ∈ W.two, (undone W).step (W.step s) = s ∧ W.step ((undone W).step s) = s := by
  intro s hs
  have h : trade (W.step s) = W.step (W.step (W.step s)) := (d6 _ (d5 s hs)).symm
  constructor
  · change trade (W.step (W.step s)) = s
    rw [d6 s hs]
    rfl
  · change W.step (trade (W.step s)) = s
    rw [h, d6 _ (d5 _ (d5 s hs)), d6 s hs]
    rfl

/-- **The step undone will do as well.** If in a world a step leads from pairs to pairs and two
steps are the trade, then the world with the step undone meets each demand that the world meets. -/
theorem undone_meets (W : World Q) (d5 : Demand W 5) (d6 : Demand W 6) (i : Fin 9)
    (h : Demand W i) : Demand (undone W) i := by
  have h3 : ∀ s ∈ W.two, trade (W.step s) = W.step (W.step (W.step s)) :=
    fun s hs => (d6 _ (d5 s hs)).symm
  fin_cases i
  · exact h
  · refine ⟨h.1, fun s hs t ht c h0 h1 => ⟨(h.2 s hs t ht c h0 h1).1, ?_⟩⟩
    change trade (W.step (toss c s t)) = toss c (trade (W.step s)) (trade (W.step t))
    rw [(h.2 s hs t ht c h0 h1).2]
    rfl
  · exact h
  · exact h
  · exact h
  · intro s hs
    change trade (W.step s) ∈ W.two
    rw [h3 s hs]
    exact d5 _ (d5 _ (d5 s hs))
  · intro s hs
    have hs' := d5 s hs
    change trade (W.step (trade (W.step s))) = trade s
    rw [h3 s hs, d6 _ (d5 _ hs'), d6 s hs]
    rfl
  · intro x hx
    change trade (W.step (onTheirOwn x x)) = onTheirOwn x x
    rw [h x hx]
    funext p a q b
    exact mul_comm _ _
  · exact h

/-- **The step undone is another step.** In a world that has at least one question and meets the
demands 0, 2, 3, 5 and 6 - chance, questions, each whatever the other, a step, two steps are the
trade - there is a way in which the two can be that the step and the step undone do not take to the
same. -/
theorem undone_differs [Nonempty Q] (W : World Q) (d0 : Demand W 0) (d2 : Demand W 2)
    (d3 : Demand W 3) (d5 : Demand W 5) (d6 : Demand W 6) :
    ∃ s ∈ W.two, (undone W).step s ≠ W.step s := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, y, hy, hxy, -⟩ := d2 q
  by_contra h
  push Not at h
  have hs := d3 x hx y hy
  have h1 := h _ (d5 _ hs)
  rw [(undone_step W d5 d6 _ hs).1, d6 _ hs] at h1
  refine hxy (funext fun a => ?_)
  have e : ∀ b, x q a * y q b = x q b * y q a := fun b =>
    congrFun (congrFun (congrFun (congrFun h1 q) a) q) b
  have hx1 := (d0.1 x hx).add_up q
  have hy1 := (d0.1 y hy).add_up q
  linear_combination e true + e false - x q a * hy1 + y q a * hx1

/-! ## One such step only

The way: a step that goes along with tosses is a linear map of the matrices of pairs. Take two
vectors that do not point the same way, and what can be made of the pair in the one order and of the
pair in the other. A step keeps this small part, since it leaves the sum of the two as it is, and
there it has to be a quarter turn, one way round or the other. The way round is the same for all
vectors: on a line from one vector to the next there is no room for both. -/

section Only

/-- All matrices are sums of multiples of density matrices. -/
theorem span_density {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    Submodule.span ℂ {r : Matrix m m ℂ | Density r} = ⊤ := by
  rw [eq_top_iff, ← span_evenOnes (n := m)]
  refine Submodule.span_le.mpr fun X hX => ?_
  by_cases h0 : X.trace = 0
  · rw [hX.1.trace_eq_zero_iff.mp h0]
    exact Submodule.zero_mem _
  · have h2 := Submodule.smul_mem _ X.trace
      (Submodule.subset_span (R := ℂ) (s := {r : Matrix m m ℂ | Density r}) (density_of hX.1 h0))
    rwa [smul_smul, mul_inv_cancel₀ h0, one_smul] at h2

/-- A map of the density matrices that goes along with tosses is linear: there is a linear map of
all matrices that does the same to each density matrix. -/
theorem exists_linear {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (F : Matrix m m ℂ → Matrix m m ℂ)
    (hF : ∀ R R', Density R → Density R' → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      F (c • R + (1 - c) • R') = c • F R + (1 - c) • F R') :
    ∃ Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ, ∀ R, Density R → Φ R = F R := by
  obtain ⟨b, hb, hspan, hind⟩ := exists_linearIndependent ℂ {R : Matrix m m ℂ | Density R}
  have hspan' : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : b → Matrix m m ℂ)) := by
    rw [Subtype.range_coe, hspan, span_density]
  let B := Module.Basis.mk hind hspan'
  have hBd : ∀ i : b, Density (i : Matrix m m ℂ) := fun i => hb i.2
  have hBi : ∀ i, B i = (i : Matrix m m ℂ) := fun i => by simp [B]
  have hfin : Finite b := Module.Finite.finite_basis B
  have := Fintype.ofFinite b
  refine ⟨B.constr ℂ fun i => F i, fun R hR => ?_⟩
  -- the numbers that tell `R` in the list `b` are real, and they add up to one
  have hsum : ∑ i, B.repr R i • (i : Matrix m m ℂ) = R := by
    have h := B.sum_repr R
    simpa only [hBi] using h
  have hreal : ∀ i, (((B.repr R i).re : ℝ) : ℂ) = B.repr R i := by
    have h : ∑ i, star (B.repr R i) • B i = R := by
      have h1 := congrArg Matrix.conjTranspose hsum
      rw [Matrix.conjTranspose_sum, hR.not_below.isHermitian.eq] at h1
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [Matrix.conjTranspose_smul, (hBd i).not_below.isHermitian.eq, hBi]
    intro i
    have h2 : B.repr R i = star (B.repr R i) := by
      conv_lhs => rw [← h]
      rw [Module.Basis.repr_sum_self]
    exact Complex.conj_eq_iff_re.mp h2.symm
  set r : b → ℝ := fun i => (B.repr R i).re with hr
  have hsum' : ∑ i, r i • (i : Matrix m m ℂ) = R := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← hreal i]
    rw [Complex.coe_smul]
  have hone : ∑ i, r i = 1 := by
    have h1 := congrArg Matrix.trace hsum'
    rw [Matrix.trace_sum, hR.trace_one] at h1
    have h2 : ∀ i : b, (r i • (i : Matrix m m ℂ)).trace = (r i : ℂ) := fun i => by
      rw [Matrix.trace_smul, (hBd i).trace_one, Complex.real_smul, mul_one]
    simp only [h2] at h1
    exact_mod_cast h1
  -- on mixtures of the list the map is as it has to be
  have hconv : Convex ℝ {z : Matrix m m ℂ × Matrix m m ℂ | Density z.1 ∧ z.2 = F z.1} := by
    rintro ⟨x, x'⟩ ⟨hx, hx'⟩ ⟨y, y'⟩ ⟨hy, hy'⟩ c d hc hd hcd
    have hd' : d = 1 - c := by linarith
    change x' = F x at hx'
    change y' = F y at hy'
    subst hd' hx' hy'
    exact ⟨hx.mix hy hc (by linarith), (hF _ _ hx hy c hc (by linarith)).symm⟩
  have hmix : ∀ w : b → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      Density (∑ i, w i • (i : Matrix m m ℂ)) ∧
        ∑ i, w i • F i = F (∑ i, w i • (i : Matrix m m ℂ)) := by
    intro w hw hw1
    have h := hconv.sum_mem (t := Finset.univ) (w := w)
      (z := fun i : b => ((i : Matrix m m ℂ), F i)) (fun i _ => hw i) hw1
      (fun i _ => ⟨hBd i, rfl⟩)
    have e : ∑ i, w i • ((i : Matrix m m ℂ), F i) =
        (∑ i, w i • (i : Matrix m m ℂ), ∑ i, w i • F i) := by
      rw [Prod.ext_iff]
      constructor
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [e] at h
    exact h
  -- a mixture of `R` with the middle of the list has weights that are not below nought
  have hne : Nonempty b := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hone
    exact zero_ne_one hone
  have hk : (0 : ℝ) < Fintype.card b := by exact_mod_cast Fintype.card_pos
  set k : ℝ := (Fintype.card b : ℝ) with hkdef
  set a : ℝ := ∑ i, |r i| with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hle : ∀ i, -a ≤ r i := fun i => by
    have h1 : |r i| ≤ a := Finset.single_le_sum (f := fun j => |r j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := neg_abs_le (r i)
    linarith
  set c : ℝ := (1 + k * a)⁻¹ with hc
  have hpos : 0 < 1 + k * a := by positivity
  have hc0 : 0 < c := inv_pos.mpr hpos
  have hc1 : c * (1 + k * a) = 1 := inv_mul_cancel₀ hpos.ne'
  have hcle : c ≤ 1 := by nlinarith [mul_nonneg hk.le ha0]
  have hw0 : ∑ _i : b, k⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
  obtain ⟨hd0, he0⟩ := hmix (fun _ => k⁻¹) (fun _ => (inv_pos.mpr hk).le) hw0
  obtain ⟨-, he1⟩ := hmix (fun i => c * r i + (1 - c) * k⁻¹) (fun i => by
      have h1 : -(c * a) ≤ c * r i := by nlinarith [hle i]
      have h2 : (1 - c) * k⁻¹ = c * a := by
        field_simp
        linarith
      linarith) (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hone, hw0]
      ring)
  have e1 : ∀ G : b → Matrix m m ℂ, ∑ i, (c * r i + (1 - c) * k⁻¹) • G i =
      c • ∑ i, r i • G i + (1 - c) • ∑ i, k⁻¹ • G i := by
    intro G
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]
  rw [e1, e1, hsum', hF _ _ hR hd0 c hc0.le hcle, he0] at he1
  have h1 := add_right_cancel he1
  have h2 : ∑ i, r i • F i = F R := by
    have h3 := congrArg (fun X => c⁻¹ • X) h1
    simpa only [smul_smul, inv_mul_cancel₀ hc0.ne', one_smul] using h3
  rw [← h2, Module.Basis.constr_apply_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.equivFun_apply, ← hreal i, Complex.coe_smul]

/-- What lies between nought and a multiple of `T * Tᴴ` is made of the columns of `T`, if these are
told apart by some `L`. -/
theorem squeeze {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {T : Matrix m k ℂ} {L : Matrix k m ℂ} (hL : L * T = 1) {A : Matrix m m ℂ} {c : ℝ}
    (hA : A.PosSemidef) (hA' : (c • (T * Tᴴ) - A).PosSemidef) :
    A = T * (L * A * Lᴴ) * Tᴴ := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix m m ℂ, G = 1 - Lᴴ * Tᴴ := ⟨_, rfl⟩
  have hTG : Tᴴ * G = 0 := by
    rw [hG, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hL,
      Matrix.conjTranspose_one, Matrix.one_mul, sub_self]
  have h1 := hA.conjTranspose_mul_mul_same G
  have h2 := hA'.conjTranspose_mul_mul_same G
  have h3 : Gᴴ * (c • (T * Tᴴ) - A) * G = -(Gᴴ * A * G) := by
    have h : Gᴴ * (T * Tᴴ) * G = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hTG, Matrix.mul_zero, Matrix.mul_zero]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h, smul_zero, zero_sub]
  rw [h3] at h2
  have h4 : (Gᴴ * A * G).trace = 0 := by
    refine le_antisymm ?_ h1.trace_nonneg
    have h := h2.trace_nonneg
    rw [Matrix.trace_neg] at h
    exact neg_nonneg.mp h
  have h5 := h1.trace_eq_zero_iff.mp h4
  open scoped MatrixOrder in
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose] at hD
  have h6 : D * G = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_mul, ← h5, hD]
    simp only [Matrix.mul_assoc]
  have h7 : A * G = 0 := by rw [hD, Matrix.mul_assoc, h6, Matrix.mul_zero]
  have h8 : A = A * (Lᴴ * Tᴴ) := by
    rw [hG, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h7
    exact h7
  have h9 : A = T * L * A := by
    have h := congrArg Matrix.conjTranspose h8
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq] at h
  calc A = T * L * A := h9
    _ = T * L * (A * (Lᴴ * Tᴴ)) := by rw [← h8]
    _ = T * (L * A * Lᴴ) * Tᴴ := by simp only [Matrix.mul_assoc]

/-- Two vectors together, in the one order and in the other, as two columns. -/
def cols (ψ φ : n → ℂ) : Matrix (n × n) (Fin 2) ℂ :=
  Matrix.of fun p k => if k = 0 then ψ p.1 * φ p.2 else φ p.1 * ψ p.2

/-- The matrix that trades the two columns. -/
def sX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- What sets the two columns apart, crossed over. -/
def sY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- What sets the two columns apart. -/
def sZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem swap_mul_cols [Fintype n] [DecidableEq n] (ψ φ : n → ℂ) :
    swap n * cols ψ φ = cols ψ φ * sX := by
  rw [swap_mul]
  ext p k
  fin_cases k <;> simp [cols, sX, Matrix.mul_apply, mul_comm]

theorem cols_conj_mul_swap [Fintype n] [DecidableEq n] (ψ φ : n → ℂ) :
    (cols ψ φ)ᴴ * swap n = sX * (cols ψ φ)ᴴ := by
  have h := congrArg Matrix.conjTranspose (swap_mul_cols ψ φ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, swap_conj] at h
  have h2 : sXᴴ = sX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sX]
  rwa [h2] at h

/-- If the two vectors do not point the same way, the two columns can be told apart. -/
theorem cols_left_inverse [Fintype n] [DecidableEq n] {ψ φ : n → ℂ} {i j : n}
    (h : ψ i * φ j ≠ φ i * ψ j) : ∃ L : Matrix (Fin 2) (n × n) ℂ, L * cols ψ φ = 1 := by
  have hd : ψ i * φ j - φ i * ψ j ≠ 0 := sub_ne_zero.mpr h
  set d := ψ i * φ j - φ i * ψ j with hddef
  let u : n → ℂ := fun k => (φ j * (if k = i then 1 else 0) - φ i * (if k = j then 1 else 0)) / d
  let v : n → ℂ := fun k => (ψ i * (if k = j then 1 else 0) - ψ j * (if k = i then 1 else 0)) / d
  have key : ∀ (i j : n) (a b : ℂ) (w : n → ℂ),
      ∑ k, (a * (if k = i then 1 else 0) - b * (if k = j then 1 else 0)) / d * w k =
        (a * w i - b * w j) / d := by
    intro i j a b w
    have e : ∀ k, (a * (if k = i then 1 else 0) - b * (if k = j then 1 else 0)) / d * w k =
        (if k = i then a * w k / d else 0) - (if k = j then b * w k / d else 0) := by
      intro k
      split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have huψ : ∑ k, u k * ψ k = 1 := by
    rw [key, div_eq_one_iff_eq hd, hddef]
    ring
  have huφ : ∑ k, u k * φ k = 0 := by
    rw [key]
    ring
  have hvφ : ∑ k, v k * φ k = 1 := by
    rw [key, div_eq_one_iff_eq hd, hddef]
    ring
  have hvψ : ∑ k, v k * ψ k = 0 := by
    rw [key]
    ring
  have hprod : ∀ a b a' b' : n → ℂ, ∑ p : n × n, a p.1 * b p.2 * (a' p.1 * b' p.2) =
      (∑ k, a k * a' k) * ∑ k, b k * b' k := by
    intro a b a' b'
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  refine ⟨Matrix.of fun k p => if k = 0 then u p.1 * v p.2 else v p.1 * u p.2, ?_⟩
  ext k l
  rw [Matrix.mul_apply]
  fin_cases k <;> fin_cases l
  · simpa [cols, huψ, hvφ] using hprod u v ψ φ
  · simpa [cols, huφ, hvψ] using hprod u v φ ψ
  · simpa [cols, huφ, hvψ] using hprod v u ψ φ
  · simpa [cols, huψ, hvφ] using hprod v u φ ψ

theorem sX_conj (C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (sX * C * sX) i j = C (1 - i) (1 - j) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [sX]

/-- A two by two matrix that does not go below less one, and that changes its sign when the two are
traded, is made of the two matrices that set the two apart, with weights in the circle of radius
one. -/
theorem shape {C : Matrix (Fin 2) (Fin 2) ℂ} (h1 : (1 + C).PosSemidef) (h2 : sX * C * sX = -C) :
    ∃ p b : ℝ, p ^ 2 + b ^ 2 ≤ 1 ∧ C = (p : ℂ) • sZ + (b : ℂ) • sY := by
  have hC : C.IsHermitian := by
    have h := h1.isHermitian.sub Matrix.isHermitian_one
    rwa [add_sub_cancel_left] at h
  have e00 : C 1 1 = -C 0 0 := (sX_conj C 0 0).symm.trans (congrFun (congrFun h2 0) 0)
  have e01 : C 1 0 = -C 0 1 := (sX_conj C 0 1).symm.trans (congrFun (congrFun h2 0) 1)
  have r00 : (starRingEnd ℂ) (C 0 0) = C 0 0 := hC.apply 0 0
  have r01 : (starRingEnd ℂ) (C 1 0) = C 0 1 := hC.apply 0 1
  obtain ⟨p, hp⟩ : ∃ p : ℝ, C 0 0 = p :=
    ⟨(C 0 0).re, (Complex.conj_eq_iff_re.mp r00).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, C 1 0 = b * Complex.I := by
    have i10 : (C 1 0).re = 0 := by
      have h := congrArg Complex.re r01
      have h' := congrArg Complex.re e01
      rw [Complex.conj_re] at h
      rw [Complex.neg_re] at h'
      linarith
    exact ⟨(C 1 0).im, Complex.ext (by simp [i10]) (by simp)⟩
  have hb' : C 0 1 = -(b * Complex.I) := by rw [← hb, e01, neg_neg]
  refine ⟨p, b, ?_, ?_⟩
  · have h := h1.det_nonneg
    have e : (1 + C).det = ((1 - (p ^ 2 + b ^ 2) : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
        Matrix.one_apply_ne one_ne_zero, zero_add]
      rw [e00, hb', hb, hp]
      push_cast
      linear_combination (b : ℂ) ^ 2 * Complex.I_mul_I
    rw [e] at h
    have h' : (0 : ℝ) ≤ 1 - (p ^ 2 + b ^ 2) := by exact_mod_cast h
    linarith
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa [sZ, sY] using hp
    · simpa [sZ, sY] using hb'
    · simpa [sZ, sY] using hb
    · simpa [sZ, sY, hp] using e00

/-- **What a step has to be as a map of matrices:** linear, not below nought where the matrix is
not, twice the trade, and it leaves alone what is the same for both. -/
structure Half [Fintype n] [DecidableEq n]
    (Φ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ) : Prop where
  not_below : ∀ R, R.PosSemidef → (Φ R).PosSemidef
  twice : ∀ R, Φ (Φ R) = swap n * R * swap n
  alike : ∀ a b : Matrix n n ℂ, Φ (a ⊗ₖ b + b ⊗ₖ a) = a ⊗ₖ b + b ⊗ₖ a

/-- The matrix made of the two columns with the weights `C`. -/
def made (ψ φ : n → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (n × n) (n × n) ℂ :=
  cols ψ φ * C * (cols ψ φ)ᴴ

theorem made_add (ψ φ : n → ℂ) (C D : Matrix (Fin 2) (Fin 2) ℂ) :
    made ψ φ (C + D) = made ψ φ C + made ψ φ D := by
  simp only [made, Matrix.mul_add, Matrix.add_mul]

theorem made_sub (ψ φ : n → ℂ) (C D : Matrix (Fin 2) (Fin 2) ℂ) :
    made ψ φ (C - D) = made ψ φ C - made ψ φ D := by
  simp only [made, Matrix.mul_sub, Matrix.sub_mul]

theorem made_smul (ψ φ : n → ℂ) (c : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    made ψ φ (c • C) = c • made ψ φ C := by
  simp only [made, Matrix.mul_smul, Matrix.smul_mul]

theorem made_entry (ψ φ : n → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (p q : n × n) :
    made ψ φ C p q =
      (ψ p.1 * φ p.2 * C 0 0 + φ p.1 * ψ p.2 * C 1 0) * star (ψ q.1 * φ q.2) +
        (ψ p.1 * φ p.2 * C 0 1 + φ p.1 * ψ p.2 * C 1 1) * star (φ q.1 * ψ q.2) := by
  simp only [made, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, cols,
    Matrix.of_apply]
  simp

theorem swap_made [Fintype n] [DecidableEq n] (ψ φ : n → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    swap n * made ψ φ C * swap n = made ψ φ (sX * C * sX) := by
  rw [made, Matrix.mul_assoc, Matrix.mul_assoc, cols_conj_mul_swap, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, swap_mul_cols, made]
  simp only [Matrix.mul_assoc]

theorem made_one (ψ φ : n → ℂ) :
    made ψ φ 1 = vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ) +
      vecMulVec φ (star φ) ⊗ₖ vecMulVec ψ (star ψ) := by
  ext p q
  rw [made_entry]
  simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  ring

theorem made_sZ (ψ φ : n → ℂ) :
    made ψ φ sZ = vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ) -
      vecMulVec φ (star φ) ⊗ₖ vecMulVec ψ (star ψ) := by
  ext p q
  rw [made_entry]
  simp [sZ, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  ring

/-- For two vectors that do not point the same way, a step takes what sets them apart to the same
crossed over, one way round or the other. -/
theorem Half.one_pair [Fintype n] [DecidableEq n]
    {Φ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ} (h : Half Φ)
    {ψ φ : n → ℂ} {L : Matrix (Fin 2) (n × n) ℂ} (hL : L * cols ψ φ = 1) :
    ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ Φ (made ψ φ sZ) = (b : ℂ) • made ψ φ sY := by
  have hone : Φ (made ψ φ 1) = made ψ φ 1 := by rw [made_one, h.alike]
  have hL' : (cols ψ φ)ᴴ * Lᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  have back : ∀ C, L * made ψ φ C * Lᴴ = C := by
    intro C
    calc L * made ψ φ C * Lᴴ = (L * cols ψ φ) * C * ((cols ψ φ)ᴴ * Lᴴ) := by
          simp only [made, Matrix.mul_assoc]
      _ = C := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one]
  have inj : ∀ {C D}, made ψ φ C = made ψ φ D → C = D := by
    intro C D hCD
    rw [← back C, hCD, back]
  -- what is made of the two columns stays so
  have stay : ∀ C, (1 + C).PosSemidef → (1 - C).PosSemidef → sX * C * sX = -C →
      ∃ p b : ℝ, p ^ 2 + b ^ 2 ≤ 1 ∧
        Φ (made ψ φ C) = (p : ℂ) • made ψ φ sZ + (b : ℂ) • made ψ φ sY := by
    intro C h1 h2 h3
    have a1 : (Φ (made ψ φ (1 + C))).PosSemidef :=
      h.not_below _ (h1.mul_mul_conjTranspose_same _)
    have a2 : (Φ (made ψ φ (1 - C))).PosSemidef :=
      h.not_below _ (h2.mul_mul_conjTranspose_same _)
    have a3 : (2 : ℝ) • (cols ψ φ * (cols ψ φ)ᴴ) - Φ (made ψ φ (1 + C)) =
        Φ (made ψ φ (1 - C)) := by
      have e : cols ψ φ * (cols ψ φ)ᴴ = made ψ φ 1 := by rw [made, Matrix.mul_one]
      rw [e, made_add, made_sub, map_add, map_sub, hone, two_smul]
      abel
    have a4 := squeeze hL (c := 2) a1 (by rw [a3]; exact a2)
    obtain ⟨C', hC'⟩ : ∃ C', C' = L * Φ (made ψ φ (1 + C)) * Lᴴ - 1 := ⟨_, rfl⟩
    have a5 : Φ (made ψ φ C) = made ψ φ C' := by
      have e : Φ (made ψ φ C) = Φ (made ψ φ (1 + C)) - made ψ φ 1 := by
        rw [made_add, map_add, hone, add_sub_cancel_left]
      rw [e, hC', made_sub]
      congr 1
    have a6 : (1 + C').PosSemidef := by
      rw [hC', add_sub_cancel]
      exact a1.mul_mul_conjTranspose_same _
    have a7 : sX * C' * sX = -C' := by
      refine inj ?_
      have e : made ψ φ (-C) = -made ψ φ C := by simpa using made_smul ψ φ (-1) C
      have e' : made ψ φ (-C') = -made ψ φ C' := by simpa using made_smul ψ φ (-1) C'
      rw [← swap_made, ← a5, ← h.twice, h.twice (made ψ φ C), swap_made, h3, e, map_neg, a5, e']
    obtain ⟨p, b, hpb, e⟩ := shape a6 a7
    exact ⟨p, b, hpb, by rw [a5, e, made_add, made_smul, made_smul]⟩
  have hpos : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, C.IsHermitian → C * C = 1 →
      (1 + C).PosSemidef ∧ (1 - C).PosSemidef := by
    intro C hC hCC
    have h2 : (0 : ℂ) ≤ 1 / 2 := by
      rw [Complex.nonneg_iff]
      norm_num
    constructor
    · have e : 1 + C = (1 / 2 : ℂ) • ((1 + C)ᴴ * (1 + C)) := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hC.eq, Matrix.add_mul,
          Matrix.mul_add, Matrix.mul_add, hCC]
        simp only [Matrix.one_mul, Matrix.mul_one]
        module
      rw [e]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).smul h2
    · have e : 1 - C = (1 / 2 : ℂ) • ((1 - C)ᴴ * (1 - C)) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hC.eq, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_sub, hCC]
        simp only [Matrix.one_mul, Matrix.mul_one]
        module
      rw [e]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).smul h2
  have zH : sZ.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sZ]
  have yH : sY.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sY]
  have zz : sZ * sZ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [sZ]
  have yy : sY * sY = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [sY]
  have xz : sX * sZ * sX = -sZ := by
    ext i j
    rw [sX_conj]
    fin_cases i <;> fin_cases j <;> simp [sZ]
  have xy : sX * sY * sX = -sY := by
    ext i j
    rw [sX_conj]
    fin_cases i <;> fin_cases j <;> simp [sY]
  obtain ⟨p, b, hpb, e1⟩ := stay sZ (hpos _ zH zz).1 (hpos _ zH zz).2 xz
  obtain ⟨p', b', hpb', e2⟩ := stay sY (hpos _ yH yy).1 (hpos _ yH yy).2 xy
  -- twice the step is the trade
  have e3 : -sZ = (p : ℂ) • ((p : ℂ) • sZ + (b : ℂ) • sY) +
      (b : ℂ) • ((p' : ℂ) • sZ + (b' : ℂ) • sY) := by
    refine inj ?_
    rw [← xz, ← swap_made, ← h.twice, e1, map_add, map_smul, map_smul, e1, e2]
    simp only [made_add, made_smul]
  have e4 : (-1 : ℝ) = p * p + b * p' := by
    have h0 := congrFun (congrFun e3 0) 0
    simp [sZ, sY] at h0
    exact_mod_cast h0
  have hp : p = 0 := by nlinarith [sq_nonneg (b + p'), sq_nonneg p, sq_nonneg b, sq_nonneg b']
  have hb : b ^ 2 = 1 := by nlinarith [sq_nonneg (b + p'), sq_nonneg p, sq_nonneg b, sq_nonneg b']
  refine ⟨b, mul_self_eq_one_iff.mp (by rw [← sq]; exact hb), ?_⟩
  rw [e1, hp]
  simp

/-- For each two vectors a step does what half the trade does, or half the trade undone. -/
theorem Half.each_pair [Fintype n] [DecidableEq n]
    {Φ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ} (h : Half Φ) (ψ φ : n → ℂ) :
    Φ (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) =
        halfSwap n * (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) * (halfSwap n)ᴴ ∨
      Φ (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) =
        (halfSwap n)ᴴ * (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) * halfSwap n := by
  rw [halfSwap_turn, halfSwap_turn_back, swap_kronecker]
  by_cases hd : ∀ i j, ψ i * φ j = φ i * ψ j
  · -- the two vectors point the same way, and nothing happens
    left
    have e1 : swap n * (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) =
        vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ) := by
      rw [swap_mul]
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.submatrix_apply, Prod.swap_prod_mk, id, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply]
      linear_combination (star ψ k * star φ l) * hd j i
    have e2 : (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) * swap n =
        vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ) := by
      rw [mul_swap]
      ext ⟨i, j⟩ ⟨k, l⟩
      have h1 := congrArg (starRingEnd ℂ) (hd l k)
      simp only [map_mul] at h1
      simp only [Matrix.submatrix_apply, Prod.swap_prod_mk, id, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
      linear_combination (ψ i * φ j) * h1
    have e3 : vecMulVec φ (star φ) ⊗ₖ vecMulVec ψ (star ψ) =
        vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ) := by
      rw [← swap_kronecker, e1, e2]
    have e4 := h.alike (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ))
    rw [e3, ← two_smul ℂ, map_smul] at e4
    rw [e1, e2, e3, sub_self, smul_zero, add_zero, ← two_smul ℂ, smul_smul]
    have e5 := congrArg (fun X => (1 / 2 : ℂ) • X) e4
    simp only [smul_smul] at e5
    norm_num at e5
    rw [e5]
    norm_num
  · push Not at hd
    obtain ⟨i, j, hij⟩ := hd
    obtain ⟨L, hL⟩ := cols_left_inverse hij
    obtain ⟨b, hb, e⟩ := h.one_pair hL
    have e0 : vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ) =
        (1 / 2 : ℂ) • (made ψ φ 1 + made ψ φ sZ) := by
      rw [made_one, made_sZ]
      module
    have eY : (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) * swap n -
        swap n * (vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)) =
          Complex.I • made ψ φ sY := by
      rw [swap_mul, mul_swap]
      ext ⟨i, j⟩ ⟨k, l⟩
      rw [Matrix.smul_apply, made_entry]
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Prod.swap_prod_mk, id,
        Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', smul_eq_mul]
      simp only [sY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination (-(φ i * ψ j * (star (ψ k) * star (φ l))) +
        ψ i * φ j * (star (φ k) * star (ψ l))) * Complex.I_mul_I
    have hone : Φ (made ψ φ 1) = made ψ φ 1 := by rw [made_one, h.alike]
    rw [eY, ← made_one, smul_smul]
    have hI : Complex.I / 2 * Complex.I = -(1 / 2) := by
      linear_combination Complex.I_mul_I / 2
    rw [hI, e0, map_smul, map_add, hone, e]
    rcases hb with rfl | rfl
    · right
      push_cast
      module
    · left
      push_cast
      module

/-- A linear map of matrices that gives nought for each vector with itself gives nought. -/
theorem eq_zero_of_vectors [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Matrix n n ℂ →ₗ[ℂ] V) (h : ∀ ψ : n → ℂ, f (vecMulVec ψ (star ψ)) = 0) : f = 0 := by
  have hc : ∀ ψ φ : n → ℂ, f (vecMulVec ψ (star φ)) = 0 := by
    intro ψ φ
    have h1 := h (ψ + φ)
    have h2 := h (ψ + Complex.I • φ)
    rw [star_add, Matrix.vecMulVec_add, Matrix.add_vecMulVec, Matrix.add_vecMulVec, map_add,
      map_add, map_add, h, h] at h1
    rw [star_add, Matrix.vecMulVec_add, Matrix.add_vecMulVec, Matrix.add_vecMulVec, star_smul,
      Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec,
      map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, h] at h2
    simp only [zero_add, add_zero, smul_zero, Complex.star_def, Complex.conj_I] at h1 h2
    have h3 : (Complex.I * Complex.I) • f (vecMulVec φ (star ψ)) -
        (Complex.I * Complex.I) • f (vecMulVec ψ (star φ)) = 0 := by
      have h4 := congrArg (fun X => Complex.I • X) h2
      simp only [smul_add, smul_smul, smul_zero] at h4
      rw [← h4]
      module
    rw [Complex.I_mul_I] at h3
    have h5 : (2 : ℂ) • f (vecMulVec ψ (star φ)) = 0 := by
      have h6 := congrArg₂ (· + ·) h1 h3
      simp only [add_zero] at h6
      rw [← h6]
      module
    exact (smul_eq_zero.mp h5).resolve_left two_ne_zero
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.zero_apply, Matrix.matrix_eq_sum_single X, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : Matrix.single i j (X i j) =
      X i j • vecMulVec (Pi.single i 1 : n → ℂ) (star (Pi.single j 1 : n → ℂ)) := by
    have h1 : star (Pi.single j 1 : n → ℂ) = Pi.single j 1 := by
      rw [← Pi.single_star, star_one]
    rw [h1, ← Matrix.single_eq_single_vecMulVec_single, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, hc, smul_zero]

/-- If for each vector with itself the one linear map or the other gives nought, then one of the two
gives nought for all matrices. -/
theorem either_or [Fintype n] [DecidableEq n] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (f : Matrix n n ℂ →ₗ[ℂ] V) (g : Matrix n n ℂ →ₗ[ℂ] V')
    (h : ∀ ψ : n → ℂ, f (vecMulVec ψ (star ψ)) = 0 ∨ g (vecMulVec ψ (star ψ)) = 0) :
    f = 0 ∨ g = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hf, hg⟩ := hcon
  obtain ⟨ψ, hψ⟩ : ∃ ψ : n → ℂ, f (vecMulVec ψ (star ψ)) ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hf (eq_zero_of_vectors f h1)
  obtain ⟨φ, hφ⟩ : ∃ φ : n → ℂ, g (vecMulVec φ (star φ)) ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hg (eq_zero_of_vectors g h1)
  have hψ' := (h ψ).resolve_left hψ
  have hφ' := (h φ).resolve_right hφ
  obtain ⟨M, hM⟩ : ∃ M : Matrix n n ℂ, M = vecMulVec ψ (star φ) + vecMulVec φ (star ψ) :=
    ⟨_, rfl⟩
  -- along the line from the one vector to the other
  have line : ∀ t : ℝ, vecMulVec (ψ + (t : ℂ) • φ) (star (ψ + (t : ℂ) • φ)) =
      vecMulVec ψ (star ψ) + (t : ℂ) • M + ((t : ℂ) * t) • vecMulVec φ (star φ) := by
    intro t
    rw [star_add, Matrix.vecMulVec_add, Matrix.add_vecMulVec, Matrix.add_vecMulVec, star_smul,
      Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec,
      Complex.star_def, Complex.conj_ofReal, hM]
    module
  have at_t : ∀ t : ℝ, f (vecMulVec ψ (star ψ)) + (t : ℂ) • f M = 0 ∨
      (t : ℂ) • g M + ((t : ℂ) * t) • g (vecMulVec φ (star φ)) = 0 := by
    intro t
    have h1 := h (ψ + (t : ℂ) • φ)
    rw [line, map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, hψ',
      hφ', smul_zero, add_zero, zero_add] at h1
    exact h1
  generalize f (vecMulVec ψ (star ψ)) = a at hψ at_t
  generalize g (vecMulVec φ (star φ)) = b at hφ at_t
  generalize f M = c at at_t
  generalize g M = d at at_t
  -- three places on the line are too many
  have h1 := at_t 1
  have h2 := at_t (-1)
  have h3 := at_t 2
  push_cast at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · refine hψ ?_
    linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2
  · refine hψ ?_
    linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2
  · refine hψ ?_
    linear_combination (norm := module) (2 : ℂ) • h1 - (1 : ℂ) • h3
  · refine hφ ?_
    linear_combination (norm := module) (1 / 3 : ℂ) • h2 + (1 / 6 : ℂ) • h3
  · refine hψ ?_
    linear_combination (norm := module) (2 / 3 : ℂ) • h2 + (1 / 3 : ℂ) • h3
  · refine hφ ?_
    linear_combination (norm := module) (1 / 2 : ℂ) • h3 - (1 : ℂ) • h1
  · refine hφ ?_
    linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2
  · refine hφ ?_
    linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2

/-- As a map of matrices a step is half the trade for all, or half the trade undone for all. -/
theorem Half.one_or_other [Fintype n] [DecidableEq n]
    {Φ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ} (h : Half Φ) :
    (∀ R, Φ R = halfSwap n * R * (halfSwap n)ᴴ) ∨
      ∀ R, Φ R = (halfSwap n)ᴴ * R * halfSwap n := by
  let K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    Matrix.kroneckerBilinear (R := ℂ)
  let A : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    (LinearMap.mulRight ℂ (halfSwap n)ᴴ).comp (LinearMap.mulLeft ℂ (halfSwap n))
  let B : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    (LinearMap.mulRight ℂ (halfSwap n)).comp (LinearMap.mulLeft ℂ (halfSwap n)ᴴ)
  have ext' : ∀ Ψ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ,
      K.compr₂ (Φ - Ψ) = 0 → ∀ R, Φ R = Ψ R := by
    intro Ψ h0 R
    rw [← sub_eq_zero, ← LinearMap.sub_apply, Matrix.matrix_eq_sum_single R, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    have e : Matrix.single p q (R p q) =
        Matrix.single p.1 q.1 (R p q) ⊗ₖ Matrix.single p.2 q.2 1 := by
      rw [Matrix.single_kronecker_single, mul_one]
    rw [e]
    exact LinearMap.congr_fun (LinearMap.congr_fun h0 _) _
  have h1 : K.compr₂ (Φ - A) = 0 ∨ K.compr₂ (Φ - B) = 0 := by
    refine either_or _ _ fun ψ => ?_
    refine either_or _ _ fun φ => ?_
    rcases h.each_pair ψ φ with h2 | h2
    · exact .inl (sub_eq_zero.mpr h2)
    · exact .inr (sub_eq_zero.mpr h2)
  rcases h1 with h1 | h1
  · exact .inl fun R => ext' A h1 R
  · exact .inr fun R => ext' B h1 R

/-- **One such step only, and the same step undone.** Take a world in which the ways of one thing
and the ways of two are those of quantum things with any number of levels, asked a full list of
questions. If in it a step goes along with tosses, leads from pairs to pairs, is the trade when it
is done twice, and leaves alone two that are alike, then the step is half the trade for all ways of
the two, or it is half the trade undone for all ways of the two. -/
theorem one_step_only [Fintype n] [DecidableEq n] {E : Q → Matrix n n ℂ} (hE : FullList E)
    (W : World Q) (h1 : W.one = (quantum E).one) (h2 : W.two = (quantum E).two)
    (d1 : Demand W 1) (d5 : Demand W 5) (d6 : Demand W 6) (d7 : Demand W 7) :
    (∀ s ∈ W.two, W.step s = (quantum E).step s) ∨
      ∀ s ∈ W.two, W.step s = (undone (quantum E)).step s := by
  have hn := hE.nonempty
  have hW : ∀ R, Density R → table E R ∈ W.two := fun R hR => by
    rw [h2]
    exact ⟨R, hR, rfl⟩
  -- the step as a map of density matrices, and then as a linear map of matrices
  have hF : ∀ R : Matrix (n × n) (n × n) ℂ,
      ∃ R', Density R → Density R' ∧ table E R' = W.step (table E R) := by
    intro R
    by_cases hR : Density R
    · have h := d5 _ (hW R hR)
      rw [h2] at h
      obtain ⟨R', hR', h'⟩ := h
      exact ⟨R', fun _ => ⟨hR', h'⟩⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose F hF using hF
  obtain ⟨Φ, hΦ⟩ := exists_linear F (by
    intro R R' hR hR' c h0 h1
    have hm := hR.mix hR' h0 h1
    refine table_injective hE (hF _ hm).1 ((hF _ hR).1.mix (hF _ hR').1 h0 h1) ?_
    rw [(hF _ hm).2, table_toss, table_toss, (hF _ hR).2, (hF _ hR').2]
    exact (d1.2 _ (hW R hR) _ (hW R' hR') c h0 h1).2)
  have hd : ∀ R, Density R → Density (Φ R) := fun R hR => by
    rw [hΦ R hR]
    exact (hF R hR).1
  have hstep : ∀ R, Density R → W.step (table E R) = table E (Φ R) := fun R hR => by
    rw [hΦ R hR, (hF R hR).2]
  have hhalf : Half Φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro R hR
      by_cases h0 : R.trace = 0
      · rw [hR.trace_eq_zero_iff.mp h0, map_zero]
        exact .zero
      · have h4 : Φ R = R.trace • Φ (R.trace⁻¹ • R) := by
          rw [map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]
        rw [h4]
        exact (hd _ (density_of hR h0)).not_below.smul hR.trace_nonneg
    · have h3 : Φ.comp Φ =
          (LinearMap.mulRight ℂ (swap n)).comp (LinearMap.mulLeft ℂ (swap n)) := by
        refine LinearMap.ext_on span_density fun R hR => ?_
        have hR : Density R := hR
        change Φ (Φ R) = swap n * R * swap n
        have hs : Density (swap n * R * swap n) := by
          have h4 := hR.not_below.mul_mul_conjTranspose_same (swap n)
          rw [swap_conj] at h4
          refine ⟨h4, ?_⟩
          rw [Matrix.trace_mul_cycle, swap_mul_swap, Matrix.one_mul, hR.trace_one]
        refine table_injective hE (hd _ (hd _ hR)) hs ?_
        rw [← hstep _ (hd _ hR), ← hstep R hR, table_swap]
        exact d6 _ (hW R hR)
      exact fun R => LinearMap.congr_fun h3 R
    · have h3 : ∀ r : Matrix n n ℂ, Density r → Φ (r ⊗ₖ r) = r ⊗ₖ r := by
        intro r hr
        refine table_injective hE (hd _ (hr.kronecker hr)) (hr.kronecker hr) ?_
        rw [← hstep _ (hr.kronecker hr), ← on_their_own hE hr hr]
        exact d7 _ (by rw [h1]; exact ⟨r, hr, rfl⟩)
      have h4 : ∀ r s : Matrix n n ℂ, Density r → Density s →
          Φ (r ⊗ₖ s + s ⊗ₖ r) = r ⊗ₖ s + s ⊗ₖ r := by
        intro r s hr hs
        have h5 := h3 _ (hr.mix hs (c := 1 / 2) (by norm_num) (by norm_num))
        have e : ((1 / 2 : ℝ) • r + (1 - 1 / 2 : ℝ) • s) ⊗ₖ
            ((1 / 2 : ℝ) • r + (1 - 1 / 2 : ℝ) • s) =
              (1 / 4 : ℂ) • (r ⊗ₖ r + s ⊗ₖ s + (r ⊗ₖ s + s ⊗ₖ r)) := by
          ext ⟨i, j⟩ ⟨k, l⟩
          simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply,
            Complex.real_smul, smul_eq_mul]
          push_cast
          ring
        rw [e, map_smul, map_add, map_add, h3 r hr, h3 s hs] at h5
        have h6 := congrArg (fun X => (4 : ℂ) • X) h5
        simp only [smul_smul] at h6
        norm_num at h6
        rw [map_add]
        exact h6
      let K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
        Matrix.kroneckerBilinear (R := ℂ)
      have h5 : (K + K.flip).compr₂ (Φ - LinearMap.id) = 0 := by
        refine LinearMap.ext_on span_density fun r hr => ?_
        refine LinearMap.ext_on span_density fun s hs => ?_
        exact sub_eq_zero.mpr (h4 r s hr hs)
      intro a b
      exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun h5 a) b)
  rcases hhalf.one_or_other with h3 | h3
  · left
    intro s hs
    rw [h2] at hs
    obtain ⟨R, hR, rfl⟩ := hs
    rw [hstep R hR, h3, step_table hE hR]
  · right
    intro s hs
    rw [h2] at hs
    obtain ⟨R, hR, rfl⟩ := hs
    change _ = trade ((quantum E).step (table E R))
    rw [hstep R hR, h3, step_table hE hR, ← table_swap]
    congr 1
    calc (halfSwap n)ᴴ * R * halfSwap n
        = (swap n * halfSwap n) * R * ((halfSwap n)ᴴ * swap n) := by
          rw [swap_mul_halfSwap, halfSwap_conj_mul_swap]
      _ = swap n * (halfSwap n * R * (halfSwap n)ᴴ) * swap n := by
          simp only [Matrix.mul_assoc]

end Only

end Levels
end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
