import TradingPlaces.Proof.ThingsOfThingsWords

/-!
# Things of things are things: the list of questions to a pair (part 3)

**What is proved.** Take quantum things whose rows are any finite type, and any full list of
questions.

* `PairsCanBe.fullList_listOfTwo`: the matrices of the questions to a pair are a full list again.
* `PairsCanBe.chances_listOfTwo`: the chances of a pair, taken as one thing, are the chances of the
  two.

**The way in plain words.** The matrix of an answer of a pair is a product of two matrices of
answers, or a sum of two such products, so it is not below nought. The products of a basis with
itself are a basis: all matrices of pairs are made of them, and there are just as many of them as
are needed. The chances are read off question by question: to ask the one alone is to add up over
the answers of the other.
-/

namespace HalfATrade
namespace PairsCanBe

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q n : Type*}

section ListOfTwo

variable [DecidableEq n]

omit [DecidableEq n] in
theorem sub_kron (A B C : Matrix n n ℂ) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  rw [eq_sub_iff_add_eq, ← Matrix.add_kronecker, sub_add_cancel]

omit [DecidableEq n] in
theorem kron_sub (A B C : Matrix n n ℂ) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  rw [eq_sub_iff_add_eq, ← Matrix.kronecker_add, sub_add_cancel]

/-- The matrix of an answer of the one alone. -/
theorem answer_left (E : Q → Matrix n n ℂ) (p : Q) (a : Bool) :
    answer (listOfTwo E) (.inl p) a = answer E p a ⊗ₖ (1 : Matrix n n ℂ) := by
  cases a
  · simp only [answer, listOfTwo]
    rw [sub_kron, Matrix.one_kronecker_one]
  · rfl

/-- The matrix of an answer of the other alone. -/
theorem answer_right (E : Q → Matrix n n ℂ) (q : Q) (b : Bool) :
    answer (listOfTwo E) (.inr (.inl q)) b = (1 : Matrix n n ℂ) ⊗ₖ answer E q b := by
  cases b
  · simp only [answer, listOfTwo]
    rw [kron_sub, Matrix.one_kronecker_one]
  · rfl

/-- The matrix of *not both say yes* is a sum of two products. -/
theorem answer_not_both (E : Q → Matrix n n ℂ) (p q : Q) :
    answer (listOfTwo E) (.inr (.inr (p, q))) false =
      answer E p false ⊗ₖ (1 : Matrix n n ℂ) + answer E p true ⊗ₖ answer E q false := by
  simp only [answer, listOfTwo]
  rw [sub_kron, kron_sub, Matrix.one_kronecker_one]
  abel

variable [Fintype n]

omit [Fintype n] in
theorem listOfTwo_not_below {E : Q → Matrix n n ℂ} (hE : ∀ q a, (answer E q a).PosSemidef)
    (q : OfTwo Q) (a : Bool) : (answer (listOfTwo E) q a).PosSemidef := by
  have h1 : (1 : Matrix n n ℂ).PosSemidef := .one
  rcases q with p | q | ⟨p, q⟩
  · rw [answer_left]
    exact (hE p a).kronecker h1
  · rw [answer_right]
    exact h1.kronecker (hE q a)
  · cases a
    · rw [answer_not_both]
      exact ((hE p false).kronecker h1).add ((hE p true).kronecker (hE q false))
    · exact (hE p true).kronecker (hE q true)

/-- All matrices of pairs are made of the products of the matrices of a list from which all matrices
are made. -/
theorem listOfTwo_enough {E : Q → Matrix n n ℂ}
    (hE : ⊤ ≤ Submodule.span ℂ (Set.range (withOne E))) :
    ⊤ ≤ Submodule.span ℂ (Set.range (withOne (listOfTwo E))) := by
  set S := Submodule.span ℂ (Set.range (withOne (listOfTwo E))) with hS
  have h1 : ∀ i j, withOne E i ⊗ₖ withOne E j ∈ S := by
    have h : ∀ o, withOne (listOfTwo E) o ∈ S := fun o => Submodule.subset_span ⟨o, rfl⟩
    rintro (_ | p) (_ | q)
    · have h2 := h none
      simp only [withOne] at h2 ⊢
      rwa [Matrix.one_kronecker_one]
    · exact h (some (.inr (.inl q)))
    · exact h (some (.inl p))
    · exact h (some (.inr (.inr (p, q))))
  have h2 : ∀ A : Matrix n n ℂ, ∀ j, A ⊗ₖ withOne E j ∈ S := by
    intro A j
    have hA : A ∈ Submodule.span ℂ (Set.range (withOne E)) := hE trivial
    induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h1 i j
    | zero => rw [Matrix.zero_kronecker]; exact S.zero_mem
    | add x y _ _ hx hy => rw [Matrix.add_kronecker]; exact S.add_mem hx hy
    | smul c x _ hx => rw [Matrix.smul_kronecker]; exact S.smul_mem c hx
  have h3 : ∀ A B : Matrix n n ℂ, A ⊗ₖ B ∈ S := by
    intro A B
    have hB : B ∈ Submodule.span ℂ (Set.range (withOne E)) := hE trivial
    induction hB using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h2 A j
    | zero => rw [Matrix.kronecker_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [Matrix.kronecker_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [Matrix.kronecker_smul]; exact S.smul_mem c hx
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  refine S.sum_mem fun p _ => S.sum_mem fun q _ => ?_
  have e : Matrix.single p q (X p q) =
      Matrix.single p.1 q.1 (X p q) ⊗ₖ Matrix.single p.2 q.2 1 := by
    rw [Matrix.single_kronecker_single, mul_one]
  rw [e]
  exact h3 _ _

/-- A full list for a finite number of levels has a finite number of questions. -/
theorem finite_questions {E : Q → Matrix n n ℂ} (hE : FullList E) : Finite Q := by
  have h : Finite (Option Q) :=
    Module.Finite.finite_basis (Module.Basis.mk hE.apart hE.enough)
  exact Finite.of_injective some (Option.some_injective Q)

/-- **The questions to a pair are a full list.** If the matrices `E` are a full list of questions
to one thing with a finite number of levels, then those of the questions to two things taken as one
are a full list of questions to a pair. -/
theorem fullList_listOfTwo {E : Q → Matrix n n ℂ} (hE : FullList E) : FullList (listOfTwo E) := by
  have hf := finite_questions hE
  have := Fintype.ofFinite Q
  refine ⟨listOfTwo_not_below hE.not_below, ?_, listOfTwo_enough hE.enough⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (listOfTwo_enough hE.enough) ?_
  have h := hE.card_add_one
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_option, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  calc Fintype.card Q + (Fintype.card Q + Fintype.card Q * Fintype.card Q) + 1
      = (Fintype.card Q + 1) * (Fintype.card Q + 1) := by ring
    _ = Fintype.card n * Fintype.card n * (Fintype.card n * Fintype.card n) := by rw [h]; ring

/-- **The chances of a pair.** If two things are in a density matrix of pairs, then the chances of
the pair, taken as one thing and asked the questions to a pair, are the chances of the two, taken
as one. -/
theorem chances_listOfTwo (E : Q → Matrix n n ℂ) {R : Matrix (n × n) (n × n) ℂ} (hR : Density R) :
    chances (listOfTwo E) R = asOne (table E R) := by
  funext q a
  rcases q with p | q | ⟨p, q⟩
  · simp only [chances, asOne]
    rw [answer_left, table_one]
  · simp only [chances, asOne]
    rw [answer_right, table_other]
  · cases a
    · simp only [chances, asOne, answer, table, listOfTwo]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hR.trace_one, Complex.sub_re,
        Complex.one_re]
    · rfl

end ListOfTwo

end PairsCanBe
end HalfATrade
