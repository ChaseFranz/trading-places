import TradingPlaces.Proof.ThingsOfThingsWords

/-!
# Things of every size: the lists of questions to a pair (part 3, claim M, helper 1 of 5)

**What is proved here.**

* `EverySize.fullList_listOfTwo`: if the questions to one thing are a full list, then so are the
  questions to a pair, for things with as many levels as the pair has.
* `EverySize.chances_listOfTwo`, `EverySize.one_listOfTwo`: the ways of one thing that is asked
  the questions to a pair are just the ways of two things, taken as one.
* `EverySize.closure_asOne`: taking two as one goes along with counting the rim in.
* `EverySize.fullList_listFor`: the questions to two, four, eight and so on are full lists, too.

**The way, in plain words.** The matrix one and the matrices of the questions to a pair are the
products of the matrices one and of the questions to each of the two. All matrices of pairs are
made of such products, and there are just as many products as are needed. So they are a basis. The
chances of the questions to a pair are sums of entries of the table of the two, and they tell the
table. The table is had back from them by sums and differences, so what is closed stays closed.
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q n : Type*}

section Differences

variable {l m k p : Type*}

theorem sub_kron (A B : Matrix l m ℂ) (C : Matrix k p ℂ) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j
  exact sub_mul _ _ _

theorem kron_sub (A : Matrix l m ℂ) (B C : Matrix k p ℂ) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  exact mul_sub _ _ _

end Differences

section Lists

variable [Fintype n] [DecidableEq n] {E : Q → Matrix n n ℂ}

/-- All matrices of pairs are made of products of the matrices of a full list. -/
theorem products_enough (hE : FullList E) :
    ⊤ ≤ Submodule.span ℂ
      (Set.range fun x : Option Q × Option Q => withOne E x.1 ⊗ₖ withOne E x.2) := by
  let K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    Matrix.kroneckerBilinear (R := ℂ)
  have hr : (Set.range fun x : Option Q × Option Q => withOne E x.1 ⊗ₖ withOne E x.2) =
      Set.image2 (fun A B => K A B) (Set.range (withOne E)) (Set.range (withOne E)) := by
    ext X
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
  have h2 := Submodule.map₂_span_span ℂ K (Set.range (withOne E)) (Set.range (withOne E))
  rw [hr, ← h2, top_le_iff.mp hE.enough]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
  have e : Matrix.single p q (X p q) =
      K (Matrix.single p.1 q.1 (X p q)) (Matrix.single p.2 q.2 1) := by
    change _ = Matrix.single p.1 q.1 (X p q) ⊗ₖ Matrix.single p.2 q.2 1
    rw [Matrix.single_kronecker_single, mul_one]
  rw [e]
  exact Submodule.apply_mem_map₂ K Submodule.mem_top Submodule.mem_top

/-- Which two matrices a question to a pair is made of. -/
def both : Option (OfTwo Q) → Option Q × Option Q
  | none => (none, none)
  | some (.inl p) => (some p, none)
  | some (.inr (.inl q)) => (none, some q)
  | some (.inr (.inr (p, q))) => (some p, some q)

theorem both_bijective : Function.Bijective (both (Q := Q)) := by
  constructor
  · rintro (_ | p | q | ⟨p, q⟩) (_ | p' | q' | ⟨p', q'⟩) h <;> simp_all [both]
  · rintro ⟨_ | p, _ | q⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inr (.inl q)), rfl⟩
    · exact ⟨some (.inl p), rfl⟩
    · exact ⟨some (.inr (.inr (p, q))), rfl⟩

omit [Fintype n] in
theorem withOne_listOfTwo (E : Q → Matrix n n ℂ) :
    withOne (listOfTwo E) =
      (fun x : Option Q × Option Q => withOne E x.1 ⊗ₖ withOne E x.2) ∘ both := by
  funext o
  rcases o with _ | p | q | ⟨p, q⟩
  · exact Matrix.one_kronecker_one.symm
  · rfl
  · rfl
  · rfl

omit [Fintype n] in
theorem answer_left (E : Q → Matrix n n ℂ) (p : Q) (a : Bool) :
    answer (listOfTwo E) (.inl p) a = answer E p a ⊗ₖ (1 : Matrix n n ℂ) := by
  cases a
  · change 1 - E p ⊗ₖ (1 : Matrix n n ℂ) = (1 - E p) ⊗ₖ (1 : Matrix n n ℂ)
    rw [sub_kron, Matrix.one_kronecker_one]
  · rfl

omit [Fintype n] in
theorem answer_right (E : Q → Matrix n n ℂ) (q : Q) (b : Bool) :
    answer (listOfTwo E) (.inr (.inl q)) b = (1 : Matrix n n ℂ) ⊗ₖ answer E q b := by
  cases b
  · change 1 - (1 : Matrix n n ℂ) ⊗ₖ E q = (1 : Matrix n n ℂ) ⊗ₖ (1 - E q)
    rw [kron_sub, Matrix.one_kronecker_one]
  · rfl

/-- **The questions to a pair are a full list** for things with as many levels as the pair has, if
the questions to one thing are a full list. -/
theorem fullList_listOfTwo [Fintype Q] (hE : FullList E) : FullList (listOfTwo E) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (p | q | ⟨p, q⟩) a
    · rw [answer_left]
      exact (hE.not_below p a).kronecker .one
    · rw [answer_right]
      exact Matrix.PosSemidef.one.kronecker (hE.not_below q a)
    · cases a
      · have e : answer (listOfTwo E) (.inr (.inr (p, q))) false =
            answer E p false ⊗ₖ (1 : Matrix n n ℂ) + answer E p true ⊗ₖ answer E q false := by
          change 1 - E p ⊗ₖ E q = (1 - E p) ⊗ₖ (1 : Matrix n n ℂ) + E p ⊗ₖ (1 - E q)
          rw [sub_kron, kron_sub, Matrix.one_kronecker_one]
          abel
        rw [e]
        exact ((hE.not_below p false).kronecker .one).add
          ((hE.not_below p true).kronecker (hE.not_below q false))
      · exact (hE.not_below p true).kronecker (hE.not_below q true)
  · rw [withOne_listOfTwo]
    refine LinearIndependent.comp ?_ _ both_bijective.1
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (products_enough hE) ?_
    have h := hE.card_add_one
    rw [Module.finrank_matrix, Fintype.card_prod, Fintype.card_option, h]
    simp only [Fintype.card_prod, Module.finrank_self, mul_one]
    ring
  · rw [withOne_listOfTwo, both_bijective.2.range_comp]
    exact products_enough hE

/-- **What a pair is like, taken as one:** the chances of the questions to a pair are those that the
table of the pair gives. -/
theorem chances_listOfTwo (E : Q → Matrix n n ℂ) {R : Matrix (n × n) (n × n) ℂ} (hR : R.trace = 1) :
    chances (listOfTwo E) R = asOne (table E R) := by
  funext o a
  rcases o with p | q | ⟨p, q⟩
  · have h : asOne (table E R) (.inl p) a =
        table E R p a p true + table E R p a p false := rfl
    rw [h, table_one, ← answer_left]
    rfl
  · have h : asOne (table E R) (.inr (.inl q)) a =
        table E R q true q a + table E R q false q a := rfl
    rw [h, table_other, ← answer_right]
    rfl
  · cases a
    · change (R * (1 - E p ⊗ₖ E q)).trace.re = 1 - (R * (E p ⊗ₖ E q)).trace.re
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hR, Complex.sub_re, Complex.one_re]
    · rfl

/-- The ways of one thing that is asked the questions to a pair are just the ways of two things,
taken as one. -/
theorem one_listOfTwo (E : Q → Matrix n n ℂ) :
    (quantum (listOfTwo E)).one = asOne '' (quantum E).two := by
  change chances (listOfTwo E) '' {r | Density r} = asOne '' (table E '' {R | Density R})
  rw [Set.image_image]
  exact Set.image_congr fun R hR => chances_listOfTwo E (Density.trace_one hR)

end Lists

/-! ## The rim of the ways of two, taken as one -/

/-- What the answers to a pair, taken as one, tell of the two. -/
def takenApart (w : Way (OfTwo Q)) : Both Q
  | p, true, q, true => w (.inr (.inr (p, q))) true
  | p, true, q, false => w (.inl p) true - w (.inr (.inr (p, q))) true
  | p, false, q, true => w (.inr (.inl q)) true - w (.inr (.inr (p, q))) true
  | p, false, q, false =>
      w (.inl p) false - (w (.inr (.inl q)) true - w (.inr (.inr (p, q))) true)

/-- Two things taken as one can be taken apart again: the chances of the pair tell those of the
two. -/
theorem takenApart_asOne {s : Both Q} (hs : ChancesOfTwo s) : takenApart (asOne s) = s := by
  funext p a q b
  have h1 := hs.one_by_itself p true p q
  have h2 := hs.one_by_itself p false p q
  have h3 := hs.other_by_itself q true q p
  cases a <;> cases b <;> simp only [takenApart, asOne] <;> linarith

theorem continuous_takenApart : Continuous (takenApart (Q := Q)) := by
  refine continuous_pi fun p => continuous_pi fun a => continuous_pi fun q =>
    continuous_pi fun b => ?_
  have h : ∀ (o : OfTwo Q) (a : Bool), Continuous fun w : Way (OfTwo Q) => w o a :=
    fun o a => (continuous_apply a).comp (continuous_apply o)
  cases a <;> cases b <;> simp only [takenApart]
  · exact (h _ _).sub ((h _ _).sub (h _ _))
  · exact (h _ _).sub (h _ _)
  · exact (h _ _).sub (h _ _)
  · exact h _ _

theorem continuous_asOne : Continuous (asOne (Q := Q)) := by
  have h : ∀ (p : Q) (a : Bool) (q : Q) (b : Bool), Continuous fun s : Both Q => s p a q b :=
    fun p a q b => (continuous_apply b).comp ((continuous_apply q).comp
      ((continuous_apply a).comp (continuous_apply p)))
  refine continuous_pi fun o => continuous_pi fun a => ?_
  rcases o with p | q | ⟨p, q⟩
  · exact (h _ _ _ _).add (h _ _ _ _)
  · exact (h _ _ _ _).add (h _ _ _ _)
  · cases a
    · exact continuous_const.sub (h _ _ _ _)
    · exact h _ _ _ _

/-- Taking two as one goes along with counting the rim in, where all are chances of two things. -/
theorem closure_asOne {S : Set (Both Q)} (h : ∀ s ∈ closure S, ChancesOfTwo s) :
    closure (asOne '' S) = asOne '' closure S := by
  refine Set.Subset.antisymm (closure_minimal (Set.image_mono subset_closure) ?_)
    (image_closure_subset_closure_image continuous_asOne)
  have e : asOne '' closure S =
      takenApart ⁻¹' closure S ∩ {w | asOne (takenApart w) = w} := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 := takenApart_asOne (h s hs)
      exact ⟨by rwa [Set.mem_preimage, h1], congrArg asOne h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, h2⟩
  rw [e]
  exact (isClosed_closure.preimage continuous_takenApart).inter
    (isClosed_eq (continuous_asOne.comp continuous_takenApart) continuous_id)

/-! ## The questions to a group -/

noncomputable instance questionsFor_fintype (Q : Type) [Fintype Q] :
    (k : ℕ) → Fintype (QuestionsFor Q k)
  | 0 => inferInstanceAs (Fintype Q)
  | k + 1 =>
    letI := questionsFor_fintype Q k
    inferInstanceAs (Fintype (OfTwo (QuestionsFor Q k)))

instance questionsFor_nonempty (Q : Type) [Nonempty Q] : (k : ℕ) → Nonempty (QuestionsFor Q k)
  | 0 => inferInstanceAs (Nonempty Q)
  | k + 1 =>
    letI := questionsFor_nonempty Q k
    inferInstanceAs (Nonempty (OfTwo (QuestionsFor Q k)))

/-- The questions to two, four, eight and so on are a full list, if those to one are. -/
theorem fullList_listFor {Q : Type} [Fintype Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (hE : FullList E) : ∀ k, FullList (listFor E k)
  | 0 => hE
  | k + 1 => fullList_listOfTwo (fullList_listFor hE k)

end EverySize
end HalfATrade
