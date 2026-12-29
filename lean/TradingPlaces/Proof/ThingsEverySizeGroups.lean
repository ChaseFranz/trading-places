import TradingPlaces.Proof.ThingsEverySizeLists

/-!
# Any number of things: the words, and the whole group (part 3, beside claim M)

Claim M is about two, four, eight and so on things. This file fixes the words for any number of
things out of such a group, the others not asked.

* `EverySize.Places`: the places of the two to the `k` single things.
* `EverySize.OfMany`: what a group of any number of things can be asked if it is taken as one: for
  some of the things, one at least, a question each. *Yes* stands for: each one who is asked says
  yes. For a group of two this is `OfTwo`.
* `EverySize.heardAt`: what is told of the things at some of the places if the others are not
  asked.
* `EverySize.sideBySide`, `EverySize.listOfMany`: the matrices that go with these questions: at
  each place the matrix of the question asked there, or the matrix one, all side by side. The rows
  tell a level for each thing.

**What is proved here.** `EverySize.whole_chances`: for the whole group the matrices side by side
ask for the same as the products of products in claim M (`listFor`).
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

/-! ## The words -/

/-- The places of one thing, of two, four, eight and so on: one place, and then each time the
places of the one half and those of the other. -/
def Places : ℕ → Type
  | 0 => Unit
  | k + 1 => Places k ⊕ Places k

instance places_fintype : (k : ℕ) → Fintype (Places k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := places_fintype k
    inferInstanceAs (Fintype (Places k ⊕ Places k))

instance places_decidableEq : (k : ℕ) → DecidableEq (Places k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI := places_decidableEq k
    inferInstanceAs (DecidableEq (Places k ⊕ Places k))

theorem card_places : ∀ k, Fintype.card (Places k) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    have h : Fintype.card (Places (k + 1)) = Fintype.card (Places k) + Fintype.card (Places k) :=
      Fintype.card_sum
    rw [h, card_places k, pow_succ]
    ring

/-- A question to the one half or none, and a question to the other half or none, as a question to
the two halves taken as one, or none. -/
def joined {Q : Type*} : Option Q → Option Q → Option (OfTwo Q)
  | none, none => none
  | some p, none => some (.inl p)
  | none, some q => some (.inr (.inl q))
  | some p, some q => some (.inr (.inr (p, q)))

/-- **Which question a whole group is asked**, if the thing at the place `i` is asked `o i`. Here
`none` stands for *not asked*. If nobody is asked, there is no question. -/
def wholeQuestion {Q : Type} : (k : ℕ) → (Places k → Option Q) → Option (QuestionsFor Q k)
  | 0, o => o ()
  | k + 1, o => joined (wholeQuestion k fun i => o (.inl i)) (wholeQuestion k fun i => o (.inr i))

/-- How likely yes is, and how likely no. If nothing is asked, yes is certain. -/
def orCertain {Q : Type*} (x : Way Q) : Option Q → Bool → ℝ
  | some q, a => x q a
  | none, true => 1
  | none, false => 0

/-- **What a group of things can be asked** if it is taken as one. At each place `i` a question is
asked, or none (`none`), and at one place at least a question is asked. *Yes* stands for: each one
who is asked says yes. -/
def OfMany (ι Q : Type*) := {o : ι → Option Q // ∃ i, o i ≠ none}

/-- **What is told of some of a group if the others are not asked.** The things of interest stand
at the places `f i`. How likely is it that each one of them who is asked says yes, and how likely
that not? -/
noncomputable def heardAt {Q ι : Type} {k : ℕ} (f : ι → Places k) (x : Way (QuestionsFor Q k)) :
    Way (OfMany ι Q) :=
  fun o => orCertain x (wholeQuestion k (Function.extend f o.1 fun _ => none))

/-- At each place stands the matrix of the question that is asked there, or the matrix one if
nothing is asked, all side by side. -/
def sideBySide {Q n ι : Type*} [Fintype ι] [DecidableEq n] (E : Q → Matrix n n ℂ)
    (o : ι → Option Q) : Matrix (ι → n) (ι → n) ℂ :=
  Matrix.of fun x y => ∏ i, withOne E (o i) (x i) (y i)

/-- **The matrices of the questions to a group** of any number of things. -/
def listOfMany {Q n ι : Type*} [Fintype ι] [DecidableEq n] (E : Q → Matrix n n ℂ) :
    OfMany ι Q → Matrix (ι → n) (ι → n) ℂ :=
  fun o => sideBySide E o.1

/-! ## The group of two, four, eight and so on -/

section Whole

variable {Q : Type} {N : ℕ}

theorem both_joined {Q : Type*} : ∀ a b : Option Q, both (joined a b) = (a, b)
  | none, none => rfl
  | some _, none => rfl
  | none, some _ => rfl
  | some _, some _ => rfl

theorem withOne_joined {Q n : Type*} [DecidableEq n] (E : Q → Matrix n n ℂ) (a b : Option Q) :
    withOne (listOfTwo E) (joined a b) = withOne E a ⊗ₖ withOne E b := by
  rw [withOne_listOfTwo, Function.comp_apply, both_joined]

/-- Different questions to the single things make different questions to the whole group. -/
theorem wholeQuestion_injective {Q : Type} : ∀ k, Function.Injective (wholeQuestion (Q := Q) k)
  | 0 => fun _ _ h => funext fun _ => h
  | k + 1 => fun o o' h => by
    have h1 := congrArg both (show joined _ _ = joined _ _ from h)
    rw [both_joined, both_joined, Prod.mk.injEq] at h1
    have h2 := wholeQuestion_injective k h1.1
    have h3 := wholeQuestion_injective k h1.2
    funext i
    rcases i with i | i
    · exact congrFun h2 i
    · exact congrFun h3 i

/-- A row of the matrices for the group tells a level for each place. -/
def levels (N : ℕ) : (k : ℕ) → RowsFor N k ≃ (Places k → Fin N)
  | 0 => (Equiv.funUnique Unit (Fin N)).symm
  | k + 1 => ((levels N k).prodCongr (levels N k)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

theorem whole_matrix (E : Q → Matrix (Fin N) (Fin N) ℂ) : ∀ (k : ℕ) (o : Places k → Option Q),
    withOne (listFor E k) (wholeQuestion k o) =
      (sideBySide E o).submatrix (levels N k) (levels N k)
  | 0, o => by
    ext i j
    change withOne E (o ()) i j = ∏ u : Unit, withOne E (o u) i j
    simp
  | k + 1, o => by
    have h1 := whole_matrix E k fun i => o (.inl i)
    have h2 := whole_matrix E k fun i => o (.inr i)
    refine (withOne_joined (listFor E k) _ _).trans ?_
    rw [h1, h2]
    have h4 : ∀ x y : Places k ⊕ Places k → Fin N,
        ∏ u, withOne E (o u) (x u) (y u) =
          (∏ u, withOne E (o (.inl u)) (x (.inl u)) (y (.inl u))) *
            ∏ u, withOne E (o (.inr u)) (x (.inr u)) (y (.inr u)) :=
      fun x y => Fintype.prod_sum_type _
    ext ⟨i, i'⟩ ⟨j, j'⟩
    exact (h4 (levels N (k + 1) (i, i')) (levels N (k + 1) (j, j'))).symm

/-- What a list tells, if nothing is asked too. -/
theorem orCertain_chances {Q n : Type*} [Fintype n] [DecidableEq n] (E : Q → Matrix n n ℂ)
    {r : Matrix n n ℂ} (hr : r.trace = 1) (u : Option Q) : ∀ a, orCertain (chances E r) u a =
      (r * answer (withOne E) u a).trace.re := by
  intro a
  rcases u with _ | q
  · cases a
    · change (0 : ℝ) = (r * (1 - 1)).trace.re
      simp
    · change (1 : ℝ) = (r * 1).trace.re
      rw [Matrix.mul_one, hr, Complex.one_re]
  · cases a <;> rfl

theorem answer_submatrix {Q a b : Type*} [DecidableEq a] [DecidableEq b] (E : Q → Matrix b b ℂ)
    (e : a ≃ b) (q : Q) (c : Bool) :
    answer (fun q => (E q).submatrix e e) q c = (answer E q c).submatrix e e := by
  cases c
  · change 1 - (E q).submatrix e e = (1 - E q).submatrix e e
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_one_equiv]
  · rfl

theorem trace_submatrix {a b : Type*} [Fintype a] [Fintype b] (e : a ≃ b) (r : Matrix b b ℂ)
    (A : Matrix b b ℂ) : (r.submatrix e e * A.submatrix e e).trace = (r * A).trace := by
  rw [Matrix.submatrix_mul_equiv, Matrix.trace, Matrix.trace]
  exact e.sum_comp fun i => (r * A).diag i

theorem density_submatrix {a b : Type*} [Fintype a] [Fintype b] (e : a ≃ b) {r : Matrix b b ℂ}
    (hr : Density r) : Density (r.submatrix e e) := by
  refine ⟨hr.not_below.submatrix e, ?_⟩
  rw [← hr.trace_one, Matrix.trace, Matrix.trace]
  exact e.sum_comp fun i => r.diag i

/-- The questions to the whole group ask for the same as the matrices side by side. -/
theorem whole_chances (E : Q → Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    {R : Matrix (Places k → Fin N) (Places k → Fin N) ℂ} (hR : Density R)
    (o : Places k → Option Q) :
    orCertain (chances (listFor E k) (R.submatrix (levels N k) (levels N k))) (wholeQuestion k o) =
      chances (sideBySide E) R o := by
  funext a
  have h1 : answer (withOne (listFor E k)) (wholeQuestion k o) a =
      (answer (sideBySide E) o a).submatrix (levels N k) (levels N k) := by
    rw [← answer_submatrix]
    cases a
    · exact congrArg (1 - ·) (whole_matrix E k o)
    · exact whole_matrix E k o
  rw [orCertain_chances _ (density_submatrix (levels N k) hR).trace_one, h1, trace_submatrix]
  rfl

theorem continuous_heardAt {ι : Type} {k : ℕ} (f : ι → Places k) :
    Continuous (heardAt (Q := Q) f) := by
  refine continuous_pi fun o => continuous_pi fun a => ?_
  change Continuous fun x => orCertain x (wholeQuestion k (Function.extend f o.1 fun _ => none)) a
  rcases wholeQuestion k (Function.extend f o.1 fun _ => none) with _ | q
  · cases a <;> exact continuous_const
  · exact (continuous_apply a).comp (continuous_apply q)

end Whole

end EverySize
end HalfATrade
