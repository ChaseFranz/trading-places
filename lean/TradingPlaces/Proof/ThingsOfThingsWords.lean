import TradingPlaces.Proof.JustQuantumWords

/-!
# Things of things are things: the words (part 3)

This file holds no proof. It says what is claimed. It was saved before any proof of it was begun.

*The sentence as it stood then:* **Two things can trade places in two equal steps, and things of things are things.**

The demands are those of part 1, in the words saved there (`HalfATradeWords.lean`), without the
last one, that yes and no are only names. They tell what one thing is like and what a step does. They do
not tell in which ways two can be together (`Worlds.two_left_open` in `HalfATradeCanBe.lean`). Here one
thing more is asked: two of the things, taken as one, are a thing, too. So two pairs can trade places in
two equal steps, as two things can.

*What is claimed.* Then two can be together in just the ways of quantum things, and so can four, eight and
so on.

The words for quantum things (density matrix, full list of questions, chances, table, half the trade) are
those of `HalfATradeLevels.lean`.
-/

namespace HalfATrade

open Matrix
open Levels
open scoped Kronecker

/-! ## Two things taken as one -/

/-- **What two can be asked if they are taken as one.** Each of these is a yes-or-no question: does the
one say yes to `p`; does the other say yes to `q`; do both say yes, the one to `p`, the other to `q`. -/
abbrev OfTwo (Q : Type*) := Q ⊕ Q ⊕ (Q × Q)

/-- **Two things taken as one:** how likely each answer to each of these questions is. -/
def asOne {Q : Type*} (s : Both Q) : Way (OfTwo Q)
  | .inl p, a => s p a p true + s p a p false
  | .inr (.inl q), b => s q true q b + s q false q b
  | .inr (.inr (p, q)), true => s p true q true
  | .inr (.inr (p, q)), false => 1 - s p true q true

/-- **Things of things are things.** Two of the things, taken as one, are a thing, too: there is a world
whose things can be in just the ways in which two things of `W` can be together, and which meets all
demands but the last. -/
def ThingsOfThings {Q : Type*} (W : World Q) : Prop :=
  ∃ P : World (OfTwo Q), P.one = asOne '' W.two ∧ ∀ i, i ≠ 8 → Demand P i

/-! ## The claims (K and L are proved in `ThingsOfThingsCanBe.lean`; J and M have no proof here) -/

/-- **J. How two can be together.** If all demands but the last are met, and if things of things are
things, then there are quantum things with `N` levels, `N` from two on, asked a full list of questions,
such that one thing can be in just the ways of one of them, two in just the ways of two of them, the rim
counted in each time, and a step does what half the trade does. -/
def HowTwoCanBeTogether : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q), (∀ i, i ≠ 8 → Demand W i) →
    ThingsOfThings W → ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      closure W.one = (quantum E).one ∧ closure W.two = (quantum E).two ∧
        ∀ s ∈ W.two, W.step s = (quantum E).step s

/-- **K. It can be.** Quantum things with any number of levels from two on, asked any full list of
questions, meet all demands but the last, and things of these things are things. -/
def QuantumThingsDo : Prop :=
  ∀ N, 2 ≤ N → ∀ (Q : Type) [Fintype Q] (E : Q → Matrix (Fin N) (Fin N) ℂ), FullList E →
    (∀ i, i ≠ 8 → Demand (quantum E) i) ∧ ThingsOfThings (quantum E)

/-- **L. This cannot be left out.** There is a world with three questions that meets all nine demands, the
last one too, and in which two can be together in other ways than two quantum things can. -/
def CannotBeLeftOut : Prop :=
  ∃ W : World (Fin 3), (∀ i, Demand W i) ∧
    ∀ N, ∀ E : Fin 3 → Matrix (Fin N) (Fin N) ℂ, FullList E → closure W.two ≠ (quantum E).two

/-! ## Things of every size -/

/-- What one, two, four, eight and so on can be asked if they are taken as one: `k` says how often two
were taken as one. -/
def QuestionsFor (Q : Type) : ℕ → Type
  | 0 => Q
  | k + 1 => OfTwo (QuestionsFor Q k)

/-- The rows of the matrices that go with them. -/
def RowsFor (N : ℕ) : ℕ → Type
  | 0 => Fin N
  | k + 1 => RowsFor N k × RowsFor N k

instance (N : ℕ) : (k : ℕ) → Fintype (RowsFor N k)
  | 0 => inferInstanceAs (Fintype (Fin N))
  | k + 1 =>
    letI := instFintypeRowsFor N k
    inferInstanceAs (Fintype (RowsFor N k × RowsFor N k))

instance (N : ℕ) : (k : ℕ) → DecidableEq (RowsFor N k)
  | 0 => inferInstanceAs (DecidableEq (Fin N))
  | k + 1 =>
    letI := instDecidableEqRowsFor N k
    inferInstanceAs (DecidableEq (RowsFor N k × RowsFor N k))

/-- The matrices of the questions to a pair: that of the one beside the matrix one, that of the other beside
the matrix one, and the two side by side. -/
def listOfTwo {Q n : Type*} [DecidableEq n] (E : Q → Matrix n n ℂ) :
    OfTwo Q → Matrix (n × n) (n × n) ℂ
  | .inl p => E p ⊗ₖ 1
  | .inr (.inl q) => 1 ⊗ₖ E q
  | .inr (.inr (p, q)) => E p ⊗ₖ E q

/-- The matrices of the questions to two, four, eight and so on, made from those to one. -/
def listFor {Q : Type} {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    (k : ℕ) → QuestionsFor Q k → Matrix (RowsFor N k) (RowsFor N k) ℂ
  | 0 => E
  | k + 1 => listOfTwo (listFor E k)

/-- **M. Things of every size.** Take a row of worlds. The things of the first are single things, and the
things of each later one are pairs of things of the one before, taken as one. If each of these worlds
meets all demands but the last, then there are quantum things with `N` levels, `N` from two on, asked a
full list of questions, such that two, four, eight and so on of the single things can be together in just
the ways of so many of them, the rim counted in, and in each world a step does what half the trade does
there, or what half the trade undone does. -/
def ThingsOfEverySize : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : (k : ℕ) → World (QuestionsFor Q k)),
    (∀ k i, i ≠ 8 → Demand (W k) i) → (∀ k, (W (k + 1)).one = asOne '' (W k).two) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ ∀ k,
        closure (W k).one = (quantum (listFor E k)).one ∧
        closure (W k).two = (quantum (listFor E k)).two ∧
        ((∀ s ∈ (W k).two, (W k).step s = (quantum (listFor E k)).step s) ∨
          ∀ s ∈ (W k).two, (W k).step s = (undone (quantum (listFor E k))).step s)

end HalfATrade
