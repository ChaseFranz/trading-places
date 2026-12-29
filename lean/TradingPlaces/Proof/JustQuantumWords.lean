import TradingPlaces.Proof.HalfATradeLevels

/-!
# Just the quantum things: the words (part 2)

This file holds no proof. It says what is claimed. It was saved before any proof of it was begun.

*The sentence as it stood then:* **Two things can trade places in two equal steps.**

The demands are those of part 1, in the words saved there (`HalfATradeWords.lean`). The last of the
nine, that yes and no are only names, is not asked for here. Nothing else is changed, and nothing is added.

*What is claimed.* Of all things that answer by chance, just the quantum things can do this: those with
two levels, with three, and so on. And each of them can.

The words for quantum things (density matrix, full list of questions, chances, table, half the trade) are
those of `HalfATradeLevels.lean`.
-/

namespace HalfATrade

open Matrix
open Levels

/-- The ways in which a quantum thing can be if it is asked the questions with the matrices `E`: those that
the density matrices give. -/
def quantumWays {Q : Type*} {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) : Set (Way Q) :=
  {x | ∃ r, Density r ∧ chances E r = x}

/-- **Quantum things with `N` levels, half traded.** Each question has a matrix with `N` rows, and together
they are a full list of questions. One thing can be in just the ways that density matrices give, if the rim
is counted in. And a step turns the matrix of pairs by half the trade. -/
def QuantumThingsHalfTraded {Q : Type*} (N : ℕ) (W : World Q) : Prop :=
  ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ closure W.one = quantumWays E ∧
    ∀ s ∈ W.two, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian ∧ table E R = s ∧
      table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = W.step s

/-- **F. Just the quantum things.** If all demands but the last are met, then one thing is a quantum thing
with `N` levels for some `N` from two on, there are `N` times `N` less one questions, and a step is half a
trade. -/
def JustTheQuantumThings : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q), (∀ i, i ≠ 8 → Demand W i) →
    ∃ N, 2 ≤ N ∧ Fintype.card Q + 1 = N ^ 2 ∧ QuantumThingsHalfTraded N W

/-- **G. Each of them.** For each `N` from two on there are full lists of questions, and for each of these
there is a world in which one thing can be in just the ways that density matrices give, and in which all
demands but the last are met. -/
def EachOfThem : Prop :=
  ∀ N, 2 ≤ N → (∃ E : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ, FullList E) ∧
    ∀ (Q : Type) [Fintype Q] (E : Q → Matrix (Fin N) (Fin N) ℂ), FullList E →
      ∃ W : World Q, W.one = quantumWays E ∧ (∀ i, i ≠ 8 → Demand W i) ∧ QuantumThingsHalfTraded N W

/-- **Which things can be traded by halves?** Take any closed set of ways. There is a world whose things can
be in just these ways and in which all demands but the last are met, if and only if they are the ways of a
quantum thing with two levels or more, asked a full list of questions. (This follows from F and G.) -/
def JustThese : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (X : Set (Way Q)), IsClosed X →
    ((∃ W : World Q, W.one = X ∧ ∀ i, i ≠ 8 → Demand W i) ↔
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ X = quantumWays E)

/-- **H. The names leave two levels.** If the last demand is met as well, there are just two levels. -/
def NamesLeaveTwo : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q), (∀ i, Demand W i) →
    ∀ N, QuantumThingsHalfTraded N W → N = 2

/-- **I. None of the eight can go.** Whichever of the first eight demands is left out, there is a world that
meets all the others, the last one too, and whose things are no quantum things with any number of levels. -/
def NoneOfTheEight : Prop :=
  ∀ i : Fin 9, i ≠ 8 → ∃ (n : ℕ) (W : World (Fin (n + 1))),
    (∀ j, j ≠ i → Demand W j) ∧ ∀ N, ¬QuantumThingsHalfTraded N W

end HalfATrade
