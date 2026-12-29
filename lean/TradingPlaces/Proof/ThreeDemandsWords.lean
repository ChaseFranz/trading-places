import TradingPlaces.Proof.FourDemandsMoreWords

/-!
# Any two things can trade places in two equal steps, whatever else there is: three demands
(part 5)

This file holds no proof. It says what is claimed. It was saved before any proof of it was begun.

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

*What is new against the four demands.* There one begins with things that are each on their own, and what is
said of the trade is asked of the ways one begins with. So a fourth demand had to see to it that these ways
are many enough. Here nothing is said of the beginning. Things can be there alone or in groups of any size,
in any ways whatever. And what is said of the trade is asked of any two things that are each on their own,
however they came to be as they are. Then three demands are left, and each of them is a part of the
sentence:

* *can ..., whatever else there is*: whatever comes about, all answers come by chance;
* *in two equal steps*: two steps are the trade;
* *trade places*: where a trade changes nothing, a step changes nothing either.

A question whose answer is told by the others does no harm now. So the lists of questions need not be tidy.
-/

namespace HalfATrade

open Matrix
open Levels
open scoped ComplexOrder

variable {Q : Type*}

/-! ## What is given, and what can come about -/

/-- **What is there at the beginning, and a step of two.** `groups n` holds the ways in which `n` of the
things can be there together at the beginning: any ways whatever, and as many or as few as one likes.
`groups 1` are the ways in which a single thing can be there. `step` tells how likely each pair of answers
of two things is after a step from how likely each pair was before it, by sums with fixed numbers. -/
structure Beginning (Q : Type*) where
  groups : (n : ℕ) → Set (Row Q n)
  step : Both Q →ₗ[ℝ] Both Q

/-- **Two groups side by side.** What the one answers tells nothing of the other. -/
def sideBySideRows {n m : ℕ} (w : Row Q n) (v : Row Q m) : Row Q (n + m) := fun y a =>
  w (fun i => y (Fin.castAdd m i)) (fun i => a (Fin.castAdd m i)) *
    v (fun j => y (Fin.natAdd n j)) (fun j => a (Fin.natAdd n j))

/-- **What can come about.** A group is there from the beginning; two groups are put side by side; any two
of the things take a step, whatever else there is; a toss decides between two ways that can come about; one
of the things is asked, and one goes by what it answers. All this in any order and as often as one likes. -/
inductive CanComeAbout (W : Beginning Q) : (n : ℕ) → Row Q n → Prop
  | there {n : ℕ} {w : Row Q n} (h : w ∈ W.groups n) : CanComeAbout W n w
  | beside {n m : ℕ} {w : Row Q n} {v : Row Q m} (hw : CanComeAbout W n w) (hv : CanComeAbout W m v) :
      CanComeAbout W (n + m) (sideBySideRows w v)
  | step {n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : CanComeAbout W n w) :
      CanComeAbout W n (stepAmong W.step i j w)
  | toss {n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : CanComeAbout W n w)
      (hv : CanComeAbout W n v) : CanComeAbout W n (tossRow c w v)
  | heard {n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : CanComeAbout W (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      CanComeAbout W n fun x a => andTheOneAt i w q b x a / m

/-- The way of a single thing, read off from a group of one. -/
def byItself (w : Row Q 1) : Way Q := fun q b => w (fun _ => q) (fun _ => b)

/-! ## The demands -/

/-- **What is asked.**

0. *By chance, whatever happens.* Whatever can come about, all answers come by chance.
1. *Two steps are the trade,* for any two things that are each on their own, however they came to be as
   they are.
2. *Nothing to trade, nothing happens.* If a toss has settled which of two things is in the one way and
   which in the other, and nobody knows how it fell, a trade changes nothing, and neither does a step. -/
def AsksOfAny (W : Beginning Q) : Fin 3 → Prop
  | 0 => ∀ (n : ℕ) (w : Row Q n), CanComeAbout W n w → ChancesOfRow w
  | 1 => ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      W.step (W.step (onTheirOwn (byItself v) (byItself w))) = onTheirOwn (byItself w) (byItself v)
  | 2 => ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      W.step (eitherWay (byItself v) (byItself w)) = eitherWay (byItself v) (byItself w)

/-- **There is something to tell.** A single thing can be in more than one way. -/
def MoreThanOneWay (W : Beginning Q) : Prop :=
  ∃ v w, CanComeAbout W 1 v ∧ CanComeAbout W 1 w ∧ v ≠ w

/-! ## The claims -/

/-- **A list of questions that tells all.** Each question has a matrix. Neither the matrix of yes nor that
of no is below nought. And all matrices are made of the matrix one and the matrices of the questions. (This
is a full list, but that some of its questions may be told by the others.) -/
structure TellsAll {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) : Prop where
  not_below : ∀ q a, (answer E q a).PosSemidef
  enough : ⊤ ≤ Submodule.span ℂ (Set.range (withOne E))

/-- **A step is half the trade:** it does to the tables of all Hermitian matrices what half the trade does
to these matrices. -/
def StepIsHalfTheTrade {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (T : Both Q →ₗ[ℝ] Both Q) : Prop :=
  ∀ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian →
    T (table E R) = table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ)

/-- **Three demands are enough.** If the three demands are met, for a finite list of questions, and if a
thing can be in more than one way, then there are a number `N`, two or more, and a list of questions for
quantum things with `N` levels that tells all, such that a step is half the trade, and for each `n`: what can
come about for `n` of the things comes as near as one likes to each way in which `n` such quantum things can
be together, and to no other. -/
def ThreeAreEnough : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), (∀ i, AsksOfAny W i) → MoreThanOneWay W →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumRows E n

/-- **Just these.** The three demands are met, and a thing can be in more than one way, if and only if there
are a number `N`, two or more, and a list of questions for quantum things with `N` levels that tells all,
such that a step is half the trade, all groups that are there at the beginning are in ways in which so many
of these quantum things can be together, and a thing can be in more than one way. And for each `N` from two
on there are a full list of questions and such things that can be together in all these ways. -/
def JustTheseBeginnings : Prop :=
  (∀ (Q : Type) [Fintype Q] (W : Beginning Q),
    ((∀ i, AsksOfAny W i) ∧ MoreThanOneWay W) ↔
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
        (∀ n, W.groups n ⊆ quantumRows E n) ∧ MoreThanOneWay W) ∧
  ∀ N, 2 ≤ N → ∃ E : Fin (N * N - 1) → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
    ∃ W : Beginning (Fin (N * N - 1)), (∀ i, AsksOfAny W i) ∧ MoreThanOneWay W ∧
      StepIsHalfTheTrade E W.step ∧ ∀ n, {w | CanComeAbout W n w} = quantumRows E n

/-- **None of the three can go.** Whichever of the three is left out, there are things with three questions,
as many as a quantum bit has, that meet the two others and can be in more than one way, and the ways of one
of them are not all among those of a quantum thing that is asked a list which tells all, with no number of
levels. -/
def NoneOfTheThree : Prop :=
  ∀ i : Fin 3, ∃ W : Beginning (Fin 3), (∀ j, j ≠ i → AsksOfAny W j) ∧ MoreThanOneWay W ∧
    ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧
      ∀ w, CanComeAbout W 1 w → byItself w ∈ quantumWays E

/-- **Things of things are things.** Let the three demands be met, and let a thing be in more than one way.
Take any number of the things as one, one at least, in the ways that can come about. That is again a kind of
thing that meets the three demands and can be in more than one way, with a step of its own. -/
def GroupsAreThings : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) → MoreThanOneWay W →
    ∀ n, 1 ≤ n → ∃ V : Beginning (OfSeveral Q n),
      V.groups 1 = {v | ∃ w, CanComeAbout W n w ∧ byItself v = severalAsOne w} ∧
        (∀ i, AsksOfAny V i) ∧ MoreThanOneWay V

/-- **If yes and no are only names, the quantum bit is left.** Let the three demands be met, and let a thing
be in more than one way. Whatever can come about for one thing, let the same with yes and no changed over
come about as well, or something as near to it as one likes. Then there are two levels. -/
def NamesLeaveTwoLevels : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), (∀ i, AsksOfAny W i) → MoreThanOneWay W →
    (∀ w : Row Q 1, CanComeAbout W 1 w →
      (fun x a => w x fun i => !a i) ∈ closure {v : Row Q 1 | CanComeAbout W 1 v}) →
    ∀ N (E : Q → Matrix (Fin N) (Fin N) ℂ), TellsAll E →
      (∀ n, closure {w | CanComeAbout W n w} = quantumRows E n) → N = 2

end HalfATrade
