import TradingPlaces.Proof.AnyNumberWords
import TradingPlaces.Proof.JustQuantumWords

/-!
# Any two things can trade places in two equal steps, whatever else there is: four demands (part 5)

This file holds no proof. It says what is claimed. It was saved before any proof of it was begun.

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

*What is new here.* In parts 1 to 4 it is asked in which ways two things, or any number of them,
can be together, and several demands speak of these ways: any way of some goes with any way of one more;
when one has answered, the others are still such things; a toss may decide between two ways. Here nothing
of that kind is asked. All that is given is the ways of *one* thing and a step of two. One begins with any
number of things, each on its own. Then any two of them take a step, again and again, and what is asked is
only that all answers still come by chance. That is what the word *can* stands for in the sentence, and
*whatever else there is* says that there can be any number of things.

*What is claimed.* Each way of one thing is a way of a quantum thing, and a step is half the trade. And
what can come about by steps, by tosses and by asking some of the things comes as near as one likes to each
way in which so many quantum things can be together, and to no other.

The words for quantum things (density matrix, full list of questions, chances, table, half the trade) are
those of `HalfATradeLevels.lean`, `JustQuantumWords.lean` and `AnyNumberWords.lean`.
-/

namespace HalfATrade

open Matrix
open Levels

variable {Q : Type*}

/-! ## What is given -/

/-- **A kind of thing, and a step of two.** `ways` holds the ways in which one thing can be: how likely it
says yes, and how likely no, to each question. `step` tells how likely each pair of answers of two things
is after a step from how likely each pair was before it, by sums with fixed numbers. (So a step goes along
with tosses.) -/
structure KindOfThing (Q : Type*) where
  ways : Set (Way Q)
  step : Both Q →ₗ[ℝ] Both Q

/-- **Things that are each on their own.** The one at `i` is in the way `x i`, and no answer tells anything
of the others. -/
def allApart {n : ℕ} (x : Fin n → Way Q) : Row Q n := fun y a => ∏ i, x i (y i) (a i)

/-- **A step of two among others.** Whatever the others are asked and answer, the two at `i` and `j` do
what the step does, by the same sums. The others do nothing. -/
def stepAmong {n : ℕ} (step : Both Q →ₗ[ℝ] Both Q) (i j : Fin n) (w : Row Q n) : Row Q n :=
  fun y a => step (theTwoAt w i j y a) (y i) (a i) (y j) (a j)

/-- **What comes of steps.** One begins with any number of things, each on its own in one of its ways. Then
any two of them take a step, then again any two, as often as one likes. -/
inductive ComesOfSteps (K : KindOfThing Q) {n : ℕ} : Row Q n → Prop
  | apart (x : Fin n → Way Q) (h : ∀ i, x i ∈ K.ways) : ComesOfSteps K (allApart x)
  | step {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : ComesOfSteps K w) :
      ComesOfSteps K (stepAmong K.step i j w)

/-- **A toss has settled which is which:** the one is in the way `x` and the other in the way `y`, or the
other way round, at even odds, and nobody knows how the toss fell. A trade changes nothing here. -/
noncomputable def eitherWay (x y : Way Q) : Both Q := toss (1 / 2) (onTheirOwn x y) (onTheirOwn y x)

/-! ## The demands -/

/-- **What is asked.**

0. *By chance, whatever happens.* Begin with any number of things, each on its own, and let any two of
   them take a step, then again any two, as often as one likes. All answers still come by chance.
1. *Questions.* Each question asks for something of its own: two ways differ in this question alone.
2. *Two steps are the trade,* for any two things that are each on their own.
3. *Nothing to trade, nothing happens.* If a toss has settled which of the two is in the way `x` and which
   in the way `y`, a trade changes nothing, and neither does a step. (With `x` and `y` the same: two that
   are alike are left as they are.) -/
def Asks (K : KindOfThing Q) : Fin 4 → Prop
  | 0 => ∀ (n : ℕ) (w : Row Q n), ComesOfSteps K w → ChancesOfRow w
  | 1 => ∀ q, ∃ x ∈ K.ways, ∃ y ∈ K.ways, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p
  | 2 => ∀ x ∈ K.ways, ∀ y ∈ K.ways, K.step (K.step (onTheirOwn x y)) = onTheirOwn y x
  | 3 => ∀ x ∈ K.ways, ∀ y ∈ K.ways, K.step (eitherWay x y) = eitherWay x y

/-! ## The claims -/

/-- **Quantum things, half traded.** Each way of one thing is one of a quantum thing with `N` levels that is
asked the questions with the matrices `E`, and a step does what half the trade does. (There may be fewer
ways than a quantum thing has.) -/
def HalfTradedAs {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (K : KindOfThing Q) : Prop :=
  K.ways ⊆ quantumWays E ∧
    ∀ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian →
      K.step (table E R) = table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ)

/-- **S. Four demands are enough.** If the four demands are met, for a finite list of questions, one at
least, then for some number `N`, two or more, and some full list of questions the things are quantum things
with `N` levels, and a step is half the trade. -/
def FourAreEnough : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K

/-- **What can come about:** by steps of any two, by a toss that decides between two things that can come
about, and by asking one of the things and going by what it answers. One begins with things that are each on
their own. -/
inductive ComesAbout (K : KindOfThing Q) : (n : ℕ) → Row Q n → Prop
  | apart {n : ℕ} (x : Fin n → Way Q) (h : ∀ i, x i ∈ K.ways) : ComesAbout K n (allApart x)
  | step {n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : ComesAbout K n w) :
      ComesAbout K n (stepAmong K.step i j w)
  | toss {n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : ComesAbout K n w)
      (hv : ComesAbout K n v) : ComesAbout K n (tossRow c w v)
  | heard {n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : ComesAbout K (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      ComesAbout K n fun x a => andTheOneAt i w q b x a / m

/-- **T. Everything comes about.** The same, and for each `n`: what can come about for `n` of the things
comes as near as one likes to each way in which `n` quantum things can be together that are asked these
questions, and to no other. -/
def EverythingComesAbout : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
      ∀ n, closure {w | ComesAbout K n w} = quantumRows E n

/-- **U. Just these.** A kind of thing with a finite list of questions, one at least, meets the four demands
if and only if each question asks for something of its own and the things are quantum things, half traded,
with some number of levels from two on. And for each number `N` from two on and each full list of questions
there is such a kind that has all the ways of a quantum thing. -/
def JustTheseKinds : Prop :=
  (∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) ↔
    Asks K 1 ∧ ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K) ∧
  ∀ N, 2 ≤ N → ∀ (Q : Type) [Fintype Q] (E : Q → Matrix (Fin N) (Fin N) ℂ), FullList E →
    ∃ K : KindOfThing Q, K.ways = quantumWays E ∧ HalfTradedAs E K ∧ ∀ i, Asks K i

/-- **V. None of the four can go.** Whichever of the four is left out, there is a kind of thing that meets
the three others and whose ways are not those of a quantum thing asked a full list of questions, with no
number of levels, not even some of them. -/
def NoneOfTheFour : Prop :=
  ∀ i : Fin 4, ∃ (d : ℕ) (K : KindOfThing (Fin (d + 1))), (∀ j, j ≠ i → Asks K j) ∧
    ¬∃ (N : ℕ) (E : Fin (d + 1) → Matrix (Fin N) (Fin N) ℂ), FullList E ∧ K.ways ⊆ quantumWays E

/-! ## Things of things -/

/-- **What `n` things can be asked if they are taken as one.** For some of them, one at least, a question
each. *Yes* stands for: each one who is asked says yes. -/
def OfSeveral (Q : Type*) (n : ℕ) := {o : Fin n → Option Q // ∃ i, o i ≠ none}

/-- How likely it is that each one who is asked says yes. (Those who are not asked are written down as if
they were asked some question or other and nobody had listened.) -/
noncomputable def allSayYes [Nonempty Q] {n : ℕ} (w : Row Q n) (o : Fin n → Option Q) : ℝ :=
  ∑ a : Fin n → Bool, if ∀ i, (o i).isSome → a i = true then
    w (fun i => (o i).getD (Classical.arbitrary Q)) a else 0

/-- **Several things taken as one:** how likely each answer to each of these questions is. -/
noncomputable def severalAsOne [Nonempty Q] {n : ℕ} (w : Row Q n) : Way (OfSeveral Q n) :=
  fun o b => if b then allSayYes w o.1 else 1 - allSayYes w o.1

/-- **W. Things of things are things.** Take any number of the things as one, one at least, in the ways that
can come about. That is again a kind of thing that meets the four demands, with a step of its own. -/
def SeveralAreAThing : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) → ∀ n, 1 ≤ n →
    ∃ K' : KindOfThing (OfSeveral Q n), K'.ways = severalAsOne '' {w | ComesAbout K n w} ∧
      ∀ i, Asks K' i

end HalfATrade
