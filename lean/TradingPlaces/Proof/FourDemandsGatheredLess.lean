import TradingPlaces.Proof.FourDemandsGathered

/-!
# Four demands are enough: how much of the first demand is used (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The first demand, *by chance, whatever happens*, asks three things of each row that comes of steps:
no chance is below nought, the chances add up to one, and how likely the answers of the others are
does not hang on what the one is asked. What of this is really used?

What is proved here, in plain words, for a finite list of questions, one at least:

* `by_chance_iff`: if the demands 1, 2 and 3 are met, then the first demand is met if and only if
  - in each way of one thing the chances of yes and of no add up to one,
  - after *one* step of *two* things that were each on their own, how likely an answer of the one
    is does not hang on what the other is asked, both ways round (`SteadyAtFirst`), and
  - no chance is ever below nought, for any number of things and any number of steps
    (`NeverBelow`).
* `less_is_enough`: so claim S holds with these three in the place of the first demand. In
  particular nobody needs to ask that the chances add up to one after a step.

Beside it, for use elsewhere: under the four demands two groups side by side come about
(`groups_come_about`), and so do the same things with other numbers (`other_numbers_come_about`).
-/

namespace HalfATrade

open Gather AnyNumber Matrix Levels

variable {Q : Type*} {K : KindOfThing Q}

/-- **Never below nought.** Begin with any number of things, each on its own, and let any two of
them take a step, again and again. No chance is below nought. -/
def NeverBelow (K : KindOfThing Q) : Prop :=
  ∀ (n : ℕ) (w : Row Q n), ComesOfSteps K w → ∀ y a, 0 ≤ w y a

/-- **What of the first demand is used.** Conditions: a finite list of questions, one at least;
each question asks for something of its own; two steps are the trade for two that are each on their
own; and if a toss has settled which of the two is in which way, a step changes nothing. Then the
first demand is met if and only if in each way of one thing the chances add up to one, after one
step of two that were each on their own how likely an answer of the one is does not hang on what
the other is asked, both ways round, and no chance of a row that comes of steps is below nought,
for any number of things. -/
theorem by_chance_iff [Fintype Q] [Nonempty Q] (d1 : Asks K 1) (d2 : Asks K 2) (d3 : Asks K 3) :
    Asks K 0 ↔ SteadyAtFirst K ∧ NeverBelow K := by
  constructor
  · exact fun d0 => ⟨steady_at_first d0, fun n w hw => (d0 n w hw).not_below⟩
  · rintro ⟨he, h0⟩ n w hw
    have h1 := steady_of_steps (keeps_sums he d1 d2 d3) he.one hw
    exact ⟨h0 n w hw, h1.2, h1.1⟩

/-- **Less is enough.** Take any kind of thing with a finite list of questions, one at least. Let
each question ask for something of its own, let two steps be the trade for two that are each on
their own, and let a step change nothing if a toss has settled which of the two is in which way. Of
the first demand ask only this: in each way of one thing the chances add up to one; after one step
of two that were each on their own, how likely an answer of the one is does not hang on what the
other is asked, both ways round; and no chance is ever below nought, whatever steps are taken by
any two of any number of things. Then for some number `N` of levels, two or more, and some full
list of questions each way of one thing is a way of a quantum thing, and a step does what half the
trade does. -/
theorem less_is_enough : ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q),
    SteadyAtFirst K → NeverBelow K → Asks K 1 → Asks K 2 → Asks K 3 →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K := by
  intro Q _ _ K he h0 d1 d2 d3
  refine four_demands_are_enough Q K fun i => ?_
  fin_cases i
  · exact (by_chance_iff d1 d2 d3).mpr ⟨he, h0⟩
  · exact d1
  · exact d2
  · exact d3

/-! ## For use elsewhere -/

/-- Under the four demands two groups side by side come about, if each of them does, at any places
that fill the row, each place once. (A finite list of questions, one at least.) -/
theorem groups_come_about [Fintype Q] [Nonempty Q] (h : ∀ i, Asks K i) {n m k : ℕ} {w : Row Q n}
    {u : Row Q m} (hw : ComesAbout K n w) (hu : ComesAbout K m u) (f : Fin n → Fin k)
    (g : Fin m → Fin k) (hfg : Fill f g) : ComesAbout K k (sideBySide f g w u) :=
  side_by_side_comes_about (fun _ _ hv => (chances_of_comesAbout h hv).add_up) hw hu f g hfg

/-- Under the four demands what comes about still comes about if the things are given other
numbers. (A finite list of questions, one at least.) -/
theorem other_numbers_come_about [Fintype Q] [Nonempty Q] (h : ∀ i, Asks K i) {n k : ℕ}
    {w : Row Q n} (hw : ComesAbout K n w) (e : Fin n ≃ Fin k) :
    ComesAbout K k fun y a => w (fun i => y (e i)) fun i => a (e i) :=
  numbered_anew (fun _ _ hv => (chances_of_comesAbout h hv).add_up) hw e

end HalfATrade
