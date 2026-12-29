import TradingPlaces.Proof.FourDemandsSettled
import TradingPlaces.Proof.ThreeDemandsJust
import TradingPlaces.Proof.ThreeDemandsJustLetIn
import TradingPlaces.Proof.ThreeDemandsNone
import TradingPlaces.Proof.ThreeDemandsNames
import TradingPlaces.Proof.ThreeDemandsNamesEven
import TradingPlaces.Proof.ThreeDemandsNoneAmong
import TradingPlaces.Proof.ThreeDemandsNoneEach
import TradingPlaces.Proof.ThreeDemandsNoneNumber
import TradingPlaces.Proof.ThreeDemandsNoneTwo

/-!
# Three demands are enough: all of it (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is. What a
whole trade leaves as it is, a step leaves as it is, too.** The second half belongs to it: without
it dice with four faces do the same.

Here the parts of the proof are joined. The words are those of `ThreeDemandsWords.lean`. They were
saved before any proof of them was begun.

* `three_demands_are_enough`: just the quantum things are left, for any number of them.
* `just_these_beginnings`: it goes both ways, and each number of levels from two on occurs.
* `none_of_the_three_can_go` (in `ThreeDemandsNone.lean`).
* `names_leave_two_levels` (in `ThreeDemandsNames.lean`).

Beyond the words:

* `third_demand_for_all_pairs` and `second_demand_for_all_pairs` (in `ThreeDemandsNoneNothing.lean`):
  if all goes by chance, the demands on the trade say the same of any two things that come about
  together, whether each is on its own or not. So the sentence can be taken at its word.
* `groups_of_two_are_enough` (in `ThreeDemandsNoneTwo.lean`) and `no_number_is_enough_for_three` (in
  `ThreeDemandsNoneNumber.lean`): two at a time are enough, if each question asks for something of
  its own and there are single things only at the beginning; but no number is enough for how many
  things are used in all.
* `only_more_levels`, `nothing_else`, `nothing_else_if_tidy`: what can be let in at the beginning
  without breaking a demand.
-/

namespace HalfATrade

open Matrix
open Levels

/-- **Three demands are enough.** Let whatever can come about come by chance, let two steps be the
trade for any two things that are each on their own, and let a step change nothing where a toss has
settled which of the two is in which way. Let there be a finite list of questions, and let a thing be
in more than one way. Then there are a number `N`, two or more, and a list of questions for quantum
things with `N` levels that tells all, such that a step is half the trade, and for each `n`: what can
come about for `n` of the things comes as near as one likes to each way in which `n` such quantum
things can be together, and to no other. -/
theorem three_demands_are_enough : ThreeAreEnough := three_are_enough_of whatever_else_there_is

/-- **Just these.** The three demands are met, and a thing can be in more than one way, if and only if
there are a number `N`, two or more, and a list of questions for quantum things with `N` levels that
tells all, such that a step is half the trade, all groups that are there at the beginning are in ways
in which so many of these quantum things can be together, and a thing can be in more than one way. And
for each `N` from two on there are a full list of questions and such things that can be together in
all these ways. -/
theorem just_these_beginnings : JustTheseBeginnings :=
  just_these_beginnings_of three_demands_are_enough

/-- **Only more levels can be let in.** Take a finite list of questions and two beginnings with the
same step, the second with all groups of the first. Let the three demands be met with the second, and
let one thing be in more than one way already with the first. Then both are quantum things, with `N`
levels and with `N'`, two or more, `N` not above `N'`, and the first are the second, kept to some of
their levels. -/
theorem only_more_levels : ∀ (Q : Type) [Fintype Q] (W W' : Beginning Q),
    W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) → MoreThanOneWay W →
      (∀ i, AsksOfAny W' i) → ∃ N N', 2 ≤ N ∧ N ≤ N' ∧ ∃ (E : Q → Matrix (Fin N) (Fin N) ℂ)
        (E' : Q → Matrix (Fin N') (Fin N') ℂ) (V : Matrix (Fin N') (Fin N) ℂ),
          TellsAll E ∧ TellsAll E' ∧ StepIsHalfTheTrade E W.step ∧ StepIsHalfTheTrade E' W.step ∧
            Vᴴ * V = 1 ∧ (∀ q, E q = Vᴴ * E' q * V) ∧
              (∀ n, closure {w | CanComeAbout W n w} = quantumRows E n) ∧
                ∀ n, closure {w | CanComeAbout W' n w} = quantumRows E' n :=
  only_more_levels_of three_demands_are_enough

/-- **Nothing else can be let in, if no more is told.** Take a finite list of questions and two
beginnings with the same step, the second with all groups of the first. Let the three demands be met
with the second, let one thing be in more than one way already with the first, and let each way of one
thing that can come about with the second be made, by sums and factors, of ways that can come about
with the first. Then for any number of things what can come about is the same with both, the rim
counted in. -/
theorem nothing_else : ∀ (Q : Type) [Fintype Q] (W W' : Beginning Q),
    W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) → MoreThanOneWay W →
      (∀ i, AsksOfAny W' i) →
        (∀ v, CanComeAbout W' 1 v → v ∈ Submodule.span ℝ {w | CanComeAbout W 1 w}) →
          ∀ n, closure {w | CanComeAbout W' n w} = closure {w | CanComeAbout W n w} :=
  nothing_else_of three_demands_are_enough

/-- **Nothing else can be let in, if the list was tidy.** Take a finite list of questions, one at
least, and two beginnings with the same step, the second with all groups of the first. Let the three
demands be met with the second, and let each question ask for something of its own already with the
first. Then for any number of things what can come about is the same with both, the rim counted in. -/
theorem nothing_else_if_tidy : ∀ (Q : Type) [Fintype Q] [Nonempty Q]
    (W W' : Beginning Q), W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) →
      (∀ i, AsksOfAny W' i) →
        (∀ q, ∃ v w, CanComeAbout W 1 v ∧ CanComeAbout W 1 w ∧ byItself v q ≠ byItself w q ∧
          ∀ p, p ≠ q → byItself v p = byItself w p) →
            ∀ n, closure {w | CanComeAbout W' n w} = closure {w | CanComeAbout W n w} :=
  nothing_else_if_tidy_of three_demands_are_enough

end HalfATrade
