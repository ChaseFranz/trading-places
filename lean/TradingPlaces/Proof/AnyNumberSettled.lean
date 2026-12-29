import TradingPlaces.Proof.AnyNumberAlgebra
import TradingPlaces.Proof.AnyNumberFromDemands
import TradingPlaces.Proof.AnyNumberFromList
import TradingPlaces.Proof.AnyNumberSomeOfThem
import TradingPlaces.Proof.AnyNumberThingsFollow
import TradingPlaces.Proof.AnyNumberClosedWays
import TradingPlaces.Proof.AnyNumberNoneCanGo
import TradingPlaces.Proof.AnyNumberDieSettled

/-!
# Any two things can trade places in two equal steps, whatever else there is: all of it
(part 4)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Here the parts of the proof are joined. The words are those of `AnyNumberWords.lean`. They were
saved before any proof of them was begun.

* `whatever_else_there_is` (claim O): the eight demands, read for any number of things, leave just
  the ways of any number of quantum things, the rim counted in, and a step is half the trade.
* `whatever_else_and_asked` (claim N): the same if the others are still such things whatever the one
  was asked. (It comes out of claim O, but has a shorter proof of its own.)
* `AnyNumber.any_number_meets_it` (claim P, in `AnyNumberSomeOfThem.lean`): any number of quantum
  things with any number of levels from two on meet all of it.
* `just_these_any_number` (claim R): both ways round.
* `none_of_the_eight_can_go` (in `AnyNumberNoneCanGo.lean`): whichever of the eight demands is
  left out, other things can meet the rest, any number of them.
* `alike_needed` (in `AnyNumberDieSettled.lean`): the last demand has to speak of things that are
  alike if only in their odds. With *surely alike* in its place dice with four faces pass.
* `things_of_things_come_out`: things of things are things. This need not be asked any more, if the
  ways in which two can be together hold their rim. Without that it can fail
  (`rim_is_needed` in `AnyNumberRimNeeded.lean` (not here)).

*How it goes.* From the demands on one and two of the things come the number of levels, the
matrices and half the trade (`from_the_demands`, which rests on part 2). With as many
further things as one likes, one hand can do everything to one of them by itself, though only the
questions of the list are asked (`hand_from_the_list`). With one hand by itself and half the
trade of any two one comes as near as one likes to every way of quantum things, and no other way
can be there without a chance below nought (`all_reached`).
-/

namespace HalfATrade

open AnyNumber

/-- **O. Any two things can trade places in two equal steps, whatever else there is.** Take any
kind of thing with a finite list of questions, one at least, and let the eight demands of `Asked`
be met for any number of them. Then there are a number `N` of levels, two or more, and a full list
of questions for quantum things with `N` levels, such that for each `n` the ways in which `n` of
the things can be together are just those of `n` such quantum things, the rim counted in, and a
step of two is half the trade. -/
theorem whatever_else_there_is : TheListIsEnough := list_is_enough_of hand_from_the_list all_reached

/-- **N. The same, whatever is asked.** As claim O, with one more demand: the others are still such
things whatever yes-or-no question one could think of has been put to the one. -/
theorem whatever_else_and_asked : WhateverElse := whatever_else_of hand_whatever_asked all_reached

/-- **R. Just these.** Take a finite list of questions, one at least, and for each number of things
a set of ways that holds its rim. There is a step of two with which the eight demands are met if
and only if these are the ways of any number of quantum things with some number of levels, two or
more, that are asked some full list of questions. -/
theorem just_these_any_number : JustTheseRows :=
  just_these_rows_of whatever_else_there_is any_number_meets_it

/-- **Things of things are things: it comes out.** Let the eight demands be met for any number of
things, for a finite list of questions, one at least, and let the ways in which two can be together
hold their rim. Then things of things are things in the sense of part 3. -/
theorem things_of_things_come_out {Q : Type} [Fintype Q] [Nonempty Q] (M : Many Q)
    (h : ∀ i, Asked M i) (h2 : IsClosed (M.rows 2)) : ThingsOfThings ⟨M.one, M.two, M.step⟩ :=
  things_of_things_follow_of whatever_else_there_is M h h2

/-- **The others are still such things whatever is asked: this comes out, too,** if all sets of ways
hold their rim. The eight demands speak only of the questions of the list. -/
theorem whatever_is_asked_comes_out {Q : Type} [Fintype Q] [Nonempty Q] (M : Many Q)
    (h : ∀ i, Asked M i) (hc : ∀ n, IsClosed (M.rows n)) : StillWhateverAsked M :=
  whatever_asked_follows_of whatever_else_there_is M h hc

end HalfATrade
