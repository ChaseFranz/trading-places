import TradingPlaces.Proof.AnyNumberSettled
import TradingPlaces.Proof.FourDemandsGathered
import TradingPlaces.Proof.FourDemandsGatheredOffRim
import TradingPlaces.Proof.FourDemandsBackKinds
import TradingPlaces.Proof.FourDemandsNames
import TradingPlaces.Proof.FourDemandsSeveralGroups
import TradingPlaces.Proof.FourDemandsSeveralOwnStep
import TradingPlaces.Proof.FourDemandsSeveralTower
import TradingPlaces.Proof.FourDemandsWorldsBeyond
import TradingPlaces.Proof.FourDemandsWorldsNone

/-!
# Any two things can trade places in two equal steps, whatever else there is: four demands,
all of it (part 5)

Here the parts of the proof are joined. The words are those of `FourDemandsWords.lean` and
`FourDemandsMoreWords.lean`. They were saved before any proof of them was begun.

* `four_demands_are_enough` (claim S, in `FourDemandsGathered.lean`).
* `everything_comes_about` (claim T).
* `just_these_kinds` (claim U).
* `none_of_the_four_can_go` (claim V, in `FourDemandsWorldsNone.lean`).
* `things_of_things_are_things` (claim W, in `FourDemandsSeveralFree.lean`).
* `no_number_is_enough` (claim X, in `FourDemandsWorldsBeyond.lean`).
* `names_leave_the_bit` (claim Y).

Beyond the claims: `wholes_are_quantum_things` and `however_wholes_are_grouped` below, and
`settled_but_for_coordinates` (in `FourDemandsSeveralSettled.lean`).
-/

namespace HalfATrade

open Matrix
open Levels
open Several

/-- **T. Everything comes about.** Take any kind of thing with a finite list of questions, one at
least, that meets the four demands. Then there are a number `N` of levels, two or more, and a full
list of questions, such that each way of one thing that is given is one of a quantum thing with `N`
levels, a step is half the trade, and for each `n`: what can come about for `n` of the things by
steps, by tosses and by asking some of them comes as near as one likes to each way in which `n` such
quantum things can be together, and to no other. -/
theorem everything_comes_about : EverythingComesAbout :=
  everything_comes_about_of whatever_else_there_is

/-- **U. Just these.** For a finite list of questions, one at least: the four demands are met if
and only if each question asks for something of its own and the things are quantum things, half
traded, with some number of levels from two on. And for each number of levels from two on and each
full list of questions there is such a kind that has all the ways of a quantum thing. -/
theorem just_these_kinds : JustTheseKinds := just_these_kinds_of four_demands_are_enough

/-- **Y. If yes and no are only names, the quantum bit is left.** For a kind of thing with a finite
list of questions, one at least, that meets the four demands, and whose ways that can come about
stay such ways, as near as one likes, if yes and no are changed over: there are three questions.
And there is such a kind with three questions. -/
theorem names_leave_the_bit : NamesLeaveTheBit := names_leave_the_bit_of everything_comes_about

/-- **Several of them, taken as one, are all of a quantum thing.** Take any kind of thing with a
finite list of questions, one at least, that meets the four demands. Then there are a number `N` of
levels, two or more, and a full list `E` of questions with which the things are quantum things,
half traded, and for each number `n`: what can come about for `n` of the things, taken as one, the
rim counted in, are just the ways of one quantum thing with `N ^ n` levels that is asked the full
list `severalList E n`. And there is one step with which both these ways and those without the rim
make a kind of thing that meets the four demands. -/
theorem wholes_are_quantum_things :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
        ∀ n, closure (severalAsOne '' {w : Row Q n | ComesAbout K n w}) =
            quantumWays (severalList E n) ∧
          ∃ K' K'' : KindOfThing (OfSeveral Q n), K'.step = K''.step ∧
            (K'.ways = severalAsOne '' {w | ComesAbout K n w} ∧
              HalfTradedAs (severalList E n) K' ∧ ∀ i, Asks K' i) ∧
            K''.ways = closure (severalAsOne '' {w | ComesAbout K n w}) ∧
              HalfTradedAs (severalList E n) K'' ∧ ∀ i, Asks K'' i :=
  several_with_the_rim whatever_else_there_is

/-- **However they are grouped.** Take any kind of thing with a finite list of questions, one at
least, that meets the four demands, and wholes of `n + 1` of the things. There is a step for wholes
with which they meet the four demands and with which for each `m` it comes to the same, the rim
counted in: what can come about for `m` wholes by steps of wholes, tosses and asking wholes, and
what can come about for the `m * (n + 1)` single things by steps of single things, tosses and
asking single things. -/
theorem however_wholes_are_grouped :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) → ∀ n : ℕ,
      ∃ K' : KindOfThing (OfSeveral Q (n + 1)),
        K'.ways = severalAsOne '' {w | ComesAbout K (n + 1) w} ∧ (∀ i, Asks K' i) ∧ ∀ m : ℕ,
          closure (severalAsOne '' {v : Row (OfSeveral Q (n + 1)) m | ComesAbout K' m v}) =
            (fun x o => x (singly o)) ''
              closure (severalAsOne ''
                {w : Row Q (m * (n + 1)) | ComesAbout K (m * (n + 1)) w}) :=
  however_grouped whatever_else_there_is

end HalfATrade
