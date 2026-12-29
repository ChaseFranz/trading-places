import TradingPlaces.Proof.ThreeDemandsGroupsLists
import TradingPlaces.Proof.FourDemandsSeveralRim

/-!
# Three demands: things of things are things (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is *things of things* in step 12 of the argument by hand (a note that is not here). The words
are in `ThreeDemandsWords.lean` and were saved before any proof was begun.

What is proved here, in plain words:

* `groups_are_things_of` (the claim `GroupsAreThings`), **with the claim `ThreeAreEnough` taken as
  given**: let the three demands be met, for a finite list of questions, one at least, and let a
  thing be in more than one way. Take any number of the things as one, one at least, in the ways
  that can come about. That is again a kind of thing that meets the three demands and can be in more
  than one way, with a step of its own.
* `groups_are_quantum_of`: the same, and what kind of thing it is: `n` quantum things with `N`
  levels each, taken as one, are a quantum thing with `N ^ n` levels that is asked the questions
  side by side. And each step will do that is half the trade of two such things.

The way: what comes about for `n` things comes as near as one likes to each way of `n` quantum
things, and to no other. Taken as one these are a quantum thing with `N ^ n` levels, and the
questions to the group tell all about it (`tellsAll_severalList`). As a step take a linear map that
is half the trade of two groups on the tables of Hermitian matrices. Then the way back from quantum
things to the three demands does the rest.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped ComplexOrder

namespace Three

section OneByOne

variable {Q : Type*} [Nonempty Q]

/-- **Groups of `n` of the things, one by one.** At the beginning there is a single group of `n`
things, taken as one, in any way that can come about for `n` of the things. (So many such groups can
be put side by side, but no two of them are bound together at the beginning.) `T` is the step of two
groups. -/
def groupsOneByOne (W : Beginning Q) (n : ℕ)
    (T : Both (OfSeveral Q n) →ₗ[ℝ] Both (OfSeveral Q n)) : Beginning (OfSeveral Q n) where
  groups
    | 1 => {v | ∃ w, CanComeAbout W n w ∧ byItself v = severalAsOne w}
    | _ => ∅
  step := T

/-- A group of `n` things in a way that can come about for `n` of the things, as a group of one. -/
theorem one_group_there (W : Beginning Q) {n : ℕ}
    (T : Both (OfSeveral Q n) →ₗ[ℝ] Both (OfSeveral Q n)) {w : Row Q n} (hw : CanComeAbout W n w) :
    CanComeAbout (groupsOneByOne W n T) 1 (rowOfOne (severalAsOne w)) :=
  .there (show _ ∈ {v | ∃ w, CanComeAbout W n w ∧ byItself v = severalAsOne w} from ⟨w, hw, rfl⟩)

end OneByOne

section Two

variable {Q : Type} [Nonempty Q] {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}

/-- **A group can be in more than one way.** Conditions: the list tells all, for two levels or more;
the group has one thing at least; and what can come about for `n` of the things comes as near as one
likes to each way of `n` quantum things, and to no other. Then there are two ways that can come
about for the `n` things and that differ in what they tell of the group. -/
theorem group_in_two_ways (hE : TellsAll E) (hN : 2 ≤ N) (hn : 1 ≤ n)
    (hc : closure {w | CanComeAbout W n w} = quantumRows E n) :
    ∃ w w', CanComeAbout W n w ∧ CanComeAbout W n w' ∧ severalAsOne w ≠ severalAsOne w' := by
  by_contra hno
  obtain ⟨r, s, hr, hs, h1⟩ := two_ways (tellsAll_severalList hE n) (two_le_pow hN hn)
  have h2 : (severalAsOne '' {w | CanComeAbout W n w}).Subsingleton := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    exact by_contra fun h => hno ⟨w, w', hw, hw', h⟩
  have h3 := h2.closure
  rw [closure_several hc] at h3
  exact h1 (h3 ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩)

end Two

end Three

open Three

/-- **Groups are quantum things, if three demands are enough.** Given is the claim `ThreeAreEnough`.
Take a finite list of questions, one at least, and any beginning for which the three demands are met
and a thing can be in more than one way. Then there are a number `N` of levels, two or more, and a
list `E` of questions for quantum things with `N` levels that tells all, such that a step is half
the trade, what can come about for `n` of the things comes as near as one likes to each way of `n`
such quantum things and to no other, for each `n`, and for each `n` from one on this holds: the list
of questions to groups of `n` things tells all about quantum things with `N ^ n` levels; there is a
step of two groups that is half the trade of two such things; and with each such step the groups of
`n` things, one by one, in the ways that can come about, meet the three demands and can be in more
than one way. -/
theorem groups_are_quantum_of (h : ThreeAreEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) →
      MoreThanOneWay W → ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧
        StepIsHalfTheTrade E W.step ∧ (∀ n, closure {w | CanComeAbout W n w} = quantumRows E n) ∧
          ∀ n, 1 ≤ n → TellsAll (severalList E n) ∧
            (∃ T, StepIsHalfTheTrade (severalList E n) T) ∧
              ∀ T, StepIsHalfTheTrade (severalList E n) T →
                (∀ i, AsksOfAny (groupsOneByOne W n T) i) ∧
                  MoreThanOneWay (groupsOneByOne W n T) := by
  intro Q _ _ W hW hm
  obtain ⟨N, hN, E, hE, hT, hc⟩ := h Q W hW hm
  refine ⟨N, hN, E, hE, hT, hc, fun n hn => ?_⟩
  have hF := tellsAll_severalList hE n
  refine ⟨hF, exists_step_of_tells hF (two_le_pow hN hn), fun T hT' => ⟨?_, ?_⟩⟩
  · refine quantum_beginnings_meet_the_three hF.not_below hT' fun m v hv => ?_
    rcases m with _ | _ | m
    · exact absurd hv (Set.notMem_empty v)
    · obtain ⟨w, hw, h1⟩ := hv
      exact one_group_mem ((hc n).subset (subset_closure hw)) h1
    · exact absurd hv (Set.notMem_empty v)
  · obtain ⟨w, w', hw, hw', h1⟩ := group_in_two_ways hE hN hn (hc n)
    exact ⟨_, _, one_group_there W T hw, one_group_there W T hw', fun h2 =>
      h1 (rowOfOne_injective h2)⟩

/-- **Things of things are things, if three demands are enough.** Given is the claim
`ThreeAreEnough`. Let the three demands be met, for a finite list of questions, one at least, and
let a thing be in more than one way. Take any number of the things as one, one at least, in the ways
that can come about by putting groups side by side, by steps of any two, by tosses, and by asking
some of the things. What the group can be asked is a question each for some of them, one at least,
and yes stands for: each one who is asked says yes. Then this is again a kind of thing that meets
the three demands and can be in more than one way, with a step of its own. -/
theorem groups_are_things_of (h : ThreeAreEnough) : GroupsAreThings := by
  intro Q _ _ W hW hm n hn
  obtain ⟨N, -, E, -, -, -, h1⟩ := groups_are_quantum_of h Q W hW hm
  obtain ⟨-, ⟨T, hT⟩, h2⟩ := h1 n hn
  exact ⟨groupsOneByOne W n T, rfl, h2 T hT⟩

end HalfATrade
