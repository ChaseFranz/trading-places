import TradingPlaces.Proof.ThreeDemandsSettled
import TradingPlaces.Proof.ThreeDemandsGroupsAlike
import TradingPlaces.Proof.ThreeDemandsGroupsOwn
import TradingPlaces.Proof.ThreeDemandsGroupsTold

/-!
# Three demands: things of things are things, all of it (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Here the claim `ThreeAreEnough`, which the other files take as given, is put in: it is proved in
`ThreeDemandsSettled.lean`. So nothing is taken as given in this file. The words of
`GroupsAreThings` are those of `ThreeDemandsWords.lean`, saved before any proof was begun.

What is proved here, in plain words:

* `Three.a_question_at_least`, `Three.group_of_none`: that there be a question at least follows from
  *more than one way*; that a group have one thing at least is needed.
* `groups_are_things` (the claim `GroupsAreThings`): any number of the things, one at least, taken
  as one, is again a kind of thing that meets the three demands and can be in more than one way.
* `groups_are_quantum`: the same, and what kind of thing it is: with `N ^ n` levels.
* `however_grouped_with_three`: whether groups take steps or single things do, the same comes about.
* `groups_tell_all`: and nothing is lost if only the groups are asked.
* `pairs_are_things_with_a_step_of_their_own`: for groups of two the step that makes them things is
  not made of steps of the single things among themselves, and these do not come near it either.
-/

namespace HalfATrade

open Matrix Levels AnyNumber Several Three

/-! ## On the conditions -/

/-- **More than one way means one question at least.** If a thing can be in more than one way, then
there is a question. So the condition "one question at least" in the theorems below is no condition
more. -/
theorem Three.a_question_at_least {Q : Type*} {W : Beginning Q} (hm : MoreThanOneWay W) :
    Nonempty Q := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨v, w, -, -, hne⟩ := hm
  exact hne (funext fun x => (h.false (x 0)).elim)

/-- **A group of none is no thing.** Whatever beginning and step one takes for groups of none, such
a group cannot be in more than one way, for there is nothing to ask. So the condition "one thing at
least" in the theorems below is needed. -/
theorem Three.group_of_none {Q : Type*} (V : Beginning (OfSeveral Q 0)) : ¬MoreThanOneWay V :=
  fun hm => by
    obtain ⟨o⟩ := a_question_at_least hm
    obtain ⟨i, -⟩ := o.2
    exact i.elim0

/-! ## The theorems -/

/-- **Things of things are things.** Let the three demands be met, for a finite list of questions,
one at least, and let a thing be in more than one way. Take any number of the things as one, one at
least, in the ways that can come about by putting groups side by side, by steps of any two, by
tosses, and by asking some of the things. What the group can be asked is a question each for some of
them, one at least, and yes stands for: each one who is asked says yes. Then this is again a kind of
thing that meets the three demands and can be in more than one way, with a step of its own. -/
theorem groups_are_things : GroupsAreThings := groups_are_things_of three_demands_are_enough

/-- **Groups are quantum things.** Take a finite list of questions, one at least, and any beginning
for which the three demands are met and a thing can be in more than one way. Then there are a number
`N` of levels, two or more, and a list `E` of questions for quantum things with `N` levels that
tells all, such that a step is half the trade, what can come about for `n` of the things comes as
near as one likes to each way of `n` such quantum things and to no other, for each `n`, and for each
`n` from one on this holds: the list of questions to groups of `n` things tells all about quantum
things with `N ^ n` levels; there is a step of two groups that is half the trade of two such things;
and with each such step the groups of `n` things, one by one, in the ways that can come about, meet
the three demands and can be in more than one way. -/
theorem groups_are_quantum :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) →
      MoreThanOneWay W → ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧
        StepIsHalfTheTrade E W.step ∧ (∀ n, closure {w | CanComeAbout W n w} = quantumRows E n) ∧
          ∀ n, 1 ≤ n → TellsAll (severalList E n) ∧
            (∃ T, StepIsHalfTheTrade (severalList E n) T) ∧
              ∀ T, StepIsHalfTheTrade (severalList E n) T →
                (∀ i, AsksOfAny (groupsOneByOne W n T) i) ∧
                  MoreThanOneWay (groupsOneByOne W n T) :=
  groups_are_quantum_of three_demands_are_enough

/-- **However they are grouped, the same comes about.** Let the three demands be met, for a finite
list of questions, one at least, and let a thing be in more than one way. Take groups of `n` of the
things, `n` one or more. Then there are a beginning and a step for such groups with this: at the
beginning they are there one by one, in the ways that can come about for `n` of the things; the
three demands are met, and a group can be in more than one way; and for each number `m` what can
come about for `m` of the groups by steps of groups, by tosses and by asking groups, the rim counted
in, is just what is told of the groups by what can come about for the `m * n` single things by steps
of single things, by tosses and by asking single things, the rim counted in. -/
theorem however_grouped_with_three :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) →
      MoreThanOneWay W → ∀ n, 1 ≤ n → ∃ V : Beginning (OfSeveral Q n),
        V.groups 1 = {v | ∃ w, CanComeAbout W n w ∧ byItself v = severalAsOne w} ∧
          (∀ m, m ≠ 1 → V.groups m = ∅) ∧ (∀ i, AsksOfAny V i) ∧ MoreThanOneWay V ∧
            ∀ m, closure {v | CanComeAbout V m v} =
              readWholes m n '' closure {w | CanComeAbout W (m * n) w} :=
  however_grouped_with_three_of three_demands_are_enough

/-- **Nothing is lost if only the groups are asked.** Let the three demands be met, for a finite
list of questions, one at least, and let a thing be in more than one way. Take groups of `n` of the
things, `n` one or more. Then there are a beginning and a step for such groups, as in
`however_grouped_with_three`, with this: take any row for `m * n` single things in which how likely
an answer of the others is does not hang on what the one is asked. It can come about for the single
things, the rim counted in, if and only if what it tells of the `m` groups can come about for the
groups, the rim counted in. And no other such row tells the same of the groups. -/
theorem groups_tell_all :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) →
      MoreThanOneWay W → ∀ n, 1 ≤ n → ∃ V : Beginning (OfSeveral Q n),
        V.groups 1 = {v | ∃ w, CanComeAbout W n w ∧ byItself v = severalAsOne w} ∧
          (∀ m, m ≠ 1 → V.groups m = ∅) ∧ (∀ i, AsksOfAny V i) ∧ MoreThanOneWay V ∧
            ∀ m (w : Row Q (m * n)), OthersByThemselves w →
              (w ∈ closure {w | CanComeAbout W (m * n) w} ↔
                readWholes m n w ∈ closure {v | CanComeAbout V m v}) ∧
              ∀ w', OthersByThemselves w' → readWholes m n w' = readWholes m n w → w' = w := by
  intro Q _ _ W hW hm n hn
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := however_grouped_with_three Q W hW hm n hn
  obtain ⟨N, -, E, -, -, hc⟩ := three_demands_are_enough Q W hW hm
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨V, h1, h2, h3, h4, fun m w hw => ⟨?_, fun w' hw' h => told_of_groups_tells hw' hw h⟩⟩
  rw [h5 m]
  refine ⟨fun h => ⟨w, h, rfl⟩, ?_⟩
  rintro ⟨w', hw', h6⟩
  have h7 : OthersByThemselves w' := by
    rw [hc] at hw'
    obtain ⟨R, -, rfl⟩ := hw'
    exact others_tableOfRow E R
  rwa [← told_of_groups_tells h7 hw h6]

/-- **Pairs are things, and their step is their own.** Let the three demands be met, for a finite
list of questions, one at least, and let a thing be in more than one way. Then there are a beginning
and a step for pairs of the things with this: at the beginning a single pair can be there in just
the ways that can come about for two of the things; the three demands are met, and a pair can be in
more than one way; and there is a number above nought, such that whatever the four single things of
two pairs do among themselves, by steps of any two of them and by tosses, there is a way of the four
that can come about, and there are questions to the two pairs and answers, for which the chance
after this doing differs by this number or more from the chance after a step of the two pairs.
(Nothing is said of what could be done with the help of further things.) -/
theorem pairs_are_things_with_a_step_of_their_own :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) →
      MoreThanOneWay W → ∃ V : Beginning (OfSeveral Q 2),
        V.groups 1 = {v | ∃ w, CanComeAbout W 2 w ∧ byItself v = severalAsOne w} ∧
          (∀ i, AsksOfAny V i) ∧ MoreThanOneWay V ∧
            ∃ ε : ℝ, 0 < ε ∧ ∀ f, AmongThemselves W 4 f → ∃ w, CanComeAbout W 4 w ∧ ∃ o a,
              ε ≤ |readWholes 2 2 (f w) o a - stepAmong V.step 0 1 (readWholes 2 2 w) o a| := by
  intro Q _ _ W hW hm
  obtain ⟨V, h1, h2, h3⟩ := groups_are_things Q W hW hm 2 (by norm_num)
  exact ⟨V, h1, h2, h3, pairs_have_a_step_of_their_own Q W hW hm V h1 (h2 1) (h2 2)⟩

end HalfATrade
