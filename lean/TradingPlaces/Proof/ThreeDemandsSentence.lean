import TradingPlaces.Proof.ThreeDemandsGroupsSettled
import TradingPlaces.Proof.ThreeDemandsLess
import TradingPlaces.Proof.ThreeDemandsEvenNumber

/-!
# The sentence, with two that are alike in it (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is, and a
step leaves two that are alike as they are.**

In other words, and with fewer cares, its last part says: *in each step what the one gains the other
loses.* See `ThreeDemandsGain.lean`.

Here the sentence is read in a weak way and in a strong one, and it comes to the same. In the weak
reading the two things are each on their own, and one looks at each of them by itself: after
two steps each shows what the other showed before, and two that are alike show after a step what they
showed before it. Nothing is asked of any tie between the two. In the strong reading any two among
others are meant, tied to each other and to the others as it may be: two steps are their trade, and
if the trade leaves the whole as it is, so does a step.

In both readings the word *can*, with *whatever else there is*, stands for: whatever comes about, all
answers come by chance.

* `the_sentence_is_enough`: just the quantum things are left, for any number of them.
* `the_sentence_just_these`: it goes both ways, and each number of levels from two on occurs.
* `no_part_of_it_can_go`: none of the three parts can be left out.
* `the_sentence_at_its_word`: the weak reading says the same as the strong one.

What is put in besides the sentence: a finite list of questions, each with the answers yes and no; how
likely the answers of the single things are, side by side, tells all; one kind of thing, and one step
for any two of them, which goes by fixed sums; of each group that comes about there are as many as one
likes, and one tells nothing of another; things can be put side by side, take steps, be tossed for and
be asked, as often as one likes; and a thing can be in more than one way.

The weak reading was found by a hostile reader (AI) of the three demands, after those had been saved
and proved. So its words are not among those that were saved beforehand. Things of things and yes and
no as mere names: see `ThreeDemandsGroupsSettled.lean` and `ThreeDemandsNames.lean`.
-/

namespace HalfATrade

open Matrix AnyNumber
open Levels Three.LeftOut

variable {Q : Type*}

/-- **Each of the two shows the same** in `s` as in `t`, looked at by itself: how likely it gives
each answer to each question. Nothing is said of what ties the two. -/
def EachShowsTheSame (s t : Both Q) : Prop :=
  ∀ q b, otherSays s q b = otherSays t q b ∧ otherSays (trade s) q b = otherSays (trade t) q b

/-- **What the sentence asks, read weakly.**

0. *Can, whatever else there is.* Whatever comes about, all answers come by chance.
1. *Any two things trade places in two equal steps.* Take two things that are each on their own.
   After two steps each of them shows what the other showed before.
2. *A step leaves two that are alike as they are.* Take two things in the same way, each on its own. After
   a step each of them shows what it showed before. -/
def TheSentence (W : Beginning Q) : Fin 3 → Prop
  | 0 => ∀ (n : ℕ) (w : Row Q n), CanComeAbout W n w → ChancesOfRow w
  | 1 => ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      EachShowsTheSame (W.step (W.step (onTheirOwn (byItself v) (byItself w))))
        (onTheirOwn (byItself w) (byItself v))
  | 2 => ∀ v, CanComeAbout W 1 v →
      EachShowsTheSame (W.step (onTheirOwn (byItself v) (byItself v)))
        (onTheirOwn (byItself v) (byItself v))

/-- The words here are those of the hostile reader. -/
theorem theSentence_iff {W : Beginning Q} (i : Fin 3) : TheSentence W i ↔ Weak.AsksLess W i := by
  fin_cases i <;> exact Iff.rfl

/-- If a thing can be in more than one way, the sentence says the same as the three demands of
`ThreeDemandsWords.lean`. -/
theorem theSentence_iff_three (Q : Type) [Fintype Q] (W : Beginning Q) (hm : MoreThanOneWay W) :
    (∀ i, TheSentence W i) ↔ ∀ i, AsksOfAny W i :=
  (forall_congr' theSentence_iff).trans (Weak.less_iff_full Q W hm)

/-- **The sentence is enough.** Take things of one kind with a finite list of questions, in any
groups and any ways at the beginning. Let the sentence hold, read weakly, and let a thing be in
more than one way. Then there are a number `N`, two or more, and a list of questions for quantum
things with `N` levels that tells all, such that a step is half the trade, and for each `n`: what
can come about for `n` of the things comes as near as one likes to each way in which `n` such
quantum things can be together, and to no other. -/
theorem the_sentence_is_enough : ∀ (Q : Type) [Fintype Q] (W : Beginning Q),
    (∀ i, TheSentence W i) → MoreThanOneWay W →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
        ∀ n, closure {w | CanComeAbout W n w} = quantumRows E n := by
  intro Q _ W h hm
  exact three_demands_are_enough Q W ((theSentence_iff_three Q W hm).1 h) hm

/-- **Just these.** The sentence holds, read weakly, and a thing can be in more than one way, if
and only if there are a number `N`, two or more, and a list of questions for quantum things with
`N` levels that tells all, such that a step is half the trade, all groups that are there at the
beginning are in ways in which so many of these quantum things can be together, and a thing can be
in more than one way. And for each `N` from two on there are a full list of questions and such
things that can be together in all these ways. -/
theorem the_sentence_just_these :
    (∀ (Q : Type) [Fintype Q] (W : Beginning Q),
      ((∀ i, TheSentence W i) ∧ MoreThanOneWay W) ↔
        ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
          (∀ n, W.groups n ⊆ quantumRows E n) ∧ MoreThanOneWay W) ∧
    ∀ N, 2 ≤ N → ∃ E : Fin (N * N - 1) → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      ∃ W : Beginning (Fin (N * N - 1)), (∀ i, TheSentence W i) ∧ MoreThanOneWay W ∧
        StepIsHalfTheTrade E W.step ∧ ∀ n, {w | CanComeAbout W n w} = quantumRows E n := by
  refine ⟨fun Q _ W => ?_, fun N hN => ?_⟩
  · rw [← just_these_beginnings.1 Q W]
    constructor
    · exact fun h => ⟨(theSentence_iff_three Q W h.2).1 h.1, h.2⟩
    · exact fun h => ⟨(theSentence_iff_three Q W h.2).2 h.1, h.2⟩
  · obtain ⟨E, hE, W, h1, h2, h3, h4⟩ := just_these_beginnings.2 N hN
    exact ⟨E, hE, W, (theSentence_iff_three _ W h2).2 h1, h2, h3, h4⟩

/-- **No part of it can go.** Whichever of the three parts is left out, there are things with three
questions, as many as a quantum bit has, that meet the two others and can be in more than one way,
and the ways of one of them are not all among those of a quantum thing that is asked a list which
tells all, with no number of levels. -/
theorem no_part_of_it_can_go :
    ∀ i : Fin 3, ∃ W : Beginning (Fin 3), (∀ j, j ≠ i → TheSentence W j) ∧ MoreThanOneWay W ∧
      ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧
        ∀ w, CanComeAbout W 1 w → byItself w ∈ quantumWays E := by
  intro i
  obtain ⟨W, h1, h2, h3⟩ := none_of_the_three_can_go i
  exact ⟨W, fun j hj => (theSentence_iff j).2 (Weak.less_of_full j (h1 j hj)), h2, h3⟩

/-- **The sentence can be taken at its word.** Let the list of questions be finite and let a thing
be in more than one way. Then the sentence, read weakly, says the same as this: whatever comes
about, all answers come by chance; and in each group that can come about, for any two different
things in it, tied to each other and to the others as it may be, two steps of the two are their
trade, and if the trade of the two leaves the group as it is, so does a step of the two. -/
theorem the_sentence_at_its_word (Q : Type) [Fintype Q] (W : Beginning Q) (hm : MoreThanOneWay W) :
    (∀ i, TheSentence W i) ↔
      (∀ (n : ℕ) (w : Row Q n), CanComeAbout W n w → ChancesOfRow w) ∧
      ∀ (n : ℕ) (w : Row Q n) (i j : Fin n), i ≠ j → CanComeAbout W n w →
        stepAmong W.step i j (stepAmong W.step i j w) = tradedAt i j w ∧
          (tradedAt i j w = w → stepAmong W.step i j w = w) := by
  rw [theSentence_iff_three Q W hm]
  constructor
  · intro h
    have h1 := (second_demand_among_others (h 0)).1 (h 1)
    have h2 := (third_demand_among_others (h 0)).1 (h 2)
    exact ⟨h 0, fun n w i j hij hw => ⟨h1 n w i j hij hw, h2 n w i j hij hw⟩⟩
  · rintro ⟨h0, h⟩ i
    have d0 : AsksOfAny W 0 := h0
    fin_cases i
    · exact d0
    · exact (second_demand_among_others d0).2 fun n w i j hij hw => (h n w i j hij hw).1
    · exact (third_demand_among_others d0).2 fun n w i j hij hw => (h n w i j hij hw).2

end HalfATrade
