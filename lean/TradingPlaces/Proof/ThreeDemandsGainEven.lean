import TradingPlaces.Proof.ThreeDemandsGain
import TradingPlaces.Proof.ThreeDemandsEvenNumber

/-!
# Any even number of equal steps, with gain and loss (part 5)

Let whatever comes about come by chance, let `2 * k` equal steps of two things that are each on their
own show as a trade, and let in each step what the one gains be what the other loses. Then the things
are quantum things, for any number of them, and `k` steps are half the trade (`even_number_by_gain`).

This asks less than `Weak.even_number_is_enough` in `ThreeDemandsEvenNumber.lean`: there the steps are
asked to be the trade in full, ties counted in. Here one looks at each of the two by itself.

With an odd number of steps nothing of the kind holds: the trade itself, done an odd number of times,
is the trade, and coins can do that.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels Three.LeftOut Gain

variable {Q : Type*}

/-- **What holds for one step holds for `k` steps:** what the one gains the other loses. (All that can
come about with single steps is taken to be there from the beginning, see `Weak.many`.) -/
theorem gain_is_loss_steps [Finite Q] {W : Beginning Q} (h0 : TheSentence W 0) (h : GainIsLoss W)
    (k : ℕ) : GainIsLoss (Weak.many W k) := by
  intro v w hv hw q b
  have hv' := (Weak.comes_many W k).1 hv
  have hw' := (Weak.comes_many W k).1 hw
  have hs := own_comes (byItself_mem hv') (byItself_mem hw')
  have key : ∀ m : ℕ, bothSay q b ((W.step ^ m) (onTheirOwn (byItself v) (byItself w))) =
      bothSay q b (onTheirOwn (byItself v) (byItself w)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact ((gain_is_loss_for_all_pairs h0).1 h _ (steps_come m hs) q b).trans ih
  refine (key k).trans ?_
  change otherSays (trade (onTheirOwn (byItself v) (byItself w))) q b +
    otherSays (onTheirOwn (byItself v) (byItself w)) q b = _
  rw [one_shows (adds_up h0 (byItself_mem hw')), other_shows (adds_up h0 (byItself_mem hv'))]

/-- **Any even number of equal steps.** Take things of one kind with a finite list of questions, in any
groups and any ways at the beginning. Whatever comes about, let all answers come by chance; after
`2 * k` steps of two that were each on their own let the one show what the other showed; in each step
let what the one gains be what the other loses; and let a thing be in more than one way. Then they are
quantum things, for any number of them, and `k` steps are half the trade. -/
theorem even_number_by_gain (Q : Type) [Finite Q] (W : Beginning Q) (k : ℕ) (h0 : TheSentence W 0)
    (h1 : ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w → ∀ q b,
      otherSays (trade ((W.step ^ (2 * k)) (onTheirOwn (byItself v) (byItself w)))) q b =
        byItself w q b)
    (h2 : GainIsLoss W) (hm : MoreThanOneWay W) :
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧
      StepIsHalfTheTrade E (W.step ^ k) ∧ ∀ n, closure {w | CanComeAbout W n w} = quantumRows E n := by
  have h : ∀ i, TheSentenceByGain (Weak.many W k) i := by
    intro i
    fin_cases i
    · exact fun n w hw => h0 n w ((Weak.comes_many W k).1 hw)
    · intro v w hv hw q b
      have h3 := h1 v w ((Weak.comes_many W k).1 hv) ((Weak.comes_many W k).1 hw) q b
      rw [two_mul, pow_add, Module.End.mul_apply] at h3
      exact h3
    · exact gain_is_loss_steps h0 h2 k
  obtain ⟨v, w, hv, hw, hvw⟩ := hm
  obtain ⟨N, hN, E, e1, e2, e3⟩ := by_gain_is_enough Q (Weak.many W k) h
    ⟨v, w, (Weak.comes_many W k).2 hv, (Weak.comes_many W k).2 hw, hvw⟩
  refine ⟨N, hN, E, e1, e2, fun n => ?_⟩
  rw [← e3 n]
  congr 1
  ext w
  exact (Weak.comes_many W k).symm

end HalfATrade
