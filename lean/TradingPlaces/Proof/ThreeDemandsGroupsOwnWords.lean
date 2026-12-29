import TradingPlaces.Proof.FourDemandsSeveralRead
import TradingPlaces.Proof.ThreeDemandsWords

/-!
# Three demands: is the step of groups made of steps of single things? The words (part 5)

This file holds no proof. It says what is claimed. It was written before any proof of it was begun.

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

By *things of things are things* groups of the things have a step *of their own*. One can trade two
groups by trading their single things one after the other. So one can ask: can the *step* of two
groups be made of steps of the single things, too? The claim is: for pairs it cannot, not with the
help of tosses either, and not even nearly, if the four single things of the two pairs are among
themselves.
-/

namespace HalfATrade

variable {Q : Type*}

/-- **What `n` things can do among themselves.** Nothing at all; or something, and then any two of
them take a step; or a toss decides between two such doings. No further thing takes part, and nobody
is asked. (A doing is written as a rule: from how likely each row of answers was before to how
likely it is after.) -/
inductive AmongThemselves (W : Beginning Q) (n : ℕ) : (Row Q n → Row Q n) → Prop
  | nothing : AmongThemselves W n fun w => w
  | step {f : Row Q n → Row Q n} (i j : Fin n) (hij : i ≠ j) (h : AmongThemselves W n f) :
      AmongThemselves W n fun w => stepAmong W.step i j (f w)
  | toss {f g : Row Q n → Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hf : AmongThemselves W n f)
      (hg : AmongThemselves W n g) : AmongThemselves W n fun w => tossRow c (f w) (g w)

/-- **Pairs have a step of their own.** Let the three demands be met for single things, with a
finite list of questions, one at least, and let a thing be in more than one way. Take pairs of the
things as things. At the beginning let a single pair be there in just the ways that can come about
for two of the things, and let several pairs be there together as one likes. Let the pairs have any
step for which two steps are the trade, for any two pairs that are each on their own, and which
changes nothing where a toss has settled which of two pairs is in which way. Then there is a number
above nought, such that this holds: whatever the four single things of two pairs do among
themselves, by steps of any two of them and by tosses, there is a way of the four things that can
come about, and there are questions to the two pairs and answers, for which the chance after this
doing differs by this number or more from the chance after a step of the two pairs. -/
def PairsHaveAStepOfTheirOwn : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) → MoreThanOneWay W →
    ∀ V : Beginning (OfSeveral Q 2),
      V.groups 1 = {v | ∃ w, CanComeAbout W 2 w ∧ byItself v = severalAsOne w} →
        AsksOfAny V 1 → AsksOfAny V 2 →
          ∃ ε : ℝ, 0 < ε ∧ ∀ f, AmongThemselves W 4 f → ∃ w, CanComeAbout W 4 w ∧ ∃ o a,
            ε ≤ |Several.readWholes 2 2 (f w) o a -
              stepAmong V.step 0 1 (Several.readWholes 2 2 w) o a|

end HalfATrade
