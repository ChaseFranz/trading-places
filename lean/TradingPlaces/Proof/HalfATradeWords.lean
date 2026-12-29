import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Two things can trade places in two equal steps: the words (part 1)

This file holds no proof. It fixes what the words of the sentence mean, in chances alone, and what is
claimed. It was saved before any proof was begun.

*The sentence as it stood then:* **Two things can trade places in two equal steps.**

*What the words mean.* A **thing** answers yes-or-no questions by chance, and yes and no are only names.
**Two** things: each can be in any way whatever the other is, how likely each pair of answers is tells
all there is to tell of the two, and when the one has answered, the other is still a thing. **To trade
places:** all that could be told of the one can now be told of the other, and where there is nothing to
trade, nothing happens. **Equal steps:** the same step is done twice.

*What is claimed.* It takes three questions to tell all about such a thing, neither fewer nor more. In
fitting coordinates the ways in which it can be fill the ball, as they do for a quantum bit. And there
is one such step only, and the same step undone.
-/

namespace HalfATrade

variable {Q : Type*}

/-! ## One thing -/

/-- **A way** in which a thing can be: how likely it says `a` if it is asked `q`. (`true` stands for yes
and `false` for no.) -/
abbrev Way (Q : Type*) := Q → Bool → ℝ

/-- **Chances of one thing:** not below nought, and those of yes and of no add up to one. -/
structure ChancesOfOne (x : Way Q) : Prop where
  not_below : ∀ q a, 0 ≤ x q a
  add_up : ∀ q, x q true + x q false = 1

/-- A coin toss decides between two ways: `x` with the chance `c`, else `y`. -/
def tossOne (c : ℝ) (x y : Way Q) : Way Q := fun q a => c * x q a + (1 - c) * y q a

/-- Yes and no trade their names, for all questions at once. -/
def otherNames (x : Way Q) : Way Q := fun q a => x q (!a)

/-! ## Two things -/

/-- **A way in which two things can be together:** how likely it is that the one, asked `p`, says `a`,
and the other, asked `q`, says `b`. -/
abbrev Both (Q : Type*) := Q → Bool → Q → Bool → ℝ

/-- **Chances of two things:** not below nought; for each two questions the four add up to one; and how
likely an answer of the one is does not hang on what the other is asked, nor the other way round. -/
structure ChancesOfTwo (s : Both Q) : Prop where
  not_below : ∀ p a q b, 0 ≤ s p a q b
  add_up : ∀ p q, s p true q true + s p true q false + s p false q true + s p false q false = 1
  one_by_itself : ∀ p a q r, s p a q true + s p a q false = s p a r true + s p a r false
  other_by_itself : ∀ q b p r, s p true q b + s p false q b = s r true q b + s r false q b

/-- A coin toss decides between two ways in which the two can be. -/
def toss (c : ℝ) (s t : Both Q) : Both Q := fun p a q b => c * s p a q b + (1 - c) * t p a q b

/-- **Each on its own:** the one is in the way `x`, the other in the way `y`, and neither tells
anything of the other. -/
def onTheirOwn (x y : Way Q) : Both Q := fun p a q b => x p a * y q b

/-- **The trade:** what could be told of the one can be told of the other, and the other way round. -/
def trade (s : Both Q) : Both Q := fun p a q b => s q b p a

/-- How likely the other says `b` if it is asked `q`. -/
def otherSays (s : Both Q) (q : Q) (b : Bool) : ℝ := s q true q b + s q false q b

/-- What the one is like once the other, asked `q`, has said `b`. -/
noncomputable def onceHeard (s : Both Q) (q : Q) (b : Bool) : Way Q :=
  fun p a => s p a q b / otherSays s q b

/-! ## The demands -/

/-- **A kind of thing, and a step of two of its kind.** `one` holds the ways in which one thing can be,
`two` the ways in which two can be together, and `step` says what a step makes of each of these. -/
structure World (Q : Type*) where
  one : Set (Way Q)
  two : Set (Both Q)
  step : Both Q → Both Q

/-- **What is asked.**

0. *By chance.* All answers come by chance.
1. *Tosses.* If a coin toss decides between two ways, that is a way, too, for one thing and for two. A
   step goes along with the toss.
2. *Questions.* Each question asks for something of its own: two ways differ in this question alone.
3. *Each whatever the other.* Any way of the one can go with any way of the other, each on its own.
4. *Still a thing.* When the other has answered, the one is in one of the ways in which a thing can be.
5. *A step* leads from a way in which the two can be to a way in which the two can be.
6. *Two steps are the trade.*
7. *Nothing to trade, nothing happens.* Two that are alike, each on its own, are left as they are.
8. *Yes and no are only names.* However a thing can be, it can also be with each yes as likely as the
   no was. -/
def Demand (W : World Q) : Fin 9 → Prop
  | 0 => (∀ x ∈ W.one, ChancesOfOne x) ∧ ∀ s ∈ W.two, ChancesOfTwo s
  | 1 => (∀ x ∈ W.one, ∀ y ∈ W.one, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ W.one) ∧
      ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 →
        toss c s t ∈ W.two ∧ W.step (toss c s t) = toss c (W.step s) (W.step t)
  | 2 => ∀ q, ∃ x ∈ W.one, ∃ y ∈ W.one, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p
  | 3 => ∀ x ∈ W.one, ∀ y ∈ W.one, onTheirOwn x y ∈ W.two
  | 4 => ∀ s ∈ W.two, ∀ q b, otherSays s q b ≠ 0 → onceHeard s q b ∈ W.one
  | 5 => ∀ s ∈ W.two, W.step s ∈ W.two
  | 6 => ∀ s ∈ W.two, W.step (W.step s) = trade s
  | 7 => ∀ x ∈ W.one, W.step (onTheirOwn x x) = onTheirOwn x x
  | 8 => ∀ x ∈ W.one, otherNames x ∈ W.one

/-! ## What comes out -/

/-- How far a thing leans to yes on the question `q`: the chance of yes less the chance of no. -/
def leaning (x : Way Q) (q : Q) : ℝ := x q true - x q false

/-- **The sheet** of two things. `none` stands for *not asked*. It holds a one, the leanings of the one,
those of the other, and for each two questions the match: how likely the two say the same, less how likely
they do not. -/
def sheet (s : Both Q) : Option Q → Option Q → ℝ
  | none, none => 1
  | some p, none => s p true p true + s p true p false - (s p false p true + s p false p false)
  | none, some q => s q true q true + s q false q true - (s q true q false + s q false q false)
  | some p, some q => s p true q true + s p false q false - (s p true q false + s p false q true)

/-- The same sheet in other coordinates `g` for the leanings, the same ones for both things. -/
noncomputable def inCoordinates [Fintype Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (F : Option Q → Option Q → ℝ) : Option (Fin 3) → Option (Fin 3) → ℝ
  | none, none => F none none
  | some i, none => g (fun p => F (some p) none) i
  | none, some j => g (fun q => F none (some q)) j
  | some i, some j => g (fun p => g (fun q => F (some p) (some q)) j) i

/-- **What sets the two apart, crossed over.** The difference of the leanings on one of three questions
changes places with the difference of the two crossed matches of the other two. -/
def crossed (F : Option (Fin 3) → Option (Fin 3) → ℝ) : Option (Fin 3) → Option (Fin 3) → ℝ
  | none, none => 0
  | none, some i => F (some (i + 1)) (some (i + 2)) - F (some (i + 2)) (some (i + 1))
  | some i, none => F (some (i + 2)) (some (i + 1)) - F (some (i + 1)) (some (i + 2))
  | some i, some j =>
      if j = i + 1 then F (some (i + 2)) none - F none (some (i + 2))
      else if j = i + 2 then F none (some (i + 1)) - F (some (i + 1)) none
      else 0

/-- **Half a trade.** What the two have in common stays. What sets them apart is crossed over, one way
round (`way = 1`) or the other (`way = -1`). -/
noncomputable def halfTrade (way : ℝ) (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    Option (Fin 3) → Option (Fin 3) → ℝ :=
  fun i j => (F i j + F j i) / 2 + way * crossed F i j / 2

/-- **A quantum bit, and half a trade.** There are coordinates for the leanings in which the ways of one
thing, with the rim, fill the ball of radius 1 in three dimensions, and in which a step is half a
trade, one way round or the other. -/
def QuantumBitsHalfTraded [Fintype Q] (W : World Q) : Prop :=
  ∃ g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
    closure ((fun x => g (leaning x)) '' W.one) = {v | ∑ i, v i ^ 2 ≤ 1} ∧
    ∃ way : ℝ, (way = 1 ∨ way = -1) ∧ ∀ s ∈ W.two,
      inCoordinates g.toLinearMap (sheet (W.step s)) =
        halfTrade way (inCoordinates g.toLinearMap (sheet s))

/-! ## The claims -/

/-- **A. Three at least.** With one question or two there is no such step. This needs neither *still a
thing* nor *nothing to trade* nor the names of yes and no. -/
def ThreeAtLeast : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q),
    (∀ i, i ∉ ({4, 7, 8} : Set (Fin 9)) → Demand W i) → 3 ≤ Fintype.card Q

/-- **B. Just three, and one step.** If all is met, there are three questions, one thing is a quantum
bit, and a step is half a trade, one way round or the other. -/
def JustThree : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q), (∀ i, Demand W i) →
    Fintype.card Q = 3 ∧ QuantumBitsHalfTraded W

/-- **C. It can be.** There is a world with three questions in which all is met. -/
def ItCanBe : Prop := ∃ W : World (Fin 3), ∀ i, Demand W i

/-- **D. None can go.** Whichever of the nine is left out, there is a world that meets the other eight
and is not as in B. -/
def NoneCanGo : Prop :=
  ∀ i : Fin 9, ∃ (n : ℕ) (W : World (Fin (n + 1))),
    (∀ j, j ≠ i → Demand W j) ∧ ¬(n + 1 = 3 ∧ QuantumBitsHalfTraded W)

end HalfATrade
