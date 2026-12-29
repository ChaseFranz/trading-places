import TradingPlaces.Proof.AnyNumberNoneCanGoDice
import TradingPlaces.Proof.AnyNumberNoneCanGoBits

/-!
# Any two things can trade places in two equal steps, whatever else there is: none of the eight can
go (part 4, beyond claim P)

**What is proved here.** `HalfATrade.none_of_the_eight_can_go`: whichever of the eight demands is
left out, there is a world for any number of things, with a finite list of questions, one at least,
that meets just the other seven. It is not as the claims have it, and its single thing is no quantum
thing, whatever the number of levels and the full list of questions.

The worlds, by the demand that is left out:

* 0, *by chance*: `oneNumber`. One question, one number for all rows of answers, and it need not add
  up.
* 1, *tosses*: `sure`. Dice with five faces that are sure; a step rearranges the pairs of faces.
  (Here it is the toss that is no way. In `jumping`, with one question only, it is the step that
  does not go along with the toss. So each half of this demand is needed. For 3, 8, 15 and so on
  questions the second half has a world of its own in `AnyNumberNoneCanGoLeap.lean` (not here).)
* 2, *questions*: `evenAlways`. All answers are at even odds always.
* 3, *each whatever the others*: `alike`. It does not matter which is which.
* 4, *still things*: `littleLeaning`. Quantum bits that do not lean far, and what comes about from
  them.
* 5, *a step of any two*: `outside`. Coins, and a step that leads out of the chances and back.
* 6, *two steps are the trade*: `still`. A step that does nothing.
* 7, *nothing to trade, nothing happens*: `dice`. Dice with five faces in all chances; a step
  rearranges the pairs of faces.
-/

namespace HalfATrade

open AnyNumber.CanBe

/-- **None of the eight can go.** Whichever of the eight demands is left out, there are a finite
number of questions, one at least, and a world for any number of things that meets the other seven
demands and not this one. In it the ways of one thing, the rim counted in, are not those of a
quantum thing, whatever the number of levels and the full list of questions; and so the things are
not as in the claims N and O. -/
theorem none_of_the_eight_can_go (i : Fin 8) : ∃ (k : ℕ) (M : Many (Fin (k + 1))),
    (∀ j, Asked M j ↔ j ≠ i) ∧ NoQuantumThing M.one ∧ ¬AsQuantumThings M := by
  have key : ∀ (k : ℕ) (M : Many (Fin (k + 1))), (∀ j, Asked M j ↔ j ≠ i) → NoQuantumThing M.one →
      ∃ (k : ℕ) (M : Many (Fin (k + 1))),
        (∀ j, Asked M j ↔ j ≠ i) ∧ NoQuantumThing M.one ∧ ¬AsQuantumThings M :=
    fun k M h1 h2 => ⟨k, M, h1, h2, not_asQuantumThings h2⟩
  fin_cases i
  · exact key 0 oneNumber oneNumber_meets (noQuantumThing_coin _)
  · exact key 3 sure sure_meets (noQuantumThing_four _)
  · exact key 0 (evenAlways (Fin 1)) evenAlways_meets (noQuantumThing_coin _)
  · exact key 0 (alike (Fin 1)) alike_meets (noQuantumThing_coin _)
  · exact key 2 littleLeaning littleLeaning_meets littleLeaning_noQuantumThing
  · exact key 0 outside outside_meets (noQuantumThing_coin _)
  · exact key 0 (still (Fin 1)) still_meets (noQuantumThing_coin _)
  · exact key 3 dice dice_meets (noQuantumThing_four _)

/-- **Each half of the demand 1 is needed.** There are two worlds for any number of things, each
with a finite number of questions, one at least, that meet all eight demands but the number 1, and
whose single thing is no quantum thing, whatever the number of levels and the full list. In the
first a step of two goes along with each toss, but a toss between two ways need not be a way. In the
second a toss between two ways is a way, but a step of two does not go along with each toss; there
is one question only in it. (For more questions see `AnyNumberNoneCanGoLeap.lean` (not here).) -/
theorem each_half_of_tosses :
    (∃ (k : ℕ) (M : Many (Fin (k + 1))), (∀ j, Asked M j ↔ j ≠ 1) ∧ NoQuantumThing M.one ∧
      ∀ s ∈ M.two, ∀ t ∈ M.two, ∀ c, 0 ≤ c → c ≤ 1 →
        M.step (toss c s t) = toss c (M.step s) (M.step t)) ∧
    ∃ (k : ℕ) (M : Many (Fin (k + 1))), (∀ j, Asked M j ↔ j ≠ 1) ∧ NoQuantumThing M.one ∧
      ∀ n, ∀ w ∈ M.rows n, ∀ v ∈ M.rows n, ∀ c, 0 ≤ c → c ≤ 1 → tossRow c w v ∈ M.rows n :=
  ⟨⟨3, sure, sure_meets, noQuantumThing_four _, sure_along⟩,
    ⟨0, jumping, jumping_meets, noQuantumThing_coin _, allWith_toss _⟩⟩

end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
