import TradingPlaces.Proof.ThingsListOfTwo
import TradingPlaces.Proof.ThingsNeverTheSame
import TradingPlaces.Proof.HalfATradeCanBe

/-!
# Things of things are things: it can be, and it cannot be left out (part 3)

**What is proved.** Claimed, in the words of `ThingsOfThingsWords.lean`:

* `HalfATrade.quantum_things_do` (claim K). Quantum things with any number of levels from two on,
  asked any full list of questions, meet all demands but the last, and things of these things are
  things.
* `HalfATrade.cannot_be_left_out` (claim L). There is a world with three questions that meets all
  nine demands, and in which two can be together in other ways than two quantum things can.

**The way in plain words.** For the first: the things of the second world are quantum things again,
with as many levels as the first has pairs of levels, asked the questions to a pair; these are a
full list, and the chances are those of the two (`ThingsListOfTwo.lean`). For the second: in the largest
world of the ball (part 1) two can always say the same, whichever of the three questions
both are asked. Two quantum things cannot, however many levels they have, whatever full list they
are asked (`ThingsNeverTheSame.lean`).

**Not needed for the second.** Neither that yes and no share the questions evenly, nor that the
questions are sharp or at right angles, nor any of the demands. The list has only to be full.

-/

namespace HalfATrade
namespace PairsCanBe

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q n : Type*} [Fintype n] [DecidableEq n]

/-- The ways of a quantum pair, taken as one thing, are the ways in which two quantum things can be
together, taken as one. This holds for any list of questions. -/
theorem one_listOfTwo (E : Q → Matrix n n ℂ) :
    (quantum (listOfTwo E)).one = asOne '' (quantum E).two := by
  ext x
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨_, ⟨R, hR, rfl⟩, (chances_listOfTwo E hR).symm⟩
  · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
    exact ⟨R, hR, chances_listOfTwo E hR⟩

/-- **Two quantum things, taken as one, are a quantum thing.** For quantum things with any finite
number of levels, asked any full list of questions, things of things are things. -/
theorem things_of_quantum {E : Q → Matrix n n ℂ} (hE : FullList E) : ThingsOfThings (quantum E) :=
  ⟨quantum (listOfTwo E), one_listOfTwo E, quantum_meets (fullList_listOfTwo hE)⟩

/-- **A way for which quantum things have no match.** Take any world with finitely many questions,
one at least, in which two can be together such that, whichever question both are asked, it never
happens that one says yes and the other no. Then the ways of two in it, the rim counted in, are not
those of two quantum things, whatever the number of levels and the full list of questions. -/
theorem not_quantum_of_same [Finite Q] [Nonempty Q] {W : World Q} {s : Both Q} (hs : s ∈ W.two)
    (h : ∀ q, s q true q false = 0 ∧ s q false q true = 0) {E : Q → Matrix n n ℂ}
    (hE : FullList E) : closure W.two ≠ (quantum E).two := by
  intro hc
  have := Fintype.ofFinite Q
  have hn : 2 ≤ Fintype.card n := by
    have h1 := hE.card_add_one
    have h2 : 0 < Fintype.card Q := Fintype.card_pos
    by_contra h3
    have h4 : Fintype.card n ≤ 1 := by omega
    have h5 : Fintype.card n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h4 2
    omega
  exact never_always_the_same hn hE ⟨s, hc ▸ subset_closure hs, h⟩

end PairsCanBe

open PairsCanBe in
/-- **K. It can be.** Quantum things with any number of levels from two on, asked any full list of
questions, meet all demands but the last, and things of these things are things. -/
theorem quantum_things_do : QuantumThingsDo :=
  fun _ _ _ _ _ hE => ⟨Levels.quantum_meets hE, things_of_quantum hE⟩

open PairsCanBe in
/-- **L. This cannot be left out.** There is a world with three questions that meets all nine
demands, the last one too, and in which the ways of two, the rim counted in, are not those of two
quantum things, whatever their number of levels and whatever full list of questions they are asked.
-/
theorem cannot_be_left_out : CannotBeLeftOut := by
  obtain ⟨-, -, C, -, -, hC, -, -, -, -, -, -, ⟨s, hs, h⟩, -⟩ := Worlds.two_left_open
  exact ⟨C, hC, fun N E hE => not_quantum_of_same hs h hE⟩

/-- **The nine demands do not say that things of things are things**, if claim J holds. (Claim J,
`HowTwoCanBeTogether`, is taken for granted here and not proved.) There is a world with three
questions that meets all nine demands and in which things of things are no things. -/
theorem does_not_follow (hJ : HowTwoCanBeTogether) :
    ∃ W : World (Fin 3), (∀ i, Demand W i) ∧ ¬ThingsOfThings W := by
  obtain ⟨W, hW, h⟩ := cannot_be_left_out
  refine ⟨W, hW, fun hT => ?_⟩
  obtain ⟨N, -, E, hE, -, h2, -⟩ := hJ (Fin 3) W (fun i _ => hW i) hT
  exact h N E hE h2

end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
