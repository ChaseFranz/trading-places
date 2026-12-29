import TradingPlaces.Proof.JustQuantumOneZero
import TradingPlaces.Proof.JustQuantumCore
import TradingPlaces.Proof.JustQuantumFromCones
import TradingPlaces.Proof.JustQuantumSheetsMet
import TradingPlaces.Proof.JustQuantumWorld

/-!
# Just the quantum things: the claims, settled (part 2)

*The sentence as it stood then:* **Two things can trade places in two equal steps.**

The words are in `HalfATradeWords.lean` (the demands) and `JustQuantumWords.lean` (the claims); both were
saved before any proof was begun. This file only joins what is proved in other files:

* `JustQuantumOneZero.lean`: the first joint, on two cones (steps 1.1 to 1.5 of the argument by hand (a note that is not here));
* `JustQuantumCore.lean`: the second joint, just the quantum things in the words of the field;
* `JustQuantumFromCones.lean`: from cones to sheets of leanings;
* `JustQuantumWorld.lean`: from sheets to worlds, the converse, and that none of the eight can go.

Nothing is taken for granted here beyond the three usual axioms of Lean.
-/

namespace JustQuantum

/-- **In the words of the field.** Let `C` be a closed convex pointed cone with inner points in a real space
of finite dimension, two or more, `F` a set of rules that are not below nought on `C` and that tell all, and
`T` a linear map of pairs which done twice is the trade, leaves `z ⊗ z` as it is for each `z` in `C`, and
after which two that were each on their own have no chance below nought, if the one is met with any rule that
is not below nought on `C` and the other with a rule of `F`. Then for some `N ≥ 2` a linear bijection onto the
Hermitian `N` by `N` matrices takes `C` onto the positive semidefinite ones and `T` to conjugation by
`(1 - i S)/√2`. -/
theorem half_trade_with_a_list : CoreOfLists := core_of_lists one_zero

end JustQuantum

namespace HalfATrade

/-- The same in the words of sheets of leanings, for a finite list of questions, one or more. -/
theorem sheets_settled : CoreOfSheets := core_of_sheets JustQuantum.half_trade_with_a_list

/-- **F. Just the quantum things.** Let a world with a finite list of questions, not empty, meet all demands
but the last (that yes and no are only names). Then for some `N` from two on there are `N` times `N` less one
questions, the ways of one thing, with the rim, are those which the density matrices with `N` rows give for a
full list of questions, and a step turns the matrix of pairs by half the trade. -/
theorem no_others : JustTheQuantumThings := just_the_quantum_things sheets_settled

/-- **Which things can be traded by halves.** Take a finite list of questions, not empty, and any closed set
of ways. There is a world whose things can be in just these ways and in which all demands but the last are
met, if and only if for some `N` from two on these are the ways which the density matrices with `N` rows give
for a full list of questions. -/
theorem which_things_can : JustThese := just_these sheets_settled

/-- **All claims of part 2 together:** just the quantum things (F), each of them (G), the two in one
sentence, two levels if yes and no are only names (H), and none of the eight demands can go (I). -/
theorem all_five :
    JustTheQuantumThings ∧ EachOfThem ∧ JustThese ∧ NamesLeaveTwo ∧ NoneOfTheEight :=
  ⟨no_others, each_of_them, which_things_can, names_leave_two, none_of_the_eight⟩

/-- **The names leave a quantum bit.** Let a world with a finite list of questions, not empty, meet all nine
demands. Then there are three questions, the ways of one thing, with the rim, are those which the density
matrices with two rows give for a full list of questions, and a step turns the matrix of pairs by half the
trade. -/
theorem with_names_a_quantum_bit (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q) (h : ∀ i, Demand W i) :
    Fintype.card Q = 3 ∧ QuantumThingsHalfTraded 2 W := by
  obtain ⟨N, hN, hcard, hW⟩ := no_others Q W fun i _ => h i
  obtain rfl := names_leave_two Q W h N hW
  exact ⟨by omega, hW⟩

end HalfATrade
