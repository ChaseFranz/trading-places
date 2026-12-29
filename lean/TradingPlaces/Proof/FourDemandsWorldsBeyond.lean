import TradingPlaces.Proof.FourDemandsBackKinds
import TradingPlaces.Proof.FourDemandsWorldsNone
import TradingPlaces.Proof.FourDemandsWorldsNumber
import TradingPlaces.Proof.FourDemandsMoreWords

/-!
# Four demands: any number of things is needed, and what claim S adds (part 5)

**What is proved here.**

* `no_number_of_things_is_enough`: the demand 0 cannot be cut down to a fixed number of things.
  `no_number_is_enough` is the same in the words of claim X (`NoNumberIsEnough`).
* `more_things_tell`: if claim S is given, each kind with four questions that meets the demands 1,
  2 and 3 gives itself away as soon as there are enough of the things.
* `below_nought_in_the_end`: for the kinds that are used here this means that a chance falls below
  nought, however near to even odds one begins.
* `just_these_kinds_iff_enough`: claim U says neither more nor less than claim S.
-/

namespace HalfATrade

open Matrix Levels

/-- **No fixed number of things is enough.** For each number `m` there is a kind of thing with
four questions that meets the demands 1, 2 and 3, for which all answers come by chance, whatever
steps are taken, as long as there are no more than `m` things, and whose ways are not among those
of a quantum thing that is asked a full list of questions, with any number of levels. (So
*whatever else there is* cannot be left out of the sentence, nor be cut down to two things, or to
a thousand.) -/
theorem no_number_of_things_is_enough (m : ℕ) : ∃ K : KindOfThing (Fin 4),
    (∀ j, j ≠ 0 → Asks K j) ∧
    (∀ n ≤ m, ∀ w : Row (Fin 4) n, ComesOfSteps K w → ChancesOfRow w) ∧
    ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ), FullList E ∧ K.ways ⊆ quantumWays E := by
  obtain ⟨r, hr, h⟩ := nearEven_by_chance leap_twice m
  exact ⟨nearEven leap r, nearEven_meets leap_twice hr, h,
    fun ⟨_, E, hE, _⟩ => not_four_questions E hE⟩

/-- **Claim X, in the saved words.** For each number `m` there is a kind of thing with four
questions that meets the demands 1 to 3, and whose answers come by chance after any steps as long
as there are `m` things at most. Its ways are not those of a quantum thing asked a full list of
questions, with no number of levels, not even some of them. -/
theorem no_number_is_enough : NoNumberIsEnough := no_number_of_things_is_enough

/-- **With enough things it shows.** Let claim S be given (`FourAreEnough`). Take a kind of thing
with four questions that meets the demands 1, 2 and 3, and any number `m`. If all answers come by
chance as long as there are no more than `m` things, then there is a larger number of things, each
on its own to begin with, for which after some steps the answers do not come by chance. -/
theorem more_things_tell (hS : FourAreEnough) {K : KindOfThing (Fin 4)}
    (hK : ∀ j, j ≠ 0 → Asks K j) {m : ℕ}
    (h : ∀ n ≤ m, ∀ w : Row (Fin 4) n, ComesOfSteps K w → ChancesOfRow w) :
    ∃ n, m < n ∧ ∃ w : Row (Fin 4) n, ComesOfSteps K w ∧ ¬ChancesOfRow w := by
  by_contra h1
  push Not at h1
  have h2 : ∀ i, Asks K i := by
    intro i
    by_cases hi : i = 0
    · subst hi
      intro n w hw
      rcases le_or_gt n m with h3 | h3
      · exact h n h3 w hw
      · exact h1 n h3 w hw
    · exact hK i hi
  obtain ⟨N, -, E, hE, -⟩ := hS (Fin 4) K h2
  exact not_four_questions E hE

/-- **However near to even one begins.** Let claim S be given (`FourAreEnough`). Take the die with
five faces whose odds differ from even odds by less than `r`, where `r` is above nought and as
small as one likes, and the step that moves only what sets the two apart, where each leaps over
the other. Then there is a number of things, each on its own to begin with, for which some chance
falls below nought after some steps. -/
theorem below_nought_in_the_end (hS : FourAreEnough) {r : ℝ} (hr : 0 < r) :
    ∃ n, ∃ w : Row (Fin 4) n, ComesOfSteps (nearEven leap r) w ∧ ∃ y a, w y a < 0 := by
  have h0 : ∀ n ≤ 0, ∀ w : Row (Fin 4) n, ComesOfSteps (nearEven leap r) w → ChancesOfRow w := by
    intro n hn w hw
    obtain rfl := Nat.le_zero.mp hn
    induction hw with
    | apart x h => exact chances_of_allApart fun i => i.elim0
    | step i j _ _ _ => exact i.elim0
  obtain ⟨n, -, w, hw, hn⟩ := more_things_tell hS (nearEven_meets leap_twice hr) h0
  exact ⟨n, w, hw, apart_only_below leap_twice rfl (nearEven_numbers leap r) hw hn⟩

/-- **Claim U says neither more nor less than claim S:** the way back from quantum things to the
demands, and the kinds that there are, need nothing that is not proved here. -/
theorem just_these_kinds_iff_enough : JustTheseKinds ↔ FourAreEnough :=
  ⟨fun h Q _ _ K hK => ((h.1 Q K).mp hK).2, just_these_kinds_of⟩

end HalfATrade
