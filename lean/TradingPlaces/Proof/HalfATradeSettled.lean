import TradingPlaces.Proof.HalfATradeCanBe
import TradingPlaces.Proof.HalfATradeCore
import TradingPlaces.Proof.HalfATradeLevels
import TradingPlaces.Proof.HalfATradeWorld

/-!
# Two things can trade places in two equal steps: all claims joined (part 1)

The words are those of `HalfATradeWords.lean`, saved before any proof was begun. This file joins what was
proved in four parts:

* `HalfATradeWorld.lean`: from a world that meets the nine demands to a body and a map of sheets;
* `HalfATradeCore.lean`: the body is a ball in three dimensions, and the map crosses over what sets the
  two apart;
* `HalfATradeCanBe.lean`: worlds that show that all nine can be met, and that none of the first eight
  can go;
* `HalfATradeLevels.lean`: quantum things with N levels, which show that the last one cannot go.

## What is proved

* `all_four`: the four claims, word for word as saved.
* `one_step_and_its_undoing`: in a world that meets the nine demands no other step does, but for the
  step undone; and these two are not the same.
* `any_even_number_of_steps`: the same comes out if the trade takes any even number of equal steps.
* `three_tell_all`: the list of questions may be endless, as long as some finite number of them tells
  apart all ways in which one thing can be. Then three of them do.
* `after_one_step_is_enough`: that the one is still a thing when the other has answered is only needed
  after one step of two things that were each on its own.
* `where_the_trade_changes_nothing`: *nothing to trade, nothing happens* can be said shorter: where the
  whole trade changes nothing, a step changes nothing either.

## What is not said

Which ways there are for two things together: that stays open (`Worlds.two_left_open`). That only quantum
things with N levels are left if yes and no are more than names: that is no theorem of these files; see
part 2. Why there should be such a step at all: it is put in.
-/

namespace HalfATrade

/-- **B. Just three, and one step,** with nothing left open. -/
theorem just_three : JustThree := just_three_from_core core

/-- **D. None can go.** -/
theorem none_can_go : NoneCanGo := fun i => by
  by_cases hi : i = 8
  · subst hi
    exact without_names
  · exact without_one i hi

/-- **All four claims, word for word as they were saved before any proof.** -/
theorem all_four : ThreeAtLeast ∧ JustThree ∧ ItCanBe ∧ NoneCanGo :=
  ⟨three_at_least, just_three, it_can_be, none_can_go⟩

/-- **One step, and the same step undone.** In a world that meets the nine demands another step meets
them with the same ways just if it does what the step does, or what the step undone does. And these two
are not the same. -/
theorem one_step_and_its_undoing {Q : Type} [Finite Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, Demand W i) :
    (∀ step' : Both Q → Both Q, (∀ i, Demand ⟨W.one, W.two, step'⟩ i) ↔
      (∀ s ∈ W.two, step' s = W.step s) ∨ ∀ s ∈ W.two, step' s = trade (W.step s)) ∧
    ∃ s ∈ W.two, trade (W.step s) ≠ W.step s :=
  ⟨fun step' => no_third_step core h step', the_two_differ (h 0) (h 2) (h 3) (h 5) (h 6)⟩

/-- **Any even number of equal steps will do.** If `2 * m` equal steps are the trade, there are three
questions, one thing is a quantum bit, and `m` steps are half a trade. -/
theorem any_even_number_of_steps (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q) (m : ℕ)
    (hm : 0 < m) (h : ∀ i, i ≠ 6 → Demand W i)
    (h6 : ∀ s ∈ W.two, (W.step^[2 * m]) s = trade s) :
    Fintype.card Q = 3 ∧ QuantumBitsHalfTraded ⟨W.one, W.two, W.step^[m]⟩ :=
  any_even_number core Q W m hm h h6

/-- **Three questions tell all,** however many there are. It is asked that one thing can be in more than
one way, and that some finite number of questions tells these ways apart. -/
theorem three_tell_all {Q : Type*} (W : World Q)
    (hvary : ∃ x ∈ W.one, ∃ y ∈ W.one, x ≠ y)
    (hfin : ∃ (n : ℕ) (e : Fin n → Q), ∀ x ∈ W.one, ∀ y ∈ W.one,
      (∀ i, x (e i) = y (e i)) → x = y)
    (h0 : ∀ s ∈ W.two, ChancesOfTwo s)
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 →
      toss c s t ∈ W.two ∧ W.step (toss c s t) = toss c (W.step s) (W.step t))
    (h : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → Demand W i) :
    ∃ (f : Fin 3 → Q) (step' : Both (Fin 3) → Both (Fin 3)), Function.Injective f ∧
      (∀ q, ∃ c : Option (Fin 3) → ℝ, ∀ x ∈ W.one,
        leaning x q = c none + ∑ i, c (some i) * leaning x (f i)) ∧
      (∀ s ∈ W.two, ∀ t ∈ W.two,
        (∀ i a j b, s (f i) a (f j) b = t (f i) a (f j) b) → s = t) ∧
      (∀ s ∈ W.two, step' (fun i a j b => s (f i) a (f j) b) =
        fun i a j b => W.step s (f i) a (f j) b) ∧
      QuantumBitsHalfTraded ⟨(fun x i a => x (f i) a) '' W.one,
        (fun s i a j b => s (f i) a (f j) b) '' W.two, step'⟩ :=
  three_questions_tell_all core W hvary hfin h0 h1 h

/-- **Still a thing after one step is enough.** -/
theorem after_one_step_is_enough (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q)
    (h : ∀ i, i ≠ 4 → Demand W i)
    (h4 : ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ q b, otherSays (W.step (onTheirOwn x y)) q b ≠ 0 →
      onceHeard (W.step (onTheirOwn x y)) q b ∈ W.one) :
    Fintype.card Q = 3 ∧ QuantumBitsHalfTraded W :=
  just_three_after_one_step core Q W h h4

/-- **The ways of one thing tell the step,** up to going the other way round. -/
theorem the_ways_of_one_tell_the_step {Q : Type} [Finite Q] [Nonempty Q] {W W' : World Q}
    (h : ∀ i, Demand W i) (h' : ∀ i, Demand W' i) (hone : W'.one = W.one) :
    (∀ s ∈ W.two, s ∈ W'.two → W'.step s = W.step s) ∨
      ∀ s ∈ W.two, s ∈ W'.two → W'.step s = trade (W.step s) :=
  ways_of_one_tell_the_step core h h' hone

/-- **Where the trade changes nothing, a step changes nothing.** Take a world with a finite list of
questions, not empty, in which all answers come by chance, a step goes along with coin tosses, each
question asks for something of its own, each can be in any way whatever the other is, and a step leads
from a way in which the two can be to another such way. Then *nothing to trade, nothing happens* says
the same as this: whatever way of two the whole trade leaves as it is, a step leaves as it is, too. -/
theorem where_the_trade_changes_nothing (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q)
    (h0 : Demand W 0) (h1 : Demand W 1) (h2 : Demand W 2) (h3 : Demand W 3) (h5 : Demand W 5) :
    Demand W 7 ↔ ∀ s ∈ W.two, trade s = s → W.step s = s := by
  constructor
  · intro h7 s hs hst
    obtain ⟨T, hT⟩ := World_.step_is_linear h0 h1
    have h := World_.even_part_stays h0 h1 h2 h3 h7 hT (sheet s)
    rw [← World_.sheet_trade, hst, ← two_smul ℝ (sheet s), map_smul, hT s hs] at h
    exact World_.same_of_sheet (h0.2 _ (h5 s hs)) (h0.2 s hs)
      (smul_right_injective _ (two_ne_zero' ℝ) h)
  · intro h x hx
    refine h _ (h3 x hx x hx) ?_
    funext p a q b
    exact mul_comm _ _
end HalfATrade
