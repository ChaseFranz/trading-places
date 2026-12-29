import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import TradingPlaces.Proof.HalfATradeJoint

/-!
# Two things can trade places in two equal steps: it can be, and none can go (part 1)

The words are those of `HalfATradeWords.lean`, where the nine demands are numbered from 0 to 8: 0
*by chance*, 1 *tosses*, 2 *questions*, 3 *each whatever the other*, 4 *still a thing*, 5 *a step*
(it leads from a way in which the two can be to a way in which the two can be), 6 *two steps are the
trade*, 7 *nothing to trade, nothing happens*, 8 *yes and no are only names*.

## What is proved

Claimed, in the namespace `HalfATrade`:

* `it_can_be` (claim C). There is a world with three questions in which all nine demands are met.
* `without_one` (claim D, but for the last demand). Whichever demand is left out, other than the
  last, there is a world that meets the other eight and is not as in claim B. The last demand, that
  yes and no are only names, is not dealt with in this file.

Beyond that, in the namespace `HalfATrade.Worlds`:

* `without_one_not_three`: in each of these eight worlds the number of questions is not three.
* `one_question_without`: without any one of the six demands behind claim A one question is enough.
* `without_nothing_to_trade`, `without_still_a_thing`: worlds with four questions that are no
  quantum bits. `without_nothing_to_trade_ball`: one with three questions and the ball, but with
  another step.
* `four_divides`: in a world with a finite number of questions, at least one, that meets those six
  demands, four divides the number of questions times the number that is larger by one. So claim A
  comes out once more (`three_at_least`). Without *still a thing*, or without *nothing to trade,
  nothing happens*, or if chances may be below nought, each such number can be, and no other finite
  number above nought: 3, 4, 7, 8, 11, 12 and so on (`numbers_without_still_a_thing`,
  `numbers_without_nothing_to_trade`, `numbers_without_bound`).
* `without_questions`: without *questions* there can be any number of them from three on.
* `less_is_enough`: *by chance* and *tosses* ask for more than they need to.
* `both_ways_round`: half a trade can be done one way round and the other.
* `quantum_bits_do`: two quantum bits as in the textbooks, with the square root of the gate that
  trades them as the step, meet all nine demands.
* `two_left_open`: the nine demands do not settle how two things can be together. `two_between`: if
  the ways of one thing are those of the ball and a step is half a trade, then all worlds that meet
  the demands lie between two given ones.

## The way in plain words

*The sheet tells all.* The chances of two things can be read back from their sheet. So a step can be
done on the sheet. A map of sheets gives a step that goes along with a toss, and that done twice is
the trade, if it keeps the one in the corner, goes along with a toss, and done twice turns the sheet
over (`HalfStep`). If it leaves each sheet as it is that is the same for both things, then nothing
happens where there is nothing to trade.

*It can be.* The leanings of one thing fill the ball of radius one, and a step is half a trade. Two
can be together in all ways in which each of the two is still such a thing when the other has
answered, before a step and after it. What is left to show is that two things each on its own are so
after a step. This is an inequality between twelve numbers (`gap_ball`). With both things on the rim
of the ball the square of its crossed part is minus a determinant, four by four, with noughts on the
diagonal (`square_is_det`), and so it is at most the square of the rest. From the rim to the inside
of the ball the inequality goes straight in each of the two things.

*None can go.* One world for each of the eight:

* 0: four questions, and numbers that add up to one but may be below nought (`noBound`).
* 1: one question, and a step that goes by jumps (`byJumps`).
* 2: all answers at even odds always, and a step that does nothing (`evenOdds`).
* 3: two can be together only in ways that a trade leaves as they are (`onlyEven`).
* 4: four questions, and no leaning above one sixth (`smallLeanings`).
* 5: one question, and a step that leads out of the chances and back (`outAndBack`).
* 6: a step that does nothing (`nothingDone`).
* 7: four questions, no leaning above one sixth, and a step that moves the leanings into the matches
  and back (`leaningsMoved`).

*How many questions.* Done twice, a step turns the sign of all that sets the two apart on their
sheet. With `d` questions that takes `d (d + 1) / 2` numbers, and such a turn needs an even number
of them (`even_dimension`). And where this number is even, the places of the sheet can be paired off
(`Pairing`), and a step be made of that.
-/

namespace HalfATrade.Worlds
open HalfATrade

variable {Q : Type*}

/-! ## Sheets, and the chances back from them -/

/-- Yes counts one, no counts minus one. -/
def sg : Bool → ℝ
  | true => 1
  | false => -1

/-- The chances back from a sheet. -/
noncomputable def unsheet (F : Option Q → Option Q → ℝ) : Both Q := fun p a q b =>
  (F none none + sg a * F (some p) none + sg b * F none (some q)
    + sg a * sg b * F (some p) (some q)) / 4

/-- All that is asked of chances of two things, but for the bound: these numbers may be below
nought. -/
structure Tells (s : Both Q) : Prop where
  add_up : ∀ p q, s p true q true + s p true q false + s p false q true + s p false q false = 1
  one_by_itself : ∀ p a q r, s p a q true + s p a q false = s p a r true + s p a r false
  other_by_itself : ∀ q b p r, s p true q b + s p false q b = s r true q b + s r false q b

theorem tells_of {s : Both Q} (h : ChancesOfTwo s) : Tells s :=
  ⟨h.add_up, h.one_by_itself, h.other_by_itself⟩

theorem Tells.chances {s : Both Q} (h : Tells s) (h0 : ∀ p a q b, 0 ≤ s p a q b) :
    ChancesOfTwo s := ⟨h0, h.add_up, h.one_by_itself, h.other_by_itself⟩

/-- The sheet tells all there is to tell of two things. -/
theorem unsheet_sheet {s : Both Q} (h : Tells s) : unsheet (sheet s) = s := by
  funext p a q b
  have h1 := h.add_up p q
  have h2 := h.one_by_itself p true p q
  have h3 := h.one_by_itself p false p q
  have h4 := h.other_by_itself q true q p
  have h5 := h.other_by_itself q false q p
  cases a <;> cases b <;> simp only [unsheet, sheet, sg] <;> linarith

theorem tells_unsheet {F : Option Q → Option Q → ℝ} (h : F none none = 1) :
    Tells (unsheet F) := by
  refine ⟨fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩
  · simp only [unsheet, sg, h]; ring
  · simp only [unsheet, sg, h]; ring
  · simp only [unsheet, sg, h]; ring

theorem sheet_unsheet {F : Option Q → Option Q → ℝ} (h : F none none = 1) :
    sheet (unsheet F) = F := by
  funext i j
  rcases i with _ | p <;> rcases j with _ | q
  · simp only [sheet, h]
  · simp only [sheet, unsheet, sg, h]; ring
  · simp only [sheet, unsheet, sg, h]; ring
  · simp only [sheet, unsheet, sg, h]; ring

theorem unsheet_mix (c : ℝ) (F G : Option Q → Option Q → ℝ) :
    unsheet (fun i j => c * F i j + (1 - c) * G i j) = toss c (unsheet F) (unsheet G) := by
  funext p a q b
  simp only [unsheet, toss]; ring

theorem trade_unsheet (F : Option Q → Option Q → ℝ) :
    trade (unsheet F) = unsheet fun i j => F j i := by
  funext p a q b
  simp only [trade, unsheet]; ring

theorem sheet_trade (s : Both Q) (i j : Option Q) : sheet (trade s) i j = sheet s j i := by
  rcases i with _ | p <;> rcases j with _ | q <;> simp only [sheet, trade]
  ring

theorem sheet_own {x y : Way Q} (hx : ∀ q, x q true + x q false = 1)
    (hy : ∀ q, y q true + y q false = 1) :
    sheet (onTheirOwn x y) = fun i j => row (leaning x) i * row (leaning y) j := by
  funext i j
  rcases i with _ | p <;> rcases j with _ | q <;> simp only [sheet, onTheirOwn, row, leaning]
  · ring
  · linear_combination (y q true - y q false) * hx q
  · linear_combination (x p true - x p false) * hy p
  · ring

theorem sheet_toss (c : ℝ) (s t : Both Q) :
    sheet (toss c s t) = fun i j => c * sheet s i j + (1 - c) * sheet t i j := by
  funext i j
  rcases i with _ | p <;> rcases j with _ | q <;> simp only [sheet, toss] <;> ring

/-! ## Tosses, trades and answers -/

theorem tells_own {x y : Way Q} (hx : ∀ q, x q true + x q false = 1)
    (hy : ∀ q, y q true + y q false = 1) : Tells (onTheirOwn x y) := by
  refine ⟨fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩ <;> simp only [onTheirOwn]
  · linear_combination (y q true + y q false) * hx p + hy q
  · linear_combination x p a * hy q - x p a * hy r
  · linear_combination y q b * hx p - y q b * hx r

theorem tells_toss (c : ℝ) {s t : Both Q} (hs : Tells s) (ht : Tells t) : Tells (toss c s t) := by
  refine ⟨fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩ <;> simp only [toss]
  · linear_combination c * hs.add_up p q + (1 - c) * ht.add_up p q
  · linear_combination c * hs.one_by_itself p a q r + (1 - c) * ht.one_by_itself p a q r
  · linear_combination c * hs.other_by_itself q b p r + (1 - c) * ht.other_by_itself q b p r

theorem tells_trade {s : Both Q} (hs : Tells s) : Tells (trade s) := by
  refine ⟨fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩ <;> simp only [trade]
  · linear_combination hs.add_up q p
  · exact hs.other_by_itself p a q r
  · exact hs.one_by_itself q b p r

theorem chances_own {x y : Way Q} (hx : ChancesOfOne x) (hy : ChancesOfOne y) :
    ChancesOfTwo (onTheirOwn x y) :=
  (tells_own hx.add_up hy.add_up).chances fun p a q b =>
    mul_nonneg (hx.not_below p a) (hy.not_below q b)

theorem chances_toss {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {s t : Both Q} (hs : ChancesOfTwo s)
    (ht : ChancesOfTwo t) : ChancesOfTwo (toss c s t) :=
  (tells_toss c (tells_of hs) (tells_of ht)).chances fun p a q b =>
    add_nonneg (mul_nonneg h0 (hs.not_below p a q b))
      (mul_nonneg (by linarith) (ht.not_below p a q b))

theorem chances_trade {s : Both Q} (hs : ChancesOfTwo s) : ChancesOfTwo (trade s) :=
  (tells_trade (tells_of hs)).chances fun p a q b => hs.not_below q b p a

theorem chances_tossOne {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {x y : Way Q} (hx : ChancesOfOne x)
    (hy : ChancesOfOne y) : ChancesOfOne (tossOne c x y) := by
  refine ⟨fun q a => ?_, fun q => ?_⟩
  · exact add_nonneg (mul_nonneg h0 (hx.not_below q a))
      (mul_nonneg (by linarith) (hy.not_below q a))
  · simp only [tossOne]
    linear_combination c * hx.add_up q + (1 - c) * hy.add_up q

theorem chances_otherNames {x : Way Q} (hx : ChancesOfOne x) : ChancesOfOne (otherNames x) := by
  refine ⟨fun q a => hx.not_below q _, fun q => ?_⟩
  have := hx.add_up q
  simp only [otherNames, Bool.not_true, Bool.not_false]
  linarith

theorem otherSays_own (x y : Way Q) (q : Q) (b : Bool) :
    otherSays (onTheirOwn x y) q b = (x q true + x q false) * y q b := by
  simp only [otherSays, onTheirOwn]; ring

theorem otherSays_toss (c : ℝ) (s t : Both Q) (q : Q) (b : Bool) :
    otherSays (toss c s t) q b = c * otherSays s q b + (1 - c) * otherSays t q b := by
  simp only [otherSays, toss]; ring

theorem otherSays_not_below {s : Both Q} (hs : ChancesOfTwo s) (q : Q) (b : Bool) :
    0 ≤ otherSays s q b := add_nonneg (hs.not_below q true q b) (hs.not_below q false q b)

theorem heard_adds_up {s : Both Q} (hs : Tells s) {q : Q} {b : Bool} (h : otherSays s q b ≠ 0)
    (p : Q) : onceHeard s q b p true + onceHeard s q b p false = 1 := by
  simp only [onceHeard]
  rw [← add_div, hs.other_by_itself q b p q]
  exact div_self h

theorem chances_heard {s : Both Q} (hs : ChancesOfTwo s) {q : Q} {b : Bool}
    (h : otherSays s q b ≠ 0) : ChancesOfOne (onceHeard s q b) :=
  ⟨fun p a => div_nonneg (hs.not_below p a q b) (otherSays_not_below hs q b),
    heard_adds_up (tells_of hs) h⟩

theorem leaning_heard (s : Both Q) (q : Q) (b : Bool) (p : Q) :
    leaning (onceHeard s q b) p = (s p true q b - s p false q b) / otherSays s q b := by
  simp only [leaning, onceHeard]
  rw [sub_div]

theorem leaning_tossOne (c : ℝ) (x y : Way Q) (q : Q) :
    leaning (tossOne c x y) q = c * leaning x q + (1 - c) * leaning y q := by
  simp only [leaning, tossOne]; ring

theorem leaning_otherNames (x : Way Q) (q : Q) : leaning (otherNames x) q = -leaning x q := by
  simp only [leaning, otherNames, Bool.not_true, Bool.not_false]; ring

/-- The way with given leanings. -/
noncomputable def leansBy (X : Q → ℝ) : Way Q := fun q a => (1 + sg a * X q) / 2

theorem leaning_leansBy (X : Q → ℝ) : leaning (leansBy X) = X := by
  funext q; simp only [leaning, leansBy, sg]; ring

theorem leansBy_leaning {x : Way Q} (hx : ∀ q, x q true + x q false = 1) :
    leansBy (leaning x) = x := by
  funext q a
  have := hx q
  cases a <;> simp only [leansBy, leaning, sg] <;> linarith

theorem leansBy_adds_up (X : Q → ℝ) (q : Q) : leansBy X q true + leansBy X q false = 1 := by
  simp only [leansBy, sg]; ring

theorem chances_leansBy {X : Q → ℝ} (h : ∀ q, |X q| ≤ 1) : ChancesOfOne (leansBy X) := by
  refine ⟨fun q a => ?_, leansBy_adds_up X⟩
  have := abs_le.mp (h q)
  cases a <;> simp only [leansBy, sg] <;> linarith [this.1, this.2]

/-- For each question there are two ways that differ in this question alone, if all leanings may be
nought, and may be `r` on one question and nought on the others. -/
theorem apart_in_one [DecidableEq Q] {S : Set (Way Q)} (r : ℝ) (hr : r ≠ 0)
    (h0 : leansBy (fun _ => 0) ∈ S) (h1 : ∀ q, leansBy (fun p => if p = q then r else 0) ∈ S) :
    ∀ q, ∃ x ∈ S, ∃ y ∈ S, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p := by
  intro q
  refine ⟨_, h1 q, _, h0, fun h => hr ?_, fun p hp => ?_⟩
  · have h2 := congrFun h true
    simp only [leansBy, sg, ite_true] at h2
    linarith
  · funext a
    simp only [leansBy, hp, ite_false]

theorem chances_even : ChancesOfOne (leansBy (fun _ : Q => (0 : ℝ))) :=
  chances_leansBy fun _ => by norm_num

theorem chances_sure [DecidableEq Q] (q : Q) :
    ChancesOfOne (leansBy (fun p => if p = q then (1 : ℝ) else 0)) :=
  chances_leansBy fun p => by split_ifs <;> norm_num

theorem chances_differ :
    ∀ q, ∃ x ∈ {x : Way Q | ChancesOfOne x}, ∃ y ∈ {x : Way Q | ChancesOfOne x},
      x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p := by
  classical
  exact apart_in_one 1 one_ne_zero chances_even chances_sure

/-! ## Steps done on the sheets -/

/-- What a map of sheets has to do so that it gives a step: it keeps the one, it goes along with a
toss, and done twice it turns the sheet over. -/
structure HalfStep (T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ) : Prop where
  one : ∀ F, T F none none = F none none
  mix : ∀ c F G, T (fun i j => c * F i j + (1 - c) * G i j) =
    fun i j => c * T F i j + (1 - c) * T G i j
  twice : ∀ F, T (T F) = fun i j => F j i

/-- The step of two things that a map of sheets gives. -/
noncomputable def stepOf (T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ) (s : Both Q) :
    Both Q := unsheet (T (sheet s))

variable {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ}

theorem over_after (hT : HalfStep T) (F : Option Q → Option Q → ℝ) :
    T (fun i j => F j i) = fun i j => T F j i := by
  rw [← hT.twice F, hT.twice (T F)]

theorem one_after (hT : HalfStep T) (s : Both Q) : T (sheet s) none none = 1 := by
  rw [hT.one]; rfl

theorem sheet_stepOf (hT : HalfStep T) (s : Both Q) : sheet (stepOf T s) = T (sheet s) :=
  sheet_unsheet (one_after hT s)

theorem tells_stepOf (hT : HalfStep T) (s : Both Q) : Tells (stepOf T s) :=
  tells_unsheet (one_after hT s)

/-- Two such steps are the trade. -/
theorem stepOf_twice (hT : HalfStep T) {s : Both Q} (hs : Tells s) :
    stepOf T (stepOf T s) = trade s := by
  have h : T (sheet (stepOf T s)) = sheet (trade s) := by
    rw [sheet_stepOf hT, hT.twice]
    funext i j
    exact (sheet_trade s i j).symm
  change unsheet (T (sheet (stepOf T s))) = trade s
  rw [h, unsheet_sheet (tells_trade hs)]

/-- Such a step goes along with a toss. -/
theorem stepOf_toss (hT : HalfStep T) (c : ℝ) (s t : Both Q) :
    stepOf T (toss c s t) = toss c (stepOf T s) (stepOf T t) := by
  unfold stepOf
  rw [sheet_toss, hT.mix, unsheet_mix]

/-- Such a step leaves two alike as they are, each on its own, if the map leaves each sheet as it is
that is the same for both things. -/
theorem stepOf_alike (h : ∀ F, (∀ i j, F i j = F j i) → T F = F) {x : Way Q}
    (hx : ∀ q, x q true + x q false = 1) : stepOf T (onTheirOwn x x) = onTheirOwn x x := by
  have h1 : T (sheet (onTheirOwn x x)) = sheet (onTheirOwn x x) := by
    apply h
    intro i j
    rw [sheet_own hx hx]
    exact mul_comm _ _
  unfold stepOf
  rw [h1, unsheet_sheet (tells_own hx hx)]

/-! ## Worlds with any number of questions -/

/-- **Nothing but even odds.** A thing can be in one way only: each answer is as likely as the
other. -/
noncomputable def evenOdds (Q : Type*) : World Q where
  one := {leansBy fun _ => 0}
  two := {onTheirOwn (leansBy fun _ => 0) (leansBy fun _ => 0)}
  step := id

/-- If all answers of a thing are at even odds always, and a step does nothing, then all demands are
met but *questions*, for any number of questions. -/
theorem evenOdds_meets (j : Fin 9) (hj : j ≠ 2) : Demand (evenOdds Q) j := by
  have hc : ChancesOfOne (leansBy (fun _ : Q => (0 : ℝ))) := chances_even
  have ht : ∀ (c : ℝ) (x : Way Q), tossOne c x x = x := fun c x => by
    funext q a; simp only [tossOne]; ring
  have ht2 : ∀ (c : ℝ) (s : Both Q), toss c s s = s := fun c s => by
    funext p a q b; simp only [toss]; ring
  fin_cases j
  · refine ⟨fun x hx => ?_, fun s hs => ?_⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact hc
    · rw [Set.mem_singleton_iff.mp hs]; exact chances_own hc hc
  · refine ⟨fun x hx y hy c _ _ => ?_, fun s hs t ht' c _ _ => ⟨?_, rfl⟩⟩
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, ht]; rfl
    · rw [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff.mp ht', ht2]; rfl
  · exact absurd rfl hj
  · intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; rfl
  · intro s hs q b h
    rw [Set.mem_singleton_iff.mp hs] at h ⊢
    refine Set.mem_singleton_iff.mpr ?_
    funext p a
    have h1 : otherSays (onTheirOwn (leansBy fun _ : Q => (0 : ℝ)) (leansBy fun _ => 0)) q b
        = leansBy (fun _ : Q => (0 : ℝ)) q b := by
      rw [otherSays_own, leansBy_adds_up, one_mul]
    rw [h1] at h
    simp only [onceHeard]
    rw [h1]
    exact mul_div_cancel_right₀ _ h
  · intro s hs; exact hs
  · intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    funext p a q b
    exact mul_comm _ _
  · intro x _; rfl
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    refine Set.mem_singleton_iff.mpr ?_
    funext q a
    simp only [otherNames, leansBy, mul_zero]

/-- **Only what the trade leaves as it is.** One thing can be in any way. Two can be together only
in such ways that a trade changes nothing. A step does nothing. -/
def onlyEven (Q : Type*) : World Q where
  one := {x | ChancesOfOne x}
  two := {s | ChancesOfTwo s ∧ trade s = s}
  step := id

/-- If one thing can be in any way, two only in such ways that a trade changes nothing, and a step
does nothing, then all demands are met but *each whatever the other*, for any number of questions.
-/
theorem onlyEven_meets (j : Fin 9) (hj : j ≠ 3) : Demand (onlyEven Q) j := by
  fin_cases j
  · exact ⟨fun x hx => hx, fun s hs => hs.1⟩
  · refine ⟨fun x hx y hy c h0 h1 => chances_tossOne h0 h1 hx hy, fun s hs t ht c h0 h1 =>
      ⟨⟨chances_toss h0 h1 hs.1 ht.1, ?_⟩, rfl⟩⟩
    change toss c (trade s) (trade t) = toss c s t
    rw [hs.2, ht.2]
  · exact chances_differ
  · exact absurd rfl hj
  · exact fun s hs q b h => chances_heard hs.1 h
  · exact fun s hs => hs
  · exact fun s hs => hs.2.symm
  · exact fun x _ => rfl
  · exact fun x hx => chances_otherNames hx

/-- **A step that does nothing.** All chances of one thing, all chances of two. -/
def nothingDone (Q : Type*) : World Q where
  one := {x | ChancesOfOne x}
  two := {s | ChancesOfTwo s}
  step := id

/-- If one thing can be in any way, two can be together in any way, and a step does nothing, then
all demands are met but *two steps are the trade*, for any number of questions. -/
theorem nothingDone_meets (j : Fin 9) (hj : j ≠ 6) : Demand (nothingDone Q) j := by
  fin_cases j
  · exact ⟨fun x hx => hx, fun s hs => hs⟩
  · exact ⟨fun x hx y hy c h0 h1 => chances_tossOne h0 h1 hx hy, fun s hs t ht c h0 h1 =>
      ⟨chances_toss h0 h1 hs ht, rfl⟩⟩
  · exact chances_differ
  · exact fun x hx y hy => chances_own hx hy
  · exact fun s hs q b h => chances_heard hs h
  · exact fun s hs => hs
  · exact absurd rfl hj
  · exact fun x _ => rfl
  · exact fun x hx => chances_otherNames hx

/-! ## Worlds with one question -/

/-- How much likelier *yes, no* is than *no, yes*. -/
def tilt (s : Both (Fin 1)) : ℝ := s 0 true 0 false - s 0 false 0 true

/-- How far the four numbers miss the sum one, by quarters. -/
noncomputable def excess (s : Both (Fin 1)) : ℝ :=
  (s 0 true 0 true + s 0 true 0 false + s 0 false 0 true + s 0 false 0 false - 1) / 4

/-- One for *yes, no*, minus one for *no, yes*, else nought. -/
noncomputable def turned (a b : Bool) : ℝ := (sg a - sg b) / 2

/-- **Out and back.** All chances of one coin, all chances of two. What sets the two apart is taken
out and added to all four numbers alike, so that their sum is no longer one. The next step reads it
off there and puts it back the other way round. -/
noncomputable def outAndBack : World (Fin 1) where
  one := {x | ChancesOfOne x}
  two := {s | ChancesOfTwo s}
  step := fun s p a q b =>
    (s p a q b + s q b p a) / 2 + (tilt s - excess s) - excess s / 2 * turned a b

/-- With one question, all chances of one thing and all chances of two, there is a step that leads
out of the chances of two and back, and that meets all demands but *a step leads from a way in which
the two can be to a way in which the two can be*. -/
theorem outAndBack_meets (j : Fin 9) (hj : j ≠ 5) : Demand outAndBack j := by
  fin_cases j
  · exact ⟨fun x hx => hx, fun s hs => hs⟩
  · refine ⟨fun x hx y hy c h0 h1 => chances_tossOne h0 h1 hx hy, fun s hs t ht c h0 h1 =>
      ⟨chances_toss h0 h1 hs ht, ?_⟩⟩
    funext p a q b
    simp only [outAndBack, tilt, excess, toss]
    ring
  · exact chances_differ
  · exact fun x hx y hy => chances_own hx hy
  · exact fun s hs q b h => chances_heard hs h
  · exact absurd rfl hj
  · intro s hs
    have h := hs.add_up 0 0
    funext p a q b
    obtain rfl : p = 0 := Subsingleton.elim _ _
    obtain rfl : q = 0 := Subsingleton.elim _ _
    cases a <;> cases b <;> simp only [outAndBack, tilt, excess, turned, sg, trade] <;> linarith
  · intro x hx
    have h := hx.add_up 0
    have e : excess (onTheirOwn x x) = 0 := by
      simp only [excess, onTheirOwn]
      linear_combination (x 0 true + x 0 false + 1) / 4 * h
    have d : tilt (onTheirOwn x x) = 0 := by simp only [tilt, onTheirOwn]; ring
    funext p a q b
    simp only [outAndBack, e, d, onTheirOwn]
    ring
  · exact fun x hx => chances_otherNames hx

/-- What a step by jumps makes of the tilt `d`, if `w` is how likely it is that the two differ: a
tilt above nought and up to half of `w` is made larger by half of `w`, and one above half of `w` is
taken from half of `w`; below nought it is the same with the signs turned. -/
noncomputable def jump (w d : ℝ) : ℝ :=
  if d = 0 then 0
  else if 0 < d then (if d ≤ w / 2 then d + w / 2 else w / 2 - d)
  else (if -d ≤ w / 2 then d - w / 2 else -(w / 2) - d)

theorem jump_bound {w d : ℝ} (h1 : -w ≤ d) (h2 : d ≤ w) : -w ≤ jump w d ∧ jump w d ≤ w := by
  unfold jump
  split_ifs <;> constructor <;> linarith

theorem jump_twice {w d : ℝ} (h1 : -w ≤ d) (h2 : d ≤ w) : jump w (jump w d) = -d := by
  rcases lt_trichotomy d 0 with h | h | h
  · by_cases h3 : -d ≤ w / 2
    · have e : jump w d = d - w / 2 := by
        unfold jump
        rw [ite_eq_right h.ne, ite_eq_right (not_lt.mpr h.le), ite_eq_left h3]
      rw [e]
      unfold jump
      rw [ite_eq_right (by intro; linarith), ite_eq_right (by intro; linarith),
        ite_eq_right (by intro; linarith)]
      ring
    · have e : jump w d = -(w / 2) - d := by
        unfold jump
        rw [ite_eq_right h.ne, ite_eq_right (not_lt.mpr h.le), ite_eq_right h3]
      rw [e]
      unfold jump
      rw [ite_eq_right (by intro; linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
      ring
  · subst h
    simp only [jump, ite_true, neg_zero]
  · by_cases h3 : d ≤ w / 2
    · have e : jump w d = d + w / 2 := by
        unfold jump
        rw [ite_eq_right h.ne', ite_eq_left h, ite_eq_left h3]
      rw [e]
      unfold jump
      rw [ite_eq_right (by intro; linarith), ite_eq_left (by linarith),
        ite_eq_right (by intro; linarith)]
      ring
    · have e : jump w d = w / 2 - d := by
        unfold jump
        rw [ite_eq_right h.ne', ite_eq_left h, ite_eq_right h3]
      rw [e]
      unfold jump
      rw [ite_eq_right (by intro; linarith), ite_eq_right (by intro; linarith),
        ite_eq_left (by linarith)]
      ring

/-- How likely it is that the two differ. -/
def differ (s : Both (Fin 1)) : ℝ := s 0 true 0 false + s 0 false 0 true

/-- **A step by jumps.** All chances of one coin, all chances of two. A step leaves what the two
have in common and moves the tilt by jumps, so that two steps turn its sign. -/
noncomputable def byJumps : World (Fin 1) where
  one := {x | ChancesOfOne x}
  two := {s | ChancesOfTwo s}
  step := fun s p a q b =>
    (s p a q b + s q b p a) / 2 + jump (differ s) (tilt s) / 2 * turned a b

/-- With one question, all chances of one thing and all chances of two, there is a step that meets
all demands but *tosses*. Of these only the last part fails: the step does not go along with the
toss. -/
theorem byJumps_meets (j : Fin 9) (hj : j ≠ 1) : Demand byJumps j := by
  have bounds : ∀ s : Both (Fin 1), ChancesOfTwo s → -differ s ≤ tilt s ∧ tilt s ≤ differ s := by
    intro s hs
    have h1 := hs.not_below 0 true 0 false
    have h2 := hs.not_below 0 false 0 true
    constructor <;> simp only [differ, tilt] <;> linarith
  fin_cases j
  · exact ⟨fun x hx => hx, fun s hs => hs⟩
  · exact absurd rfl hj
  · exact chances_differ
  · exact fun x hx y hy => chances_own hx hy
  · exact fun s hs q b h => chances_heard hs h
  · intro s hs
    have h3 := jump_bound (bounds s hs).1 (bounds s hs).2
    have h4 := hs.add_up 0 0
    have hall : ∀ p a q b, 0 ≤ byJumps.step s p a q b := by
      intro p a q b
      obtain rfl : p = 0 := Subsingleton.elim _ _
      obtain rfl : q = 0 := Subsingleton.elim _ _
      have hyy := hs.not_below 0 true 0 true
      have hnn := hs.not_below 0 false 0 false
      simp only [byJumps]
      generalize jump (differ s) (tilt s) = k at h3 ⊢
      simp only [differ] at h3
      cases a <;> cases b <;> simp only [turned, sg] <;> linarith [h3.1, h3.2]
    refine ⟨hall, fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      obtain rfl : q = 0 := Subsingleton.elim _ _
      simp only [byJumps, turned, sg]
      linarith
    · obtain rfl : q = r := Subsingleton.elim _ _
      rfl
    · obtain rfl : p = r := Subsingleton.elim _ _
      rfl
  · intro s hs
    have h3 := jump_twice (bounds s hs).1 (bounds s hs).2
    have hw : differ (byJumps.step s) = differ s := by
      simp only [differ, byJumps, turned, sg]; ring
    have hd : tilt (byJumps.step s) = jump (differ s) (tilt s) := by
      generalize hk : jump (differ s) (tilt s) = k
      simp only [byJumps, hk]
      simp only [tilt, turned, sg]; ring
    have hs2 : byJumps.step (byJumps.step s) = fun p a q b =>
        (byJumps.step s p a q b + byJumps.step s q b p a) / 2 + -tilt s / 2 * turned a b := by
      funext p a q b
      rw [← h3, ← hd]
      conv_rhs => rw [← hw]
      rfl
    rw [hs2]
    funext p a q b
    obtain rfl : p = 0 := Subsingleton.elim _ _
    obtain rfl : q = 0 := Subsingleton.elim _ _
    simp only [byJumps]
    generalize jump (differ s) (tilt s) = k
    cases a <;> cases b <;> simp only [tilt, turned, sg, trade] <;> ring
  · intro x hx
    have d : tilt (onTheirOwn x x) = 0 := by simp only [tilt, onTheirOwn]; ring
    funext p a q b
    simp only [byJumps, d, jump, ite_true, onTheirOwn]
    ring
  · exact fun x hx => chances_otherNames hx

/-- **Numbers that need not add up.** One question, and the number for yes is always the same as the
number for no, but it can be any number. -/
def anyNumber : World (Fin 1) where
  one := {x | x 0 true = x 0 false}
  two := {s | ∃ c : ℝ, s = fun _ _ _ _ => c}
  step := id

/-- With one question, if the numbers for yes and for no are the same and need not add up to one,
and a step does nothing, then all demands are met but *by chance*. -/
theorem anyNumber_meets (j : Fin 9) (hj : j ≠ 0) : Demand anyNumber j := by
  have same : ∀ x : Way (Fin 1), x 0 true = x 0 false → ∀ p a, x p a = x 0 true := by
    intro x hx p a
    obtain rfl : p = 0 := Subsingleton.elim _ _
    cases a
    · exact hx.symm
    · rfl
  fin_cases j
  · exact absurd rfl hj
  · refine ⟨fun x hx y hy c _ _ => ?_, ?_⟩
    · change c * x 0 true + (1 - c) * y 0 true = c * x 0 false + (1 - c) * y 0 false
      rw [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy]
    · rintro s ⟨k, rfl⟩ t ⟨l, rfl⟩ c _ _
      exact ⟨⟨c * k + (1 - c) * l, rfl⟩, rfl⟩
  · intro q
    obtain rfl : q = 0 := Subsingleton.elim _ _
    refine ⟨fun _ _ => 0, rfl, fun _ _ => 1, rfl, fun h => ?_, fun p hp =>
      absurd (Subsingleton.elim _ _) hp⟩
    exact zero_ne_one (congrFun h true)
  · intro x hx y hy
    refine ⟨x 0 true * y 0 true, ?_⟩
    funext p a q b
    simp only [onTheirOwn]
    rw [same x hx, same y hy]
  · rintro s ⟨c, rfl⟩ q b _
    rfl
  · exact fun s hs => hs
  · rintro s ⟨c, rfl⟩
    rfl
  · exact fun x _ => rfl
  · intro x hx
    exact (Set.mem_ofPred_eq.mp hx).symm

/-! ## Steps that send the places of a sheet to one another -/

section places

/-- **A step by places.** `h` sends the place `(i, j)` of a sheet to the place `(h i j, h j i)`.
What the two have in common stays; what sets them apart moves from place to place. -/
noncomputable def byPlaces (h : Option Q → Option Q → Option Q) (F : Option Q → Option Q → ℝ) :
    Option Q → Option Q → ℝ := fun i j =>
  (F i j + F j i) / 2 + (F (h i j) (h j i) - F (h j i) (h i j)) / 2

/-- **A pairing of the places.** The corner stays; twice from place to place gives the place with
the two things traded; and a place that holds a leaning goes to a place that holds a match. -/
structure Pairing (h : Option Q → Option Q → Option Q) : Prop where
  corner : h none none = none
  twice : ∀ i j, h (h i j) (h j i) = j
  away : ∀ p, h (some p) none ≠ none ∧ h none (some p) ≠ none

variable {h : Option Q → Option Q → Option Q}

/-- Only the corner goes to the corner. -/
theorem Pairing.not_corner (hh : Pairing h) {i j : Option Q} (hij : ¬(i = none ∧ j = none)) :
    ¬(h i j = none ∧ h j i = none) := by
  rintro ⟨h4, h5⟩
  refine hij ⟨?_, ?_⟩
  · have := hh.twice j i
    rw [h4, h5, hh.corner] at this
    exact this.symm
  · have := hh.twice i j
    rw [h4, h5, hh.corner] at this
    exact this.symm

theorem byPlaces_halfStep (hh : Pairing h) : HalfStep (byPlaces h) := by
  refine ⟨fun F => ?_, fun c F G => ?_, fun F => ?_⟩
  · simp only [byPlaces, hh.corner]; ring
  · funext i j
    simp only [byPlaces]; ring
  · funext i j
    simp only [byPlaces, hh.twice]; ring

theorem byPlaces_alike (h : Option Q → Option Q → Option Q) (F : Option Q → Option Q → ℝ)
    (hF : ∀ i j, F i j = F j i) : byPlaces h F = F := by
  funext i j
  simp only [byPlaces]
  rw [hF j i, hF (h j i) (h i j)]
  ring

/-! ## Without a bound on the chances -/

/-- **No bound on the chances.** For each question the numbers for yes and for no add up to one, but
they may be below nought. A step goes by places. -/
noncomputable def noBoundOf (h : Option Q → Option Q → Option Q) : World Q where
  one := {x | ∀ q, x q true + x q false = 1}
  two := {s | Tells s}
  step := stepOf (byPlaces h)

/-- If the places can be paired, and if the numbers for the answers add up to one but may be below
nought, then there is a step that meets all demands but *by chance*. -/
theorem noBoundOf_meets (hh : Pairing h) (j : Fin 9) (hj : j ≠ 0) : Demand (noBoundOf h) j := by
  have hT := byPlaces_halfStep hh
  fin_cases j
  · exact absurd rfl hj
  · refine ⟨fun x hx y hy c _ _ q => ?_, fun s hs t ht c _ _ =>
      ⟨tells_toss c hs ht, stepOf_toss hT c s t⟩⟩
    simp only [tossOne]
    linear_combination c * hx q + (1 - c) * hy q
  · classical
    exact apart_in_one 1 one_ne_zero (leansBy_adds_up _) fun q => leansBy_adds_up _
  · exact fun x hx y hy => tells_own hx hy
  · exact fun s hs q b h => heard_adds_up hs h
  · exact fun s _ => tells_stepOf hT s
  · exact fun s hs => stepOf_twice hT hs
  · exact fun x hx => stepOf_alike (byPlaces_alike h) hx
  · intro x hx q
    have := hx q
    simp only [otherNames, Bool.not_true, Bool.not_false]
    linarith

/-! ## Small leanings -/

/-- The ways of one thing that lean by at most one sixth on each question. -/
def smallWays (Q : Type*) : Set (Way Q) := {x | ChancesOfOne x ∧ ∀ q, |leaning x q| ≤ 1 / 6}

theorem small_toss {x y : Way Q} (hx : x ∈ smallWays Q) (hy : y ∈ smallWays Q) {c : ℝ}
    (h0 : 0 ≤ c) (h1 : c ≤ 1) : tossOne c x y ∈ smallWays Q := by
  refine ⟨chances_tossOne h0 h1 hx.1 hy.1, fun q => ?_⟩
  have h2 := abs_le.mp (hx.2 q)
  have h3 := abs_le.mp (hy.2 q)
  rw [leaning_tossOne, abs_le]
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

theorem small_differ :
    ∀ q, ∃ x ∈ smallWays Q, ∃ y ∈ smallWays Q, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p := by
  classical
  refine apart_in_one (1 / 6) (by norm_num) ⟨chances_even, fun q => ?_⟩
    fun q => ⟨chances_leansBy fun p => ?_, fun p => ?_⟩
  · rw [leaning_leansBy]; norm_num
  · split_ifs <;> norm_num [abs_of_pos]
  · rw [leaning_leansBy]; split_ifs <;> norm_num [abs_of_pos]

theorem small_otherNames {x : Way Q} (hx : x ∈ smallWays Q) : otherNames x ∈ smallWays Q := by
  refine ⟨chances_otherNames hx.1, fun q => ?_⟩
  rw [leaning_otherNames, abs_neg]
  exact hx.2 q

theorem rows_small {X Y : Q → ℝ} (hX : ∀ q, |X q| ≤ 1 / 6) (hY : ∀ q, |Y q| ≤ 1 / 6)
    {i j : Option Q} (hij : ¬(i = none ∧ j = none)) : |row X i * row Y j| ≤ 1 / 6 := by
  have h1 : |row Y j| ≤ 1 := by
    rcases j with _ | q
    · simp only [row, abs_one, le_refl]
    · exact (hY q).trans (by norm_num)
  rw [abs_mul]
  rcases i with _ | p
  · rcases j with _ | q
    · exact absurd ⟨rfl, rfl⟩ hij
    · simp only [row, abs_one, one_mul]; exact hY q
  · calc |row X (some p)| * |row Y j| ≤ 1 / 6 * 1 :=
        mul_le_mul (hX p) h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 6 := mul_one _

theorem rows_smaller {X Y : Q → ℝ} (hX : ∀ q, |X q| ≤ 1 / 6) (hY : ∀ q, |Y q| ≤ 1 / 6)
    {i j : Option Q} (hi : i ≠ none) (hj : j ≠ none) : |row X i * row Y j| ≤ 1 / 36 := by
  rcases i with _ | p
  · exact absurd rfl hi
  rcases j with _ | q
  · exact absurd rfl hj
  rw [abs_mul]
  calc |row X (some p)| * |row Y (some q)| ≤ 1 / 6 * (1 / 6) :=
        mul_le_mul (hX p) (hY q) (abs_nonneg _) (by norm_num)
    _ = 1 / 36 := by norm_num

/-- If a sheet holds a one and else only numbers of size at most a third, it gives chances. -/
theorem chances_unsheet {F : Option Q → Option Q → ℝ} (h1 : F none none = 1)
    (h : ∀ i j, ¬(i = none ∧ j = none) → |F i j| ≤ 1 / 3) : ChancesOfTwo (unsheet F) := by
  refine (tells_unsheet h1).chances fun p a q b => ?_
  have h2 := abs_le.mp (h (some p) none (by simp))
  have h3 := abs_le.mp (h none (some q) (by simp))
  have h4 := abs_le.mp (h (some p) (some q) (by simp))
  cases a <;> cases b <;> simp only [unsheet, sg, h1] <;>
    linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem byPlaces_small (hh : Pairing h) {F : Option Q → Option Q → ℝ} {r : ℝ}
    (hF : ∀ i j, ¬(i = none ∧ j = none) → |F i j| ≤ r) {i j : Option Q}
    (hij : ¬(i = none ∧ j = none)) : |byPlaces h F i j| ≤ 2 * r := by
  have a1 := abs_le.mp (hF i j hij)
  have a2 := abs_le.mp (hF j i fun h => hij ⟨h.2, h.1⟩)
  have a3 := abs_le.mp (hF _ _ (hh.not_corner hij))
  have a4 := abs_le.mp (hF _ _ fun h => hh.not_corner hij ⟨h.2, h.1⟩)
  rw [abs_le]
  constructor <;> simp only [byPlaces] <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **Small leanings.** No leaning is above one sixth in size. Two can be together in all ways that
give chances before and after a step. A step goes by places. -/
noncomputable def smallLeaningsOf (h : Option Q → Option Q → Option Q) : World Q where
  one := smallWays Q
  two := {s | ChancesOfTwo s ∧ ChancesOfTwo (stepOf (byPlaces h) s)}
  step := stepOf (byPlaces h)

/-- If the places can be paired, no leaning is above one sixth in size, and two can be together in
all ways that give chances before and after a step, then there is a step that meets all demands but
*still a thing*. -/
theorem smallLeaningsOf_meets (hh : Pairing h) (j : Fin 9) (hj : j ≠ 4) :
    Demand (smallLeaningsOf h) j := by
  have hT := byPlaces_halfStep hh
  fin_cases j
  · exact ⟨fun x hx => hx.1, fun s hs => hs.1⟩
  · refine ⟨fun x hx y hy c h0 h1 => small_toss hx hy h0 h1, fun s hs t ht c h0 h1 =>
      ⟨⟨chances_toss h0 h1 hs.1 ht.1, ?_⟩, stepOf_toss hT c s t⟩⟩
    rw [stepOf_toss hT]
    exact chances_toss h0 h1 hs.2 ht.2
  · exact small_differ
  · intro x hx y hy
    refine ⟨chances_own hx.1 hy.1, ?_⟩
    refine chances_unsheet (one_after hT _) fun i j hij => ?_
    have h1 : |byPlaces h (sheet (onTheirOwn x y)) i j| ≤ 2 * (1 / 6) := by
      refine byPlaces_small hh (fun i j hij => ?_) hij
      rw [sheet_own hx.1.add_up hy.1.add_up]
      exact rows_small hx.2 hy.2 hij
    calc |byPlaces h (sheet (onTheirOwn x y)) i j| ≤ 2 * (1 / 6) := h1
      _ = 1 / 3 := by norm_num
  · exact absurd rfl hj
  · intro s hs
    refine ⟨hs.2, ?_⟩
    have h1 : stepOf (byPlaces h) ((smallLeaningsOf h).step s) = trade s :=
      stepOf_twice hT (tells_of hs.1)
    rw [h1]
    exact chances_trade hs.1
  · exact fun s hs => stepOf_twice hT (tells_of hs.1)
  · exact fun x hx => stepOf_alike (byPlaces_alike h) hx.1.add_up
  · exact fun x hx => small_otherNames hx

/-! ## A step that moves leanings into matches -/

open Classical in
/-- One for a place that holds a leaning, minus one for a place that takes its number from such a
place, nought for the others. -/
noncomputable def lift (h : Option Q → Option Q → Option Q) (i j : Option Q) : ℤ :=
  if i = none ∧ j = none then 0
  else if i = none ∨ j = none then 1
  else if h i j = none ∨ h j i = none then -1
  else 0

theorem lift_leaning (h : Option Q → Option Q → Option Q) (p : Q) :
    lift h (some p) none = 1 ∧ lift h none (some p) = 1 := by
  constructor <;> simp [lift]

theorem lift_from (p q : Q) (h1 : h (some p) (some q) = none ∨ h (some q) (some p) = none) :
    lift h (some p) (some q) = -1 := by
  simp only [lift, reduceCtorEq, and_self, or_self, ite_false]
  exact ite_eq_left h1

theorem lift_else (p q : Q) (h1 : ¬(h (some p) (some q) = none ∨ h (some q) (some p) = none)) :
    lift h (some p) (some q) = 0 := by
  simp only [lift, reduceCtorEq, and_self, or_self, ite_false]
  exact ite_eq_right h1

theorem lift_twice (hh : Pairing h) (i j : Option Q) : lift h i j + lift h (h i j) (h j i) = 0 := by
  have t1 := hh.twice i j
  have t2 := hh.twice j i
  rcases i with _ | p <;> rcases j with _ | q
  · rw [hh.corner]; simp [lift]
  · have h1 := hh.away q
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h1.2
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h1.1
    rw [ha, hb] at t1 t2 ⊢
    rw [(lift_leaning h q).2, lift_from a b (Or.inr t2)]
    rfl
  · have h1 := hh.away p
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h1.1
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h1.2
    rw [ha, hb] at t1 t2 ⊢
    rw [(lift_leaning h p).1, lift_from a b (Or.inl t1)]
    rfl
  · have h2 := hh.not_corner (i := some p) (j := some q) (by simp)
    rcases ha : h (some p) (some q) with _ | a <;> rcases hb : h (some q) (some p) with _ | b
    · exact absurd ⟨ha, hb⟩ h2
    · rw [lift_from p q (Or.inl ha), (lift_leaning h b).2]; rfl
    · rw [lift_from p q (Or.inr hb), (lift_leaning h a).1]; rfl
    · rw [ha, hb] at t1 t2
      rw [lift_else p q (by rw [ha, hb]; simp), lift_else a b (by rw [t1, t2]; simp)]
      rfl

/-- A step that moves each number of the sheet to another place. A leaning is three times a match of
before, and a match that takes the place of a leaning is a third of it. -/
noncomputable def intoMatches (h : Option Q → Option Q → Option Q) (F : Option Q → Option Q → ℝ) :
    Option Q → Option Q → ℝ := fun i j => (3 : ℝ) ^ lift h i j * F (h i j) (h j i)

theorem intoMatches_halfStep (hh : Pairing h) : HalfStep (intoMatches h) := by
  refine ⟨fun F => ?_, fun c F G => ?_, fun F => ?_⟩
  · simp only [intoMatches, hh.corner, lift, and_self, ite_true, zpow_zero, one_mul]
  · funext i j
    simp only [intoMatches]; ring
  · funext i j
    simp only [intoMatches, hh.twice]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), lift_twice hh, zpow_zero, one_mul]

/-- Whatever the other answers, the one then leans by at most one sixth on each question. -/
def Within (s : Both Q) : Prop :=
  ∀ p q b, |s p true q b - s p false q b| ≤ 1 / 6 * otherSays s q b

/-- Chances of two things, so that each of the two is still a thing with small leanings when the
other has answered. -/
structure Fair (s : Both Q) : Prop where
  chances : ChancesOfTwo s
  within : Within s
  within' : Within (trade s)

theorem fair_trade {s : Both Q} (hs : Fair s) : Fair (trade s) :=
  ⟨chances_trade hs.chances, hs.within', hs.within⟩

theorem within_toss {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {s t : Both Q} (hs : Within s)
    (ht : Within t) : Within (toss c s t) := by
  intro p q b
  have h2 := abs_le.mp (hs p q b)
  have h3 := abs_le.mp (ht p q b)
  have h4 : 0 ≤ 1 - c := by linarith
  rw [otherSays_toss, abs_le]
  simp only [toss]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2.1 h0, mul_le_mul_of_nonneg_left h3.1 h4]
  · nlinarith [mul_le_mul_of_nonneg_left h2.2 h0, mul_le_mul_of_nonneg_left h3.2 h4]

theorem fair_toss {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {s t : Both Q} (hs : Fair s)
    (ht : Fair t) : Fair (toss c s t) :=
  ⟨chances_toss h0 h1 hs.chances ht.chances, within_toss h0 h1 hs.within ht.within,
    within_toss h0 h1 hs.within' ht.within'⟩

theorem within_unsheet {F : Option Q → Option Q → ℝ} (h1 : F none none = 1)
    (h2 : ∀ p, |F (some p) none| ≤ 1 / 12) (h3 : ∀ q, |F none (some q)| ≤ 1 / 12)
    (h4 : ∀ p q, |F (some p) (some q)| ≤ 1 / 18) : Within (unsheet F) := by
  intro p q b
  have a2 := abs_le.mp (h2 p)
  have a3 := abs_le.mp (h3 q)
  have a4 := abs_le.mp (h4 p q)
  rw [abs_le]
  cases b <;> simp only [unsheet, otherSays, sg, h1] <;> constructor <;>
    linarith [a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem fair_unsheet {F : Option Q → Option Q → ℝ} (h1 : F none none = 1)
    (h2 : ∀ p, |F (some p) none| ≤ 1 / 12) (h3 : ∀ q, |F none (some q)| ≤ 1 / 12)
    (h4 : ∀ p q, |F (some p) (some q)| ≤ 1 / 18) : Fair (unsheet F) := by
  refine ⟨chances_unsheet h1 fun i j hij => ?_, within_unsheet h1 h2 h3 h4, ?_⟩
  · rcases i with _ | p <;> rcases j with _ | q
    · exact absurd ⟨rfl, rfl⟩ hij
    · exact (h3 q).trans (by norm_num)
    · exact (h2 p).trans (by norm_num)
    · exact (h4 p q).trans (by norm_num)
  · rw [trade_unsheet]
    exact within_unsheet h1 h3 h2 fun p q => h4 q p

theorem fair_own {x y : Way Q} (hx : x ∈ smallWays Q) (hy : y ∈ smallWays Q) :
    Fair (onTheirOwn x y) := by
  have h1 : ∀ {x y : Way Q}, x ∈ smallWays Q → y ∈ smallWays Q → Within (onTheirOwn x y) := by
    intro x y hx hy p q b
    rw [otherSays_own, hx.1.add_up, one_mul]
    simp only [onTheirOwn]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hy.1.not_below q b)]
    exact mul_le_mul_of_nonneg_right (hx.2 p) (hy.1.not_below q b)
  have h2 : trade (onTheirOwn x y) = onTheirOwn y x := by
    funext p a q b; exact mul_comm _ _
  exact ⟨chances_own hx.1 hy.1, h1 hx hy, by rw [h2]; exact h1 hy hx⟩

/-- Two things with small leanings, each on its own, are fair after such a step. -/
theorem fair_after (hh : Pairing h) {x y : Way Q} (hx : x ∈ smallWays Q) (hy : y ∈ smallWays Q) :
    Fair (stepOf (intoMatches h) (onTheirOwn x y)) := by
  have hs := sheet_own hx.1.add_up hy.1.add_up
  refine fair_unsheet (one_after (intoMatches_halfStep hh) _) (fun p => ?_) (fun q => ?_)
    fun p q => ?_
  · rw [hs]
    simp only [intoMatches, (lift_leaning h p).1, zpow_one]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have := rows_smaller hx.2 hy.2 (hh.away p).1 (hh.away p).2
    linarith
  · rw [hs]
    simp only [intoMatches, (lift_leaning h q).2, zpow_one]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have := rows_smaller hx.2 hy.2 (hh.away q).2 (hh.away q).1
    linarith
  · rw [hs]
    by_cases h1 : h (some p) (some q) = none ∨ h (some q) (some p) = none
    · have h4 := rows_small hx.2 hy.2 (hh.not_corner (i := some p) (j := some q) (by simp))
      simp only [intoMatches, lift_from p q h1]
      rw [abs_mul, zpow_neg_one, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
      linarith
    · have h4 := rows_smaller hx.2 hy.2 (fun e => h1 (Or.inl e)) (fun e => h1 (Or.inr e))
      simp only [intoMatches, lift_else p q h1, zpow_zero, one_mul]
      linarith

/-- **Leanings into matches.** No leaning is above one sixth in size. Two can be together in all
ways in which each of the two is still such a thing when the other has answered, before a step and
after it. A step moves the leanings into the matches and back. -/
noncomputable def leaningsMovedOf (h : Option Q → Option Q → Option Q) : World Q where
  one := smallWays Q
  two := {s | Fair s ∧ Fair (stepOf (intoMatches h) s)}
  step := stepOf (intoMatches h)

/-- If the places can be paired, no leaning is above one sixth in size, and two can be together in
all ways in which each of the two is still such a thing when the other has answered, before a step
and after it, then there is a step that meets all demands but *nothing to trade, nothing happens*.
-/
theorem leaningsMovedOf_meets (hh : Pairing h) (j : Fin 9) (hj : j ≠ 7) :
    Demand (leaningsMovedOf h) j := by
  have hT := intoMatches_halfStep hh
  fin_cases j
  · exact ⟨fun x hx => hx.1, fun s hs => hs.1.chances⟩
  · refine ⟨fun x hx y hy c h0 h1 => small_toss hx hy h0 h1, fun s hs t ht c h0 h1 =>
      ⟨⟨fair_toss h0 h1 hs.1 ht.1, ?_⟩, stepOf_toss hT c s t⟩⟩
    rw [stepOf_toss hT]
    exact fair_toss h0 h1 hs.2 ht.2
  · exact small_differ
  · exact fun x hx y hy => ⟨fair_own hx hy, fair_after hh hx hy⟩
  · intro s hs q b hne
    refine ⟨chances_heard hs.1.chances hne, fun p => ?_⟩
    have h2 : 0 < otherSays s q b :=
      lt_of_le_of_ne (otherSays_not_below hs.1.chances q b) (Ne.symm hne)
    rw [leaning_heard, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    exact hs.1.within p q b
  · intro s hs
    refine ⟨hs.2, ?_⟩
    have h1 : stepOf (intoMatches h) ((leaningsMovedOf h).step s) = trade s :=
      stepOf_twice hT (tells_of hs.1.chances)
    rw [h1]
    exact fair_trade hs.1
  · exact fun s hs => stepOf_twice hT (tells_of hs.1.chances)
  · exact absurd rfl hj
  · exact fun x hx => small_otherNames hx

end places

/-! ## Four questions -/

/-- The places *not asked* and the four questions, numbered from nought to four. -/
def number : Option (Fin 4) → Fin 5
  | none => 0
  | some i => i.succ

/-- The place with a number. -/
def place (k : Fin 5) : Option (Fin 4) := Fin.cases none some k

/-- **A pairing for four questions:** twice the one number less the other, counted round five. -/
def roundFive (i j : Option (Fin 4)) : Option (Fin 4) := place (2 * number j - number i)

theorem roundFive_pairing : Pairing roundFive := ⟨by decide, by decide, by decide⟩

/-- Four questions, and no bound on the chances. -/
noncomputable def noBound : World (Fin 4) := noBoundOf roundFive

/-- Four questions, and small leanings. -/
noncomputable def smallLeanings : World (Fin 4) := smallLeaningsOf roundFive

/-- Four questions, small leanings, and a step that moves them into the matches and back. -/
noncomputable def leaningsMoved : World (Fin 4) := leaningsMovedOf roundFive

/-! ## Rules that are not below nought -/

/-- A sheet is good if, whatever answer the other gives, no rule *one less a leaning* gives a number
below nought for the one. The leaning is taken along any line, with all squares adding up to one. -/
def Good [Fintype Q] [DecidableEq Q] (F : Option Q → Option Q → ℝ) : Prop :=
  ∀ n : Q → ℝ, ∑ q, n q ^ 2 = 1 → ∀ q b, 0 ≤ ofSheet F (lessThan n) (twiceTheChance q (sg b))

theorem sg_sq (a : Bool) : sg a ^ 2 = 1 := by cases a <;> norm_num [sg]

/-- The chance of an answer is a rule *one less a leaning*, too. -/
theorem lessThan_one [DecidableEq Q] (q : Q) (b : ℝ) :
    lessThan (fun p => if p = q then -b else 0) = twiceTheChance q b := by
  funext i
  rcases i with _ | p
  · rfl
  · simp only [lessThan, twiceTheChance]
    split_ifs <;> simp

section rules

variable [Fintype Q]

theorem square_one [DecidableEq Q] (q : Q) (b : Bool) :
    ∑ p, (if p = q then -sg b else 0) ^ 2 = 1 := by
  simp [ite_pow, sg_sq]

theorem ofSheet_mix (c : ℝ) (F G : Option Q → Option Q → ℝ) (e f : Option Q → ℝ) :
    ofSheet (fun i j => c * F i j + (1 - c) * G i j) e f =
      c * ofSheet F e f + (1 - c) * ofSheet G e f := by
  simp only [ofSheet, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ofSheet_rows (x y e f : Option Q → ℝ) :
    ofSheet (fun i j => x i * y j) e f = ofRow e x * ofRow f y := by
  simp only [ofSheet, ofRow, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ofRow_lessThan (n : Q → ℝ) (x : Option Q → ℝ) :
    ofRow (lessThan n) x = x none - ∑ q, n q * x (some q) := by
  simp only [ofRow, Fintype.sum_option, lessThan, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

variable [DecidableEq Q]

theorem ofRow_twice (q : Q) (b : ℝ) (x : Option Q → ℝ) :
    ofRow (twiceTheChance q b) x = x none + b * x (some q) := by
  simp only [ofRow, Fintype.sum_option, twiceTheChance, one_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem ofSheet_twice (F : Option Q → Option Q → ℝ) (e : Option Q → ℝ) (q : Q)
    (b : ℝ) : ofSheet F e (twiceTheChance q b) =
      ofRow e (fun i => F i none + b * F i (some q)) := by
  have h : ofSheet F e (twiceTheChance q b) =
      ∑ i, e i * ofRow (twiceTheChance q b) (F i) := by
    simp only [ofSheet, ofRow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  simp only [ofRow_twice]
  rfl

/-- What a rule for the one gives, once the other has said `b` to `q`: twice how likely that answer
is, less twice the rule's leaning. -/
theorem rule_heard {s : Both Q} (hs : Tells s) (n : Q → ℝ) (q : Q) (b : Bool) :
    ofSheet (sheet s) (lessThan n) (twiceTheChance q (sg b)) =
      2 * (otherSays s q b - ∑ p, n p * (s p true q b - s p false q b)) := by
  have h3 : sheet s none none + sg b * sheet s none (some q) = 2 * otherSays s q b := by
    have := hs.add_up q q
    cases b <;> simp only [sheet, sg, otherSays] <;> linarith
  have h4 : ∀ p, sheet s (some p) none + sg b * sheet s (some p) (some q) =
      2 * (s p true q b - s p false q b) := by
    intro p
    have h5 := hs.one_by_itself p true p q
    have h6 := hs.one_by_itself p false p q
    cases b <;> simp only [sheet, sg] <;> linarith
  rw [ofSheet_twice, ofRow_lessThan, h3, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h4]; ring

/-- A good sheet gives no chance below nought. -/
theorem Good.not_below {s : Both Q} (hs : Tells s) (hG : Good (sheet s))
    (p : Q) (a : Bool) (q : Q) (b : Bool) : 0 ≤ s p a q b := by
  have h := hG _ (square_one p a) q b
  rw [lessThan_one, ofSheet_twice, ofRow_twice] at h
  have h1 : unsheet (sheet s) p a q b = s p a q b := by rw [unsheet_sheet hs]
  rw [← h1]
  simp only [unsheet]
  linarith

theorem Good.chances {s : Both Q} (hs : Tells s) (hG : Good (sheet s)) : ChancesOfTwo s :=
  hs.chances (hG.not_below hs)

theorem good_mix {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {F G : Option Q → Option Q → ℝ} (hF : Good F)
    (hG : Good G) : Good (fun i j => c * F i j + (1 - c) * G i j) := by
  intro n hn q b
  rw [ofSheet_mix]
  exact add_nonneg (mul_nonneg h0 (hF n hn q b)) (mul_nonneg (by linarith) (hG n hn q b))

omit [DecidableEq Q] in
theorem less_not_below {n X : Q → ℝ} (hn : ∑ q, n q ^ 2 ≤ 1) (hX : ∑ q, X q ^ 2 ≤ 1) :
    0 ≤ ofRow (lessThan n) (row X) := by
  rw [ofRow_lessThan]
  have h : ∑ q, n q * X q ≤ ∑ q, (n q ^ 2 + X q ^ 2) / 2 :=
    Finset.sum_le_sum fun q _ => by nlinarith [sq_nonneg (n q - X q)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  simp only [row]
  linarith

theorem good_own {X Y : Q → ℝ} (hX : ∑ q, X q ^ 2 ≤ 1) (hY : ∑ q, Y q ^ 2 ≤ 1) :
    Good (fun i j => row X i * row Y j) := by
  intro n hn q b
  rw [ofSheet_rows, ← lessThan_one]
  exact mul_nonneg (less_not_below hn.le hX) (less_not_below (square_one q b).le hY)

omit [DecidableEq Q] in
/-- If no rule along a line gives more than `r` for `w`, then `w` is not longer than `r`. -/
theorem not_longer {w : Q → ℝ} {r : ℝ}
    (h : ∀ n : Q → ℝ, ∑ q, n q ^ 2 = 1 → ∑ q, n q * w q ≤ r) : ∑ q, w q ^ 2 ≤ r ^ 2 := by
  have h0 : 0 ≤ ∑ q, w q ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg _
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1]; positivity
  · have h2 := Real.sq_sqrt h0
    have h3 := Real.sqrt_pos.mpr h1
    generalize √(∑ q, w q ^ 2) = l at h2 h3
    have h4 := h (fun q => w q / l) (by
      simp only [div_pow]
      rw [← Finset.sum_div, ← h2]
      exact div_self (by positivity))
    have h5 : ∑ q, w q / l * w q = l := by
      have h6 : ∑ q, w q / l * w q = (∑ q, w q ^ 2) / l := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [h6, ← h2, sq, mul_div_assoc, div_self h3.ne', mul_one]
    rw [h5] at h4
    rw [← h2]
    exact pow_le_pow_left₀ h3.le h4 2

/-- **Still a thing.** If the sheet of two is good, then the leanings of the one after an answer of
the other lie in the ball of radius one. -/
theorem heard_in_ball {s : Both Q} (hs : Tells s) (hG : Good (sheet s)) {q : Q}
    {b : Bool} (h : otherSays s q b ≠ 0) : ∑ p, leaning (onceHeard s q b) p ^ 2 ≤ 1 := by
  have h1 : ∑ p, (s p true q b - s p false q b) ^ 2 ≤ otherSays s q b ^ 2 := by
    refine not_longer fun n hn => ?_
    have h2 := hG n hn q b
    rw [rule_heard hs] at h2
    linarith
  simp only [leaning_heard, div_pow]
  rw [← Finset.sum_div]
  have h8 : 0 < otherSays s q b ^ 2 := by positivity
  rw [div_le_one h8]
  exact h1

/-- And the other way round: if after each answer of the other the leanings of the one lie in the
ball of radius one, the sheet is good. -/
theorem good_of_heard {s : Both Q} (hs : ChancesOfTwo s)
    (h : ∀ q b, otherSays s q b ≠ 0 → ∑ p, leaning (onceHeard s q b) p ^ 2 ≤ 1) :
    Good (sheet s) := by
  intro n hn q b
  rw [rule_heard (tells_of hs)]
  by_cases hP : otherSays s q b = 0
  · have h1 : ∀ p, s p true q b - s p false q b = 0 := by
      intro p
      have h2 := hs.other_by_itself q b p q
      have h3 := hs.not_below p true q b
      have h4 := hs.not_below p false q b
      change _ = otherSays s q b at h2
      rw [hP] at h2
      linarith
    simp only [h1, hP, mul_zero, Finset.sum_const_zero, sub_zero, le_refl]
  · have h1 := less_not_below hn.le (h q b hP)
    rw [ofRow_lessThan] at h1
    simp only [row, leaning_heard] at h1
    have h2 : ∑ p, n p * (s p true q b - s p false q b) =
        otherSays s q b * ∑ p, n p * ((s p true q b - s p false q b) / otherSays s q b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp
    rw [h2]
    have h3 := mul_nonneg (otherSays_not_below hs q b) h1
    linarith

end rules

/-! ## The inequality -/

/-- The left side of the inequality, as a function of its twelve numbers. -/
def gap (n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 : ℝ) : ℝ :=
  (1 - (n0 * x0 + n1 * x1 + n2 * x2)) * (1 - (m0 * y0 + m1 * y1 + m2 * y2)) +
  (1 - (m0 * x0 + m1 * x1 + m2 * x2)) * (1 - (n0 * y0 + n1 * y1 + n2 * y2)) +
  ((n0 - m0) * (x1 * y2 - x2 * y1) + (n1 - m1) * (x2 * y0 - x0 * y2) +
    (n2 - m2) * (x0 * y1 - x1 * y0) +
    (x0 - y0) * (n1 * m2 - n2 * m1) + (x1 - y1) * (n2 * m0 - n0 * m2) +
    (x2 - y2) * (n0 * m1 - n1 * m0))

/-- The determinant of a symmetric table, four by four. -/
def det4 (d1 d2 d3 d4 a b c d e f : ℝ) : ℝ :=
  d1 * d2 * d3 * d4 - d1 * d2 * b ^ 2 - d1 * d3 * d ^ 2 - d1 * d4 * f ^ 2 - d2 * d3 * e ^ 2
    - d2 * d4 * c ^ 2 - d3 * d4 * a ^ 2 + 2 * d1 * f * b * d + 2 * d2 * c * b * e
    + 2 * d3 * a * d * e + 2 * d4 * a * c * f + a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 + e ^ 2 * f ^ 2
    - 2 * a * b * c * d - 2 * a * b * e * f - 2 * c * d * e * f

/-- The square of the crossed part is minus a determinant. In that table each of the four lists
stands against each, with one less their product; so there are noughts on the diagonal if all four
are on the rim. -/
theorem square_is_det (n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 : ℝ) :
    ((n0 - m0) * (x1 * y2 - x2 * y1) + (n1 - m1) * (x2 * y0 - x0 * y2) +
      (n2 - m2) * (x0 * y1 - x1 * y0) +
      (x0 - y0) * (n1 * m2 - n2 * m1) + (x1 - y1) * (n2 * m0 - n0 * m2) +
      (x2 - y2) * (n0 * m1 - n1 * m0)) ^ 2 =
    -det4 (1 - (n0 ^ 2 + n1 ^ 2 + n2 ^ 2)) (1 - (m0 ^ 2 + m1 ^ 2 + m2 ^ 2))
      (1 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) (1 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2))
      (1 - (n0 * m0 + n1 * m1 + n2 * m2)) (1 - (x0 * y0 + x1 * y1 + x2 * y2))
      (1 - (n0 * x0 + n1 * x1 + n2 * x2)) (1 - (m0 * y0 + m1 * y1 + m2 * y2))
      (1 - (n0 * y0 + n1 * y1 + n2 * y2)) (1 - (m0 * x0 + m1 * x1 + m2 * x2)) := by
  unfold det4
  ring

/-- Two lists of three whose squares add up to at most one have a product of at most one. -/
theorem product_le_one {n0 n1 n2 x0 x1 x2 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 ≤ 1)
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 ≤ 1) : 0 ≤ 1 - (n0 * x0 + n1 * x1 + n2 * x2) := by
  nlinarith [sq_nonneg (n0 - x0), sq_nonneg (n1 - x1), sq_nonneg (n2 - x2)]

/-- The inequality with both things on the rim. -/
theorem gap_rim {n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hm : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 = 1) (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) :
    0 ≤ gap n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 := by
  have key := square_is_det n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2
  rw [hn, hm, hx, hy] at key
  have c0 := product_le_one hn.le hx.le
  have d0 := product_le_one hm.le hy.le
  have e0 := product_le_one hn.le hy.le
  have f0 := product_le_one hm.le hx.le
  unfold gap
  generalize (n0 - m0) * (x1 * y2 - x2 * y1) + (n1 - m1) * (x2 * y0 - x0 * y2) +
      (n2 - m2) * (x0 * y1 - x1 * y0) +
      (x0 - y0) * (n1 * m2 - n2 * m1) + (x1 - y1) * (n2 * m0 - n0 * m2) +
      (x2 - y2) * (n0 * m1 - n1 * m0) = l at key ⊢
  generalize 1 - (n0 * m0 + n1 * m1 + n2 * m2) = a at key
  generalize 1 - (x0 * y0 + x1 * y1 + x2 * y2) = b at key
  generalize 1 - (n0 * x0 + n1 * x1 + n2 * x2) = c at key c0 ⊢
  generalize 1 - (m0 * y0 + m1 * y1 + m2 * y2) = d at key d0 ⊢
  generalize 1 - (n0 * y0 + n1 * y1 + n2 * y2) = e at key e0 ⊢
  generalize 1 - (m0 * x0 + m1 * x1 + m2 * x2) = f at key f0 ⊢
  have h1 : l ^ 2 = 4 * (c * d) * (f * e) - (a * b - c * d - f * e) ^ 2 := by
    rw [key]; unfold det4; ring
  have h2 : 0 ≤ c * d := mul_nonneg c0 d0
  have h3 : 0 ≤ f * e := mul_nonneg f0 e0
  have h4 : l ^ 2 ≤ (c * d + f * e) ^ 2 := by
    nlinarith [sq_nonneg (a * b - c * d - f * e), sq_nonneg (c * d - f * e)]
  linarith [(abs_le_of_sq_le_sq' h4 (add_nonneg h2 h3)).1]

/-- What goes straight and is not below nought at `c` and at `-c` is not below nought in between. -/
theorem between {a b c x : ℝ} (hc : 0 ≤ c) (hx : x ^ 2 ≤ c ^ 2) (h1 : 0 ≤ a + b * c)
    (h2 : 0 ≤ a + b * -c) : 0 ≤ a + b * x := by
  obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' hx hc
  rcases le_total 0 b with hb | hb
  · nlinarith
  · nlinarith

/-- The inequality with the one thing anywhere in the ball and the other on the rim. -/
theorem gap_half {n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hm : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 = 1) (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 ≤ 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) :
    0 ≤ gap n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 := by
  have h0 : 0 ≤ 1 - x1 ^ 2 - x2 ^ 2 := by nlinarith [sq_nonneg x0]
  have hc : √(1 - x1 ^ 2 - x2 ^ 2) ^ 2 = 1 - x1 ^ 2 - x2 ^ 2 := Real.sq_sqrt h0
  have hc0 := Real.sqrt_nonneg (1 - x1 ^ 2 - x2 ^ 2)
  generalize √(1 - x1 ^ 2 - x2 ^ 2) = c at hc hc0
  have straight : ∀ t, gap n0 n1 n2 m0 m1 m2 t x1 x2 y0 y1 y2 =
      gap n0 n1 n2 m0 m1 m2 0 x1 x2 y0 y1 y2 + (gap n0 n1 n2 m0 m1 m2 1 x1 x2 y0 y1 y2 -
        gap n0 n1 n2 m0 m1 m2 0 x1 x2 y0 y1 y2) * t := by
    intro t; unfold gap; ring
  have h1 : 0 ≤ gap n0 n1 n2 m0 m1 m2 c x1 x2 y0 y1 y2 :=
    gap_rim hn hm (by rw [hc]; ring) hy
  have h2 : 0 ≤ gap n0 n1 n2 m0 m1 m2 (-c) x1 x2 y0 y1 y2 :=
    gap_rim hn hm (by rw [neg_sq, hc]; ring) hy
  rw [straight] at h1 h2 ⊢
  exact between hc0 (by rw [hc]; linarith) h1 h2

/-- **The inequality in the ball.** Take two lists of three on the rim of the ball of radius one,
and two more anywhere in the ball. Then `gap` is not below nought for the four. -/
theorem gap_ball {n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hm : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 = 1) (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 ≤ 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 ≤ 1) :
    0 ≤ gap n0 n1 n2 m0 m1 m2 x0 x1 x2 y0 y1 y2 := by
  have h0 : 0 ≤ 1 - y1 ^ 2 - y2 ^ 2 := by nlinarith [sq_nonneg y0]
  have hc : √(1 - y1 ^ 2 - y2 ^ 2) ^ 2 = 1 - y1 ^ 2 - y2 ^ 2 := Real.sq_sqrt h0
  have hc0 := Real.sqrt_nonneg (1 - y1 ^ 2 - y2 ^ 2)
  generalize √(1 - y1 ^ 2 - y2 ^ 2) = c at hc hc0
  have straight : ∀ t, gap n0 n1 n2 m0 m1 m2 x0 x1 x2 t y1 y2 =
      gap n0 n1 n2 m0 m1 m2 x0 x1 x2 0 y1 y2 + (gap n0 n1 n2 m0 m1 m2 x0 x1 x2 1 y1 y2 -
        gap n0 n1 n2 m0 m1 m2 x0 x1 x2 0 y1 y2) * t := by
    intro t; unfold gap; ring
  have h1 : 0 ≤ gap n0 n1 n2 m0 m1 m2 x0 x1 x2 c y1 y2 :=
    gap_half hn hm hx (by rw [hc]; ring)
  have h2 : 0 ≤ gap n0 n1 n2 m0 m1 m2 x0 x1 x2 (-c) y1 y2 :=
    gap_half hn hm hx (by rw [neg_sq, hc]; ring)
  rw [straight] at h1 h2 ⊢
  exact between hc0 (by rw [hc]; linarith) h1 h2

/-! ## Half a trade -/

/-- Where the half trade takes what it puts in a place of the sheet. -/
def threePlaces : Option (Fin 3) → Option (Fin 3) → Option (Fin 3)
  | none, none => none
  | none, some k => some (k + 1)
  | some k, none => some (k + 2)
  | some i, some j => if j = i + 1 then some (i + 2) else if j = i + 2 then none else some i

theorem threePlaces_pairing : Pairing threePlaces := ⟨rfl, by decide, by decide⟩

theorem threePlaces_pairing' : Pairing (fun i j => threePlaces j i) :=
  ⟨rfl, by decide, by decide⟩

theorem crossed_places (F : Option (Fin 3) → Option (Fin 3) → ℝ) (i j : Option (Fin 3)) :
    crossed F i j = F (threePlaces i j) (threePlaces j i) -
      F (threePlaces j i) (threePlaces i j) := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [crossed, threePlaces, sub_self]
  · fin_cases j <;> simp [crossed, threePlaces]
  · fin_cases i <;> simp [crossed, threePlaces]
  · fin_cases i <;> fin_cases j <;> simp [crossed, threePlaces]

/-- Half a trade is a step by places. -/
theorem halfTrade_places : halfTrade 1 = byPlaces threePlaces := by
  funext F i j
  simp only [halfTrade, byPlaces, crossed_places]
  ring

/-- Half a trade the other way round is a step by places, too. -/
theorem halfTrade_places' : halfTrade (-1) = byPlaces (fun i j => threePlaces j i) := by
  funext F i j
  simp only [halfTrade, byPlaces, crossed_places]
  ring

/-- Half a trade, one way round or the other, does what a map of sheets has to do for a step. -/
theorem halfTrade_halfStep {way : ℝ} (hw : way = 1 ∨ way = -1) : HalfStep (halfTrade way) := by
  rcases hw with rfl | rfl
  · rw [halfTrade_places]
    exact byPlaces_halfStep threePlaces_pairing
  · rw [halfTrade_places']
    exact byPlaces_halfStep threePlaces_pairing'

/-- Half a trade leaves a sheet as it is, if that is the same for both things. -/
theorem halfTrade_alike (way : ℝ) (F : Option (Fin 3) → Option (Fin 3) → ℝ)
    (hF : ∀ i j, F i j = F j i) : halfTrade way F = F := by
  funext i j
  simp only [halfTrade, crossed_places]
  rw [hF j i, hF (threePlaces j i) (threePlaces i j)]
  ring

/-- What a rule for each thing gives for a sheet of two with three questions, written out. -/
theorem ofSheet_three (F : Option (Fin 3) → Option (Fin 3) → ℝ) (n m : Fin 3 → ℝ) :
    ofSheet F (lessThan n) (lessThan m) = F none none
      - (m 0 * F none (some 0) + m 1 * F none (some 1) + m 2 * F none (some 2))
      - (n 0 * F (some 0) none + n 1 * F (some 1) none + n 2 * F (some 2) none)
      + (n 0 * m 0 * F (some 0) (some 0) + n 0 * m 1 * F (some 0) (some 1)
        + n 0 * m 2 * F (some 0) (some 2) + n 1 * m 0 * F (some 1) (some 0)
        + n 1 * m 1 * F (some 1) (some 1) + n 1 * m 2 * F (some 1) (some 2)
        + n 2 * m 0 * F (some 2) (some 0) + n 2 * m 1 * F (some 2) (some 1)
        + n 2 * m 2 * F (some 2) (some 2)) := by
  simp only [ofSheet, Fintype.sum_option, Fin.sum_univ_three, lessThan]
  ring

/-- **What has to be shown so that it can be.** Take two things, each on its own, with leanings in
the ball of radius one, and do half a trade, one way round or the other. Then no two rules *one less
a leaning*, one for each thing, give a number below nought. -/
theorem half_not_below {way : ℝ} (hw : way = 1 ∨ way = -1) {X Y n m : Fin 3 → ℝ}
    (hX : ∑ q, X q ^ 2 ≤ 1) (hY : ∑ q, Y q ^ 2 ≤ 1) (hn : ∑ q, n q ^ 2 = 1)
    (hm : ∑ q, m q ^ 2 = 1) :
    0 ≤ ofSheet (halfTrade way fun i j => row X i * row Y j) (lessThan n) (lessThan m) := by
  rw [Fin.sum_univ_three] at hX hY hn hm
  rw [ofSheet_three]
  rcases hw with rfl | rfl
  · have h := gap_ball hn hm hX hY
    unfold gap at h
    simp [halfTrade, crossed, row]
    linarith
  · have h := gap_ball hm hn hX hY
    unfold gap at h
    simp [halfTrade, crossed, row]
    linarith

theorem good_half {way : ℝ} (hw : way = 1 ∨ way = -1) (X Y : Fin 3 → ℝ) (hX : ∑ q, X q ^ 2 ≤ 1)
    (hY : ∑ q, Y q ^ 2 ≤ 1) : Good (halfTrade way fun i j => row X i * row Y j) := by
  intro n hn q b
  rw [← lessThan_one]
  exact half_not_below hw hX hY hn (square_one q b)

/-! ## Worlds of the ball -/

/-- The ways of one thing that give chances and whose leanings lie in the ball of radius one. -/
def ballWays (Q : Type*) [Fintype Q] : Set (Way Q) :=
  {x | ChancesOfOne x ∧ ∑ q, leaning x q ^ 2 ≤ 1}

/-- **A world of the ball**, for a given step of sheets and a given condition on sheets. The ways of
one thing are those of the ball. Two can be together in all ways whose sheets meet the condition. -/
noncomputable def ballWorldOf [Fintype Q]
    (T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ)
    (P : (Option Q → Option Q → ℝ) → Prop) : World Q where
  one := ballWays Q
  two := {s | Tells s ∧ P (sheet s)}
  step := stepOf T

theorem leansBy_mem_ball [Fintype Q] {X : Q → ℝ} (hX : ∑ q, X q ^ 2 ≤ 1) :
    leansBy X ∈ ballWays Q := by
  refine ⟨chances_leansBy fun q => ?_, by rw [leaning_leansBy]; exact hX⟩
  have h2 : X q ^ 2 ≤ ∑ i, X i ^ 2 :=
    Finset.single_le_sum (f := fun i => X i ^ 2) (fun i _ => sq_nonneg (X i)) (Finset.mem_univ q)
  exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact h2.trans hX)

section balls

variable [Fintype Q] [DecidableEq Q]

/-- A world of the ball meets the demands, if its step of sheets does what it has to do, and if the
condition on sheets goes along with a toss, holds for two things each on its own, holds after a step
if it held before, and holds only for good sheets. *Nothing to trade, nothing happens* needs one
thing more: the step has to leave each sheet as it is that is the same for both things. -/
theorem ballWorldOf_meets {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ}
    {P : (Option Q → Option Q → ℝ) → Prop} (hT : HalfStep T)
    (hmix : ∀ c, 0 ≤ c → c ≤ 1 → ∀ F G, P F → P G → P fun i j => c * F i j + (1 - c) * G i j)
    (hown : ∀ X Y : Q → ℝ, ∑ q, X q ^ 2 ≤ 1 → ∑ q, Y q ^ 2 ≤ 1 → P fun i j => row X i * row Y j)
    (hstep : ∀ F, P F → P (T F)) (hgood : ∀ F, P F → Good F) (j : Fin 9)
    (h7 : j ≠ 7 ∨ ∀ F, (∀ i j, F i j = F j i) → T F = F) : Demand (ballWorldOf T P) j := by
  fin_cases j
  · exact ⟨fun x hx => hx.1, fun s hs => (hgood _ hs.2).chances hs.1⟩
  · refine ⟨fun x hx y hy c h0 h1 => ⟨chances_tossOne h0 h1 hx.1 hy.1, ?_⟩,
      fun s hs t ht c h0 h1 => ⟨⟨tells_toss c hs.1 ht.1, ?_⟩, stepOf_toss hT c s t⟩⟩
    · have h2 : ∑ q, leaning (tossOne c x y) q ^ 2 ≤
          ∑ q, (c * leaning x q ^ 2 + (1 - c) * leaning y q ^ 2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [leaning_tossOne]
        nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
          (sq_nonneg (leaning x q - leaning y q))]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
      nlinarith [hx.2, hy.2]
    · rw [sheet_toss]
      exact hmix c h0 h1 _ _ hs.2 ht.2
  · exact apart_in_one 1 one_ne_zero (leansBy_mem_ball (by simp))
      fun q => leansBy_mem_ball (by simp)
  · intro x hx y hy
    refine ⟨tells_own hx.1.add_up hy.1.add_up, ?_⟩
    rw [sheet_own hx.1.add_up hy.1.add_up]
    exact hown _ _ hx.2 hy.2
  · exact fun s hs q b h =>
      ⟨chances_heard ((hgood _ hs.2).chances hs.1) h, heard_in_ball hs.1 (hgood _ hs.2) h⟩
  · intro s hs
    refine ⟨tells_stepOf hT s, ?_⟩
    change P (sheet (stepOf T s))
    rw [sheet_stepOf hT]
    exact hstep _ hs.2
  · exact fun s hs => stepOf_twice hT hs.1
  · rcases h7 with h7 | h7
    · exact absurd rfl h7
    · exact fun x hx => stepOf_alike h7 hx.1.add_up
  · refine fun x hx => ⟨chances_otherNames hx.1, ?_⟩
    simp only [leaning_otherNames, neg_sq]
    exact hx.2

/-- A sheet is good for both if it is good, and good as well with the two things traded. -/
def GoodForBoth (F : Option Q → Option Q → ℝ) : Prop := Good F ∧ Good fun i j => F j i

/-- **The largest world of the ball**, for a given step of sheets. Two can be together in all ways
whose sheets are good for both before a step and after it. -/
noncomputable def largest (T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ) : World Q :=
  ballWorldOf T fun F => GoodForBoth F ∧ GoodForBoth (T F)

theorem good_own_both {X Y : Q → ℝ} (hX : ∑ q, X q ^ 2 ≤ 1) (hY : ∑ q, Y q ^ 2 ≤ 1) :
    GoodForBoth (fun i j => row X i * row Y j) := by
  refine ⟨good_own hX hY, ?_⟩
  have h : (fun i j => row X j * row Y i) = fun i j => row Y i * row X j := by
    funext i j; exact mul_comm _ _
  change Good fun i j => row X j * row Y i
  rw [h]
  exact good_own hY hX

theorem good_step_both {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ} (hT : HalfStep T)
    (h3 : ∀ X Y : Q → ℝ, ∑ q, X q ^ 2 ≤ 1 → ∑ q, Y q ^ 2 ≤ 1 →
      Good (T fun i j => row X i * row Y j)) {X Y : Q → ℝ} (hX : ∑ q, X q ^ 2 ≤ 1)
    (hY : ∑ q, Y q ^ 2 ≤ 1) : GoodForBoth (T fun i j => row X i * row Y j) := by
  refine ⟨h3 X Y hX hY, ?_⟩
  have h : (fun i j => T (fun i j => row X i * row Y j) j i) =
      T fun i j => row Y i * row X j := by
    rw [← over_after hT]
    congr 1
    funext i j; exact mul_comm _ _
  rw [h]
  exact h3 Y X hY hX

/-- The largest world of the ball meets the demands, if its step of sheets does what it has to do
and two things of the ball, each on its own, have a good sheet after a step. *Nothing to trade,
nothing happens* needs one thing more: the step has to leave each sheet as it is that is the same
for both things. -/
theorem largest_meets {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ} (hT : HalfStep T)
    (h3 : ∀ X Y : Q → ℝ, ∑ q, X q ^ 2 ≤ 1 → ∑ q, Y q ^ 2 ≤ 1 →
      Good (T fun i j => row X i * row Y j)) (j : Fin 9)
    (h7 : j ≠ 7 ∨ ∀ F, (∀ i j, F i j = F j i) → T F = F) : Demand (largest T) j := by
  refine ballWorldOf_meets hT (fun c h0 h1 F G hF hG => ⟨?_, ?_⟩)
    (fun X Y hX hY => ⟨good_own_both hX hY, good_step_both hT h3 hX hY⟩) (fun F hF => ⟨hF.2, ?_⟩)
    (fun F hF => hF.1.1) j h7
  · exact ⟨good_mix h0 h1 hF.1.1 hG.1.1, good_mix h0 h1 hF.1.2 hG.1.2⟩
  · rw [hT.mix]; exact ⟨good_mix h0 h1 hF.2.1 hG.2.1, good_mix h0 h1 hF.2.2 hG.2.2⟩
  · rw [hT.twice]; exact ⟨hF.1.2, hF.1.1⟩

omit [DecidableEq Q] in
/-- Two answer by chance, and the one is still a thing of the ball when the other has answered. -/
def StillOfBall (s : Both Q) : Prop :=
  ChancesOfTwo s ∧ ∀ q b, otherSays s q b ≠ 0 → onceHeard s q b ∈ ballWays Q

/-- Good sheets are those of two that answer by chance and of which the one is still a thing of the
ball when the other has answered. -/
theorem good_iff {s : Both Q} (hs : Tells s) : Good (sheet s) ↔ StillOfBall s :=
  ⟨fun h => ⟨h.chances hs, fun _ _ hne =>
      ⟨chances_heard (h.chances hs) hne, heard_in_ball hs h hne⟩⟩,
    fun h => good_of_heard h.1 fun q b hne => (h.2 q b hne).2⟩

/-- **The largest world of the ball in the words of the demands.** Two can be together there in a
way just if, both before a step and after it, they answer by chance and each of the two is still a
thing of the ball when the other has answered. -/
theorem largest_two {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ} (hT : HalfStep T)
    {s : Both Q} : s ∈ (largest T).two ↔ (StillOfBall s ∧ StillOfBall (trade s)) ∧
      StillOfBall ((largest T).step s) ∧ StillOfBall (trade ((largest T).step s)) := by
  have key : ∀ t : Both Q, Tells t →
      (GoodForBoth (sheet t) ↔ StillOfBall t ∧ StillOfBall (trade t)) := by
    intro t ht
    have h1 : (fun i j => sheet t j i) = sheet (trade t) := by
      funext i j; exact (sheet_trade t i j).symm
    unfold GoodForBoth
    rw [h1, good_iff ht, good_iff (tells_trade ht)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [← sheet_stepOf hT] at h3
    exact ⟨(key s h1).mp h2, (key _ (tells_stepOf hT s)).mp h3⟩
  · rintro ⟨h2, h3⟩
    have h1 := tells_of h2.1.1
    refine ⟨h1, (key s h1).mpr h2, ?_⟩
    rw [← sheet_stepOf hT]
    exact (key _ (tells_stepOf hT s)).mpr h3

end balls

/-! ## Three questions: it can be -/

/-- **The world with three questions in which all is met.** The leanings of one thing fill the ball
of radius one, a step is half a trade, one way round or the other, and two can be together in all
ways whose sheets are good for both before a step and after it. -/
noncomputable def threeQuestions (way : ℝ) : World (Fin 3) := largest (halfTrade way)

theorem threeQuestions_meets {way : ℝ} (hw : way = 1 ∨ way = -1) (j : Fin 9) :
    Demand (threeQuestions way) j :=
  largest_meets (halfTrade_halfStep hw) (good_half hw) j (Or.inr (halfTrade_alike way))

/-- Rows go over to rows in other coordinates. -/
theorem inCoordinates_rows [Fintype Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (X Y : Q → ℝ) :
    inCoordinates g (fun i j => row X i * row Y j) = fun i j => row (g X) i * row (g Y) j := by
  funext i j
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [inCoordinates, row]
  · simp only [inCoordinates, row, one_mul]
  · simp only [inCoordinates, row, mul_one]
  · simp only [inCoordinates, row]
    have h1 : ∀ p, g (fun q => X p * Y q) j = X p * g Y j := by
      intro p
      have : (fun q => X p * Y q) = X p • Y := by funext q; rfl
      rw [this, map_smul]; rfl
    have h2 : (fun p => g (fun q => X p * Y q) j) = g Y j • X := by
      funext p
      rw [h1, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Each world of the ball with three questions whose step is half a trade, one way round or the
other, is as claim B says: its thing is a quantum bit, and its step is half a trade. -/
theorem ball_quantum {way : ℝ} (hw : way = 1 ∨ way = -1)
    (P : (Option (Fin 3) → Option (Fin 3) → ℝ) → Prop) :
    QuantumBitsHalfTraded (ballWorldOf (halfTrade way) P) := by
  refine ⟨LinearEquiv.refl ℝ _, ?_, way, hw, fun s hs => ?_⟩
  · have h1 : (fun x => (LinearEquiv.refl ℝ (Fin 3 → ℝ)) (leaning x)) ''
        (ballWorldOf (halfTrade way) P).one = {v | ∑ i, v i ^ 2 ≤ 1} := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx.2
      · exact fun hv => ⟨leansBy v, leansBy_mem_ball hv, leaning_leansBy v⟩
    rw [h1]
    exact (isClosed_le (by fun_prop) continuous_const).closure_eq
  · have h2 : ∀ F : Option (Fin 3) → Option (Fin 3) → ℝ,
        inCoordinates (LinearEquiv.refl ℝ (Fin 3 → ℝ)).toLinearMap F = F := by
      intro F
      funext i j
      rcases i with _ | i <;> rcases j with _ | j <;> rfl
    rw [h2, h2]
    exact sheet_stepOf (halfTrade_halfStep hw) s

/-! ## Three questions, and a half turn after the half trade -/

/-- The signs of a half turn about the third question. -/
noncomputable def turnSign : Option (Fin 3) → ℝ
  | none => 1
  | some i => if i = 2 then 1 else -1

/-- Both things are turned by half about the third question. -/
noncomputable def halfTurn (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    Option (Fin 3) → Option (Fin 3) → ℝ := fun i j => turnSign i * turnSign j * F i j

/-- Half a trade, and then a half turn of both. -/
noncomputable def turnedTrade (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    Option (Fin 3) → Option (Fin 3) → ℝ := halfTurn (halfTrade 1 F)

theorem turnSign_sq (i : Option (Fin 3)) : turnSign i * turnSign i = 1 := by
  rcases i with _ | i
  · simp only [turnSign, mul_one]
  · simp only [turnSign]; split_ifs <;> norm_num

theorem turnSign_places (i j : Option (Fin 3)) :
    turnSign (threePlaces i j) * turnSign (threePlaces j i) = turnSign i * turnSign j := by
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · fin_cases j <;> simp [turnSign, threePlaces]
  · fin_cases i <;> simp [turnSign, threePlaces]
  · fin_cases i <;> fin_cases j <;> simp [turnSign, threePlaces]

theorem halfTurn_halfTrade (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    halfTrade 1 (halfTurn F) = halfTurn (halfTrade 1 F) := by
  funext i j
  simp only [halfTrade_places, byPlaces, halfTurn]
  rw [turnSign_places, turnSign_places]
  ring

theorem turnedTrade_halfStep : HalfStep turnedTrade := by
  have h := halfTrade_halfStep (Or.inl rfl)
  refine ⟨fun F => ?_, fun c F G => ?_, fun F => ?_⟩
  · simp only [turnedTrade, halfTurn, turnSign, h.one, one_mul]
  · funext i j
    simp only [turnedTrade, halfTurn, h.mix]
    ring
  · funext i j
    simp only [turnedTrade]
    rw [halfTurn_halfTrade, h.twice]
    simp only [halfTurn]
    linear_combination (F j i) * turnSign i * turnSign i * turnSign_sq j + F j i * turnSign_sq i

theorem good_turned (X Y : Fin 3 → ℝ) (hX : ∑ q, X q ^ 2 ≤ 1) (hY : ∑ q, Y q ^ 2 ≤ 1) :
    Good (turnedTrade fun i j => row X i * row Y j) := by
  have h1 : ∀ n : Fin 3 → ℝ, ∑ q, n q ^ 2 ≤ 1 → ∑ q, (turnSign (some q) * n q) ^ 2 ≤ 1 := by
    intro n hn
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) hn
    linear_combination n q ^ 2 * turnSign_sq (some q)
  have h2 : ∀ (n : Fin 3 → ℝ) i, row (fun q => turnSign (some q) * n q) i =
      turnSign i * row n i := by
    intro n i
    rcases i with _ | i
    · simp only [row, turnSign, mul_one]
    · simp only [row]
  have h3 : (turnedTrade fun i j => row X i * row Y j) = halfTrade 1 fun i j =>
      row (fun q => turnSign (some q) * X q) i * row (fun q => turnSign (some q) * Y q) j := by
    unfold turnedTrade
    rw [← halfTurn_halfTrade]
    congr 1
    funext i j
    simp only [halfTurn, h2]
    ring
  rw [h3]
  exact good_half (Or.inl rfl) _ _ (h1 X hX) (h1 Y hY)

/-- **A half turn after the half trade.** Three questions, one thing as in `threeQuestions`, and a
step that is half a trade and then a half turn of both things about the third question. -/
noncomputable def turnedQuestions : World (Fin 3) := largest turnedTrade

theorem turnedQuestions_meets (j : Fin 9) (hj : j ≠ 7) : Demand turnedQuestions j :=
  largest_meets turnedTrade_halfStep good_turned j (Or.inl hj)

/-- In that world the step is not half a trade, whatever the coordinates: two alike are not left as
they are. -/
theorem turnedQuestions_other : ¬QuantumBitsHalfTraded turnedQuestions := by
  rintro ⟨g, -, way, -, h⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin 3 → ℝ, X = fun p => if p = 0 then 1 else 0 := ⟨_, rfl⟩
  have hx : leansBy X ∈ turnedQuestions.one := leansBy_mem_ball (by rw [hX]; simp)
  have hs := turnedQuestions_meets 3 (by decide) _ hx _ hx
  have h1 := h _ hs
  have h2 : sheet (onTheirOwn (leansBy X) (leansBy X)) = fun i j => row X i * row X j := by
    rw [sheet_own (leansBy_adds_up X) (leansBy_adds_up X), leaning_leansBy]
  have h3 : sheet (turnedQuestions.step (onTheirOwn (leansBy X) (leansBy X))) =
      fun i j => row (-X) i * row (-X) j := by
    change sheet (stepOf turnedTrade _) = _
    rw [sheet_stepOf turnedTrade_halfStep, h2, turnedTrade,
      halfTrade_alike 1 _ fun i j => mul_comm _ _]
    have h4 : ∀ i, turnSign i * row X i = row (-X) i := by
      intro i
      rcases i with _ | i
      · simp only [turnSign, row, mul_one]
      · rw [hX]
        fin_cases i <;> simp [turnSign, row]
    funext i j
    simp only [halfTurn]
    rw [← h4, ← h4]
    ring
  rw [h2, h3, inCoordinates_rows, inCoordinates_rows,
    halfTrade_alike way _ fun i j => mul_comm _ _] at h1
  have h5 : ∀ i, g X i = 0 := by
    intro i
    have h6 := congrFun (congrFun h1 (some i)) none
    simp only [row, mul_one, map_neg, Pi.neg_apply] at h6
    have h7 : -(g X i) = g X i := h6
    linarith
  have h8 : g X = 0 := funext h5
  have h9 : X = 0 := by
    have := congrArg g.symm h8
    simpa using this
  have h10 := congrFun h9 0
  rw [hX] at h10
  simp at h10

/-! ## Without one -/

/-- **The number three needs each of these eight.** Leave out any one of the nine demands but the
last, that yes and no are only names. Then there is a world that meets the other eight and in which
the number of questions is not three. -/
theorem without_one_not_three (i : Fin 9) (hi : i ≠ 8) : ∃ (n : ℕ) (W : World (Fin (n + 1))),
    (∀ j, j ≠ i → Demand W j) ∧ n + 1 ≠ 3 := by
  fin_cases i
  · exact ⟨3, noBound, noBoundOf_meets roundFive_pairing, by decide⟩
  · exact ⟨0, byJumps, byJumps_meets, by decide⟩
  · exact ⟨0, evenOdds (Fin 1), evenOdds_meets, by decide⟩
  · exact ⟨0, onlyEven (Fin 1), onlyEven_meets, by decide⟩
  · exact ⟨3, smallLeanings, smallLeaningsOf_meets roundFive_pairing, by decide⟩
  · exact ⟨0, outAndBack, outAndBack_meets, by decide⟩
  · exact ⟨0, nothingDone (Fin 1), nothingDone_meets, by decide⟩
  · exact ⟨3, leaningsMoved, leaningsMovedOf_meets roundFive_pairing, by decide⟩
  · exact absurd rfl hi

end HalfATrade.Worlds

/-! ## What is claimed -/

namespace HalfATrade
open Worlds

/-- **C. It can be.** There is a world with three questions in which all nine demands are met. -/
theorem it_can_be : ItCanBe := ⟨threeQuestions 1, threeQuestions_meets (Or.inl rfl)⟩

/-- **D. None can go, but for the last.** Whichever of the nine demands is left out, other than the
last, there is a world that meets the other eight and is not as in claim B. -/
theorem without_one (i : Fin 9) (hi : i ≠ 8) : ∃ (n : ℕ) (W : World (Fin (n + 1))),
    (∀ j, j ≠ i → Demand W j) ∧ ¬(n + 1 = 3 ∧ QuantumBitsHalfTraded W) := by
  obtain ⟨n, W, h, hn⟩ := without_one_not_three i hi
  exact ⟨n, W, h, fun h3 => hn h3.1⟩

end HalfATrade

/-! ## Beyond the claims: what is needed for *three at least* -/

namespace HalfATrade.Worlds
open HalfATrade

variable {Q : Type*}

/-- **Each of the six demands behind claim A is needed there.** Leave out *by chance*, *tosses*,
*questions*, *each whatever the other*, *a step leads from a way in which the two can be to a way in
which the two can be*, or *two steps are the trade*. Then there is a world with one question only
that meets all the other eight. -/
theorem one_question_without (i : Fin 9) (hi : i ∉ ({4, 7, 8} : Set (Fin 9))) :
    ∃ W : World (Fin 1), ∀ j, j ≠ i → Demand W j := by
  fin_cases i
  · exact ⟨anyNumber, anyNumber_meets⟩
  · exact ⟨byJumps, byJumps_meets⟩
  · exact ⟨evenOdds (Fin 1), evenOdds_meets⟩
  · exact ⟨onlyEven (Fin 1), onlyEven_meets⟩
  · exact absurd (by simp) hi
  · exact ⟨outAndBack, outAndBack_meets⟩
  · exact ⟨nothingDone (Fin 1), nothingDone_meets⟩
  · exact absurd (by simp) hi
  · exact absurd (by simp) hi

/-- **Without *nothing to trade, nothing happens* there need not be three questions, nor a quantum
bit.** There is a world with four questions that meets the other eight demands. One thing can there
be in just the ways that give chances and lean by at most one sixth on each question. -/
theorem without_nothing_to_trade :
    ∃ W : World (Fin 4), (∀ j, j ≠ 7 → Demand W j) ∧
      W.one = {x | ChancesOfOne x ∧ ∀ q, |leaning x q| ≤ 1 / 6} :=
  ⟨leaningsMoved, leaningsMovedOf_meets roundFive_pairing, rfl⟩

/-- **Without *still a thing* it is the same.** There is a world with four questions that meets the
other eight demands. One thing can there be in just the ways that give chances and lean by at most
one sixth on each question. -/
theorem without_still_a_thing :
    ∃ W : World (Fin 4), (∀ j, j ≠ 4 → Demand W j) ∧
      W.one = {x | ChancesOfOne x ∧ ∀ q, |leaning x q| ≤ 1 / 6} :=
  ⟨smallLeanings, smallLeaningsOf_meets roundFive_pairing, rfl⟩

/-- **Without *nothing to trade, nothing happens* the step is not settled either, even if there are
three questions and one thing is a quantum bit.** There is a world with three questions that meets
the other eight demands, in which one thing can be in just the ways that give chances and whose
leanings lie in the ball of radius one, and which is not as in claim B. -/
theorem without_nothing_to_trade_ball :
    ∃ W : World (Fin 3), (∀ j, j ≠ 7 → Demand W j) ∧
      W.one = {x | ChancesOfOne x ∧ ∑ q, leaning x q ^ 2 ≤ 1} ∧ ¬QuantumBitsHalfTraded W :=
  ⟨turnedQuestions, turnedQuestions_meets, rfl, turnedQuestions_other⟩

/-- **The world shown for claim C is as claim B says, and it can be done both ways round.** For each
of the two ways round there is a world with three questions that meets all nine demands, whose thing
is a quantum bit, and whose step is half a trade that way round, in the coordinates of the three
questions themselves. -/
theorem both_ways_round {way : ℝ} (hw : way = 1 ∨ way = -1) :
    ∃ W : World (Fin 3), (∀ j, Demand W j) ∧ QuantumBitsHalfTraded W ∧
      ∀ s ∈ W.two, sheet (W.step s) = halfTrade way (sheet s) :=
  ⟨threeQuestions way, threeQuestions_meets hw, ball_quantum hw _,
    fun s _ => sheet_stepOf (halfTrade_halfStep hw) s⟩

/-! ## Beyond the claims: what is asked twice -/

/-- **What is asked of one thing need not be asked.** Take a world with at least one question in
which two things answer by chance, a coin toss between two ways of two things is again such a way,
each can be in any way whatever the other is, and the one is still a thing when the other has
answered. Then one thing answers by chance, too, and a coin toss between two ways of one thing is
again a way of one thing. -/
theorem one_comes_out [Nonempty Q] {W : World Q} (h0 : ∀ s ∈ W.two, ChancesOfTwo s)
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 → toss c s t ∈ W.two)
    (h3 : Demand W 3) (h4 : Demand W 4) :
    (∀ x ∈ W.one, ChancesOfOne x) ∧
      ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ W.one := by
  have prod : ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ p q,
      (x p true + x p false) * (y q true + y q false) = 1 := by
    intro x hx y hy p q
    have h := (h0 _ (h3 x hx y hy)).add_up p q
    simp only [onTheirOwn] at h
    linarith
  have sums : ∀ x ∈ W.one, ∀ q, x q true + x q false = 1 := by
    intro x hx q
    have h := prod x hx x hx q q
    rcases mul_self_eq_one_iff.mp h with h5 | h5
    · exact h5
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, x q b ≠ 0 := by
        by_contra hn
        have h6 : ∀ b, x q b = 0 := fun b => by
          by_contra h7; exact hn ⟨b, h7⟩
        rw [h6, h6] at h5
        norm_num at h5
      have hne : otherSays (onTheirOwn x x) q b ≠ 0 := by
        rw [otherSays_own, h5]
        intro h6
        exact hb (by linarith)
      have hz := h4 _ (h3 x hx x hx) q b hne
      have h7 := prod _ hz x hx q q
      have h8 : onceHeard (onTheirOwn x x) q b q true + onceHeard (onTheirOwn x x) q b q false
          = 1 := by
        simp only [onceHeard]
        rw [← add_div]
        exact div_self hne
      rw [h8, h5] at h7
      norm_num at h7
  refine ⟨fun x hx => ⟨fun q a => ?_, sums x hx⟩, fun x hx y hy c hc0 hc1 => ?_⟩
  · have h5 := (h0 _ (h3 x hx x hx)).not_below q a q true
    have h6 := (h0 _ (h3 x hx x hx)).not_below q a q false
    have h7 := sums x hx q
    simp only [onTheirOwn] at h5 h6
    have h8 : x q a = x q a * x q true + x q a * x q false := by rw [← mul_add, h7, mul_one]
    rw [h8]
    exact add_nonneg h5 h6
  · obtain ⟨q⟩ := ‹Nonempty Q›
    obtain ⟨b, hb⟩ : ∃ b, x q b ≠ 0 := by
      by_contra hn
      have h6 : ∀ b, x q b = 0 := fun b => by
        by_contra h7; exact hn ⟨b, h7⟩
      have h5 := sums x hx q
      rw [h6, h6] at h5
      norm_num at h5
    have h5 : otherSays (toss c (onTheirOwn x x) (onTheirOwn y x)) q b = x q b := by
      rw [otherSays_toss, otherSays_own, otherSays_own, sums x hx, sums y hy]
      ring
    have h6 := h4 _ (h1 _ (h3 x hx x hx) _ (h3 y hy x hx) c hc0 hc1) q b (by rw [h5]; exact hb)
    have h7 : onceHeard (toss c (onTheirOwn x x) (onTheirOwn y x)) q b = tossOne c x y := by
      funext p a
      simp only [onceHeard]
      rw [h5, div_eq_iff hb]
      simp only [toss, onTheirOwn, tossOne]
      ring
    rw [← h7]
    exact h6

/-- **What is asked of the chances of two things need hardly be asked.** Take a world in which one
thing answers by chance, the four numbers of two things add up to one for each two questions, a coin
toss between two ways of two things is again such a way, each question asks for something of its
own, each can be in any way whatever the other is, the one is still a thing when the other has
answered, a step leads from a way in which the two can be to a way in which the two can be, and two
steps are the trade. Then no number of two things is below nought, and how likely an answer of the
one is does not hang on what the other is asked, nor the other way round. -/
theorem two_comes_out {W : World Q} (h0 : ∀ x ∈ W.one, ChancesOfOne x)
    (hadd : ∀ s ∈ W.two, ∀ p q,
      s p true q true + s p true q false + s p false q true + s p false q false = 1)
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 → toss c s t ∈ W.two)
    (h2 : Demand W 2) (h3 : Demand W 3) (h4 : Demand W 4) (h5 : Demand W 5) (h6 : Demand W 6) :
    ∀ s ∈ W.two, ChancesOfTwo s := by
  -- there is a way that can answer `b` to `q`
  have can : ∀ q b, ∃ z ∈ W.one, 0 < z q b := by
    intro q b
    obtain ⟨x, hx, y, hy, hne, -⟩ := h2 q
    by_contra hn
    have h7 : ∀ z ∈ W.one, z q b = 0 := fun z hz =>
      le_antisymm (not_lt.mp fun h => hn ⟨z, hz, h⟩) ((h0 z hz).not_below q b)
    refine hne (funext fun a => ?_)
    have a1 := (h0 x hx).add_up q
    have a2 := (h0 y hy).add_up q
    have a3 := h7 x hx
    have a4 := h7 y hy
    cases a <;> cases b <;> linarith
  -- what the one is like after an answer, for a toss with two things each on its own
  have mix : ∀ s ∈ W.two, ∀ x ∈ W.one, ∀ z ∈ W.one, ∀ q b c, 0 ≤ c → c ≤ 1 →
      c * otherSays s q b + (1 - c) * z q b ≠ 0 →
      ChancesOfOne fun p a => (c * s p a q b + (1 - c) * (x p a * z q b)) /
        (c * otherSays s q b + (1 - c) * z q b) := by
    intro s hs x hx z hz q b c hc0 hc1 hne
    have e : otherSays (toss c s (onTheirOwn x z)) q b =
        c * otherSays s q b + (1 - c) * z q b := by
      rw [otherSays_toss, otherSays_own, (h0 x hx).add_up, one_mul]
    have h7 := h0 _ (h4 _ (h1 s hs _ (h3 x hx z hz) c hc0 hc1) q b (by rw [e]; exact hne))
    unfold onceHeard at h7
    rw [e] at h7
    exact h7
  -- the two numbers for the one add up to how likely the answer of the other is
  have sums : ∀ s ∈ W.two, ∀ q b p, s p true q b + s p false q b = otherSays s q b := by
    intro s hs q b p
    obtain ⟨z, hz, hpos⟩ := can q b
    by_cases hP : otherSays s q b = 0
    · have hne : 1 / 2 * otherSays s q b + (1 - 1 / 2) * z q b ≠ 0 := by
        rw [hP]; intro h; linarith
      have h7 := (mix s hs z hz z hz q b (1 / 2) (by norm_num) (by norm_num) hne).add_up p
      rw [← add_div, div_eq_iff hne] at h7
      have h8 := (h0 z hz).add_up p
      have h9 : z p true * z q b + z p false * z q b = z q b := by rw [← add_mul, h8, one_mul]
      linarith
    · have hne : 1 * otherSays s q b + (1 - 1) * z q b ≠ 0 := by
        intro h; exact hP (by linarith)
      have h7 := (mix s hs z hz z hz q b 1 (by norm_num) (by norm_num) hne).add_up p
      rw [← add_div, div_eq_iff hne] at h7
      linarith
  -- if the other cannot give an answer, all numbers with that answer are nought
  have nought : ∀ s ∈ W.two, ∀ q b, otherSays s q b = 0 → ∀ p a, s p a q b = 0 := by
    intro s hs q b hP
    obtain ⟨z, hz, hpos⟩ := can q b
    have low : ∀ p a, 0 ≤ s p a q b := by
      intro p a
      by_contra hn
      have hn := not_le.mp hn
      have hd : 0 < z q b - s p a q b := by linarith
      obtain ⟨ε, hε⟩ : ∃ ε, ε = -s p a q b / (2 * (z q b - s p a q b)) := ⟨_, rfl⟩
      have e1 : ε * (z q b - s p a q b) = -s p a q b / 2 := by
        rw [hε]; field_simp
      have e0 : 0 < ε := by rw [hε]; exact div_pos (by linarith) (by linarith)
      have e2 : ε ≤ 1 := by
        by_contra h
        have h := not_le.mp h
        nlinarith
      have hD : 0 < (1 - ε) * otherSays s q b + (1 - (1 - ε)) * z q b := by
        rw [hP]; nlinarith
      have h7 := (mix s hs z hz z hz q b (1 - ε) (by linarith) (by linarith) hD.ne').not_below p a
      have h8 : 0 ≤ (1 - ε) * s p a q b + (1 - (1 - ε)) * (z p a * z q b) := by
        rcases div_nonneg_iff.mp h7 with h | h
        · exact h.1
        · linarith [h.2]
      have h9 : z p a ≤ 1 := by
        have a1 := (h0 z hz).add_up p
        have a2 := (h0 z hz).not_below p true
        have a3 := (h0 z hz).not_below p false
        cases a <;> linarith
      have h10 : ε * (z p a * z q b) ≤ ε * (1 * z q b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 hpos.le) e0.le
      nlinarith
    intro p a
    have h7 := sums s hs q b p
    rw [hP] at h7
    have h8 := low p true
    have h9 := low p false
    cases a <;> linarith
  -- how likely an answer of the other is, is not below nought
  have answer : ∀ s ∈ W.two, ∀ q b, 0 ≤ otherSays s q b := by
    intro s hs q b
    by_contra hn
    have hn := not_le.mp hn
    obtain ⟨z, hz, hpos⟩ := can q b
    obtain ⟨x, hx, y, hy, hne, -⟩ := h2 q
    have hd : 0 < z q b - otherSays s q b := by linarith
    obtain ⟨c, hc⟩ : ∃ c, c = z q b / (z q b - otherSays s q b) := ⟨_, rfl⟩
    have c1 : c * (z q b - otherSays s q b) = z q b := by rw [hc]; field_simp
    have c0 : 0 ≤ c := by rw [hc]; exact div_nonneg hpos.le hd.le
    have c2 : c < 1 := by rw [hc, div_lt_one hd]; linarith
    have zero : ∀ w ∈ W.one, ∀ a, c * s q a q b + (1 - c) * (w q a * z q b) = 0 := by
      intro w hw a
      have e : otherSays (toss c s (onTheirOwn w z)) q b = 0 := by
        rw [otherSays_toss, otherSays_own, (h0 w hw).add_up, one_mul]
        linarith
      exact nought _ (h1 s hs _ (h3 w hw z hz) c c0 c2.le) q b e q a
    refine hne (funext fun a => ?_)
    have a1 := zero x hx a
    have a2 := zero y hy a
    have a3 : (1 - c) * z q b * (x q a - y q a) = 0 := by linarith
    have a4 : (1 - c) * z q b ≠ 0 := (mul_pos (by linarith) hpos).ne'
    have a5 := (mul_eq_zero.mp a3).resolve_left a4
    linarith
  have low : ∀ s ∈ W.two, ∀ p a q b, 0 ≤ s p a q b := by
    intro s hs p a q b
    rcases (answer s hs q b).eq_or_lt with h7 | h7
    · exact (nought s hs q b h7.symm p a).ge
    · have h8 := (h0 _ (h4 s hs q b h7.ne')).not_below p a
      simp only [onceHeard] at h8
      rcases div_nonneg_iff.mp h8 with h | h
      · exact h.1
      · linarith [h.2]
  intro s hs
  have hts : trade s ∈ W.two := by
    rw [← h6 s hs]
    exact h5 _ (h5 _ hs)
  refine ⟨low s hs, hadd s hs, fun p a q r => ?_, fun q b p r => ?_⟩
  · have a1 := sums _ hts p a q
    have a2 := sums _ hts p a r
    simp only [trade] at a1 a2
    linarith
  · rw [sums s hs q b p, sums s hs q b r]

/-- **Less is enough.** Take a world with at least one question. Let either two things answer by
chance, or let one thing answer by chance and the four numbers of two things add up to one for each
two questions. Let a coin toss between two ways of two things be again such a way, and let a step go
along with that toss. If the other seven demands are met, then all nine are met. So *by chance* and
*tosses* ask for more than they need to. -/
theorem less_is_enough [Nonempty Q] {W : World Q}
    (h0 : (∀ s ∈ W.two, ChancesOfTwo s) ∨ ((∀ x ∈ W.one, ChancesOfOne x) ∧
      ∀ s ∈ W.two, ∀ p q,
        s p true q true + s p true q false + s p false q true + s p false q false = 1))
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 →
      toss c s t ∈ W.two ∧ W.step (toss c s t) = toss c (W.step s) (W.step t))
    (h : ∀ j, j ≠ 0 → j ≠ 1 → Demand W j) (j : Fin 9) : Demand W j := by
  have h1' : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 → toss c s t ∈ W.two :=
    fun s hs t ht c hc0 hc1 => (h1 s hs t ht c hc0 hc1).1
  have h2 : ∀ s ∈ W.two, ChancesOfTwo s := by
    rcases h0 with h0 | h0
    · exact h0
    · exact two_comes_out h0.1 h0.2 h1' (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
        (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
  have h3 := one_comes_out h2 h1' (h 3 (by decide) (by decide)) (h 4 (by decide) (by decide))
  by_cases j0 : j = 0
  · subst j0; exact ⟨h3.1, h2⟩
  by_cases j1 : j = 1
  · subst j1; exact ⟨h3.2, h1⟩
  exact h j j0 j1

end HalfATrade.Worlds

/-! ## Beyond the claims: which numbers of questions there can be -/

namespace HalfATrade.Worlds
open HalfATrade

section counting

/-- A linear map of a real space of finite dimension that, done twice, turns all signs needs an even
dimension. -/
theorem even_dimension {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (σ : M →ₗ[ℝ] M) (h : σ ∘ₗ σ = -LinearMap.id) : Even (Module.finrank ℝ M) := by
  have h1 : LinearMap.det σ * LinearMap.det σ = (-1) ^ Module.finrank ℝ M := by
    rw [← LinearMap.det_comp, h]
    have : (-LinearMap.id : M →ₗ[ℝ] M) = (-1 : ℝ) • LinearMap.id := by simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rcases Nat.even_or_odd (Module.finrank ℝ M) with h2 | h2
  · exact h2
  · rw [h2.neg_one_pow] at h1
    nlinarith [mul_self_nonneg (LinearMap.det σ)]

/-- The tables that change their signs when the two sides are traded. -/
def oddTables (I : Type*) : Submodule ℝ (I → I → ℝ) where
  carrier := {F | ∀ i j, F i j = -F j i}
  zero_mem' := fun i j => by simp
  add_mem' := by
    intro F G hF hG i j
    simp only [Pi.add_apply]
    rw [hF i j, hG i j]; ring
  smul_mem' := by
    intro c F hF i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hF i j]; ring

/-- Such a table is told by its numbers above the diagonal. -/
noncomputable def aboveDiagonal (I : Type*) [LinearOrder I] :
    oddTables I ≃ₗ[ℝ] ({p : I × I // p.1 < p.2} → ℝ) where
  toFun F p := F.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i j => if h : i < j then f ⟨(i, j), h⟩ else
      if h : j < i then -f ⟨(j, i), h⟩ else 0, by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, not_lt.mpr h.le, dite_true, dite_false, neg_neg]
    · subst h; simp
    · simp only [h, not_lt.mpr h.le, dite_true, dite_false]⟩
  left_inv F := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, dite_true]
    · subst h
      have := F.property i i
      simp only [lt_irrefl, dite_false]
      linarith
    · simp only [h, not_lt.mpr h.le, dite_true, dite_false]
      exact (F.property i j).symm
  right_inv f := by
    funext p
    simp only [p.property, dite_true]

theorem card_above (I : Type*) [Fintype I] [LinearOrder I] :
    2 * Fintype.card {p : I × I // p.1 < p.2} + Fintype.card I =
      Fintype.card I * Fintype.card I := by
  have h1 : ∀ p : I × I, 1 = (if p.1 < p.2 then 1 else 0) + (if p.2 < p.1 then 1 else 0) +
      if p.1 = p.2 then 1 else 0 := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · simp [h]
    · simp [h, not_lt.mpr h.le, h.ne']
  have h2 : ∑ p : I × I, (if p.1 < p.2 then 1 else 0) = Fintype.card {p : I × I // p.1 < p.2} := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have h3 : ∑ p : I × I, (if p.2 < p.1 then 1 else 0) = Fintype.card {p : I × I // p.1 < p.2} := by
    rw [← h2]
    exact Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun p => rfl
  have h4 : ∑ p : I × I, (if p.1 = p.2 then 1 else 0) = Fintype.card I := by
    rw [Fintype.sum_prod_type]
    simp
  have h5 : Fintype.card I * Fintype.card I = ∑ _p : I × I, 1 := by simp
  rw [h5, Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, Finset.sum_add_distrib, h2,
    h3, h4]
  ring

/-- How many numbers it takes to tell such a table. -/
theorem dimension_odd (I : Type*) [Fintype I] :
    2 * Module.finrank ℝ (oddTables I) + Fintype.card I = Fintype.card I * Fintype.card I := by
  classical
  let e := Fintype.equivFin I
  let _ : LinearOrder I := LinearOrder.lift' e e.injective
  rw [(aboveDiagonal I).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact card_above I

end counting

section parity

variable {Q : Type*}

/-- What sets the two apart on their sheet. -/
def oddPart (s : Both Q) : Option Q → Option Q → ℝ := fun i j => sheet s i j - sheet s j i

theorem oddPart_toss (c : ℝ) (s t : Both Q) :
    oddPart (toss c s t) = c • oddPart s + (1 - c) • oddPart t := by
  funext i j
  simp only [oddPart, sheet_toss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem oddPart_trade (s : Both Q) : oddPart (trade s) = -oddPart s := by
  funext i j
  simp only [oddPart, sheet_trade, Pi.neg_apply]
  ring

/-- What sets the two apart, before a step and after it, for all ways of two things, and all
multiples. -/
def pairs {W : World Q} (h1 : Demand W 1) (h5 : Demand W 5) (h6 : Demand W 6)
    (hne : W.two.Nonempty) :
    Submodule ℝ ((Option Q → Option Q → ℝ) × (Option Q → Option Q → ℝ)) where
  carrier := {p | ∃ s ∈ W.two, ∃ l : ℝ, 0 ≤ l ∧ p = (l • oddPart s, l • oddPart (W.step s))}
  zero_mem' := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, 0, le_refl _, by rw [zero_smul, zero_smul]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, l, hl, rfl⟩ ⟨t, ht, m, hm, rfl⟩
    rcases (add_nonneg hl hm).eq_or_lt with h | h
    · have hl0 : l = 0 := by linarith
      have hm0 : m = 0 := by linarith
      exact ⟨s, hs, 0, le_refl _, by rw [hl0, hm0]; simp⟩
    · have h2 := h1.2 s hs t ht (l / (l + m)) (div_nonneg hl h.le)
        ((div_le_one h).mpr (by linarith))
      refine ⟨_, h2.1, l + m, h.le, ?_⟩
      have e1 : (l + m) * (l / (l + m)) = l := by field_simp
      have e2 : (l + m) * (1 - l / (l + m)) = m := by rw [mul_sub, e1]; ring
      rw [h2.2, oddPart_toss, oddPart_toss, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        smul_smul, e1, e2]
      rfl
  smul_mem' := by
    rintro c _ ⟨s, hs, l, hl, rfl⟩
    have ht : trade s ∈ W.two := by rw [← h6 s hs]; exact h5 _ (h5 s hs)
    have hst : W.step (trade s) = trade (W.step s) := by
      rw [← h6 s hs, ← h6 _ (h5 s hs)]
    rcases le_total 0 c with hc | hc
    · refine ⟨s, hs, c * l, mul_nonneg hc hl, ?_⟩
      rw [Prod.smul_mk, smul_smul, smul_smul]
    · refine ⟨trade s, ht, -c * l, mul_nonneg (by linarith) hl, ?_⟩
      rw [Prod.smul_mk, smul_smul, smul_smul, hst, oddPart_trade, oddPart_trade, smul_neg, smul_neg,
        ← neg_smul, ← neg_smul]
      simp

/-- **The number of questions, with less asked.** Take a world with a finite number of questions, at
least one. Let the numbers for the answers add up to one, and let how likely an answer of the one is
not hang on what the other is asked, nor the other way round; but the numbers may be below nought.
If the world meets *tosses*, *questions*, *each whatever the other*, *a step leads from a way in
which the two can be to a way in which the two can be*, and *two steps are the trade*, then four
divides the number of questions times the number that is larger by one. -/
theorem four_divides_unbounded [Fintype Q] [Nonempty Q] {W : World Q}
    (a1 : ∀ x ∈ W.one, ∀ q, x q true + x q false = 1) (a2 : ∀ s ∈ W.two, Tells s)
    (h1 : Demand W 1) (h2 : Demand W 2) (h3 : Demand W 3) (h5 : Demand W 5) (h6 : Demand W 6) :
    4 ∣ Fintype.card Q * (Fintype.card Q + 1) := by
  classical
  obtain ⟨q0⟩ := ‹Nonempty Q›
  obtain ⟨x0, hx0, -⟩ := h2 q0
  have hne : W.two.Nonempty := ⟨_, h3 x0 hx0 x0 hx0⟩
  let P := pairs h1 h5 h6 hne
  -- the pairs are told by their first parts
  let π : P →ₗ[ℝ] (Option Q → Option Q → ℝ) := (LinearMap.fst ℝ _ _).comp P.subtype
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, s, hs, l, hl, rfl⟩ hz
    have hz : l • oddPart s = 0 := hz
    refine Subtype.ext ?_
    change (l • oddPart s, l • oddPart (W.step s)) = 0
    rcases smul_eq_zero.mp hz with h7 | h7
    · rw [h7]; simp
    · have h8 : trade s = s := by
        have h9 : sheet (trade s) = sheet s := by
          funext i j
          have := congrFun (congrFun h7 i) j
          simp only [oddPart, Pi.zero_apply] at this
          rw [sheet_trade]; linarith
        rw [← unsheet_sheet (tells_trade (a2 s hs)), h9, unsheet_sheet (a2 s hs)]
      have h9 : trade (W.step s) = W.step s := by
        rw [← h6 _ (h5 s hs), h6 s hs, h8]
      have h10 : oddPart (W.step s) = 0 := by
        have h11 := oddPart_trade (W.step s)
        rw [h9] at h11
        funext i j
        have := congrFun (congrFun h11 i) j
        simp only [Pi.neg_apply] at this
        simp only [Pi.zero_apply]; linarith
      rw [h7, h10]; simp
  -- the first parts are all tables that change their signs
  have rows : ∀ x ∈ W.one, ∀ y ∈ W.one,
      apart (row (leaning x)) (row (leaning y)) ∈ LinearMap.range π := by
    intro x hx y hy
    refine ⟨⟨_, _, h3 x hx y hy, 1, zero_le_one, rfl⟩, ?_⟩
    change (1 : ℝ) • oddPart (onTheirOwn x y) = _
    rw [one_smul]
    funext i j
    simp only [oddPart, apart, sheet_own (a1 x hx) (a1 y hy)]
    ring
  have span : Submodule.span ℝ ((fun x => row (leaning x)) '' W.one) = ⊤ := by
    have h7 : ∀ q, Pi.single (some q) (1 : ℝ) ∈
        Submodule.span ℝ ((fun x => row (leaning x)) '' W.one) := by
      intro q
      obtain ⟨x, hx, y, hy, hxy, hrest⟩ := h2 q
      have h8 : leaning x q - leaning y q ≠ 0 := by
        intro h9
        refine hxy (funext fun a => ?_)
        have b1 := a1 x hx q
        have b2 := a1 y hy q
        simp only [leaning] at h9
        cases a <;> linarith
      have h9 : Pi.single (some q) (1 : ℝ) =
          (leaning x q - leaning y q)⁻¹ • (row (leaning x) - row (leaning y)) := by
        funext i
        rcases i with _ | p
        · simp [row]
        · by_cases hp : p = q
          · subst hp
            simp [row, h8]
          · simp [row, hp, leaning, hrest p hp]
      rw [h9]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
        (Submodule.subset_span ⟨y, hy, rfl⟩))
    have h8 : Pi.single none (1 : ℝ) ∈
        Submodule.span ℝ ((fun x => row (leaning x)) '' W.one) := by
      have h9 : Pi.single none (1 : ℝ) =
          row (leaning x0) - ∑ q, leaning x0 q • Pi.single (some q) (1 : ℝ) := by
        funext i
        rcases i with _ | p
        · simp [row]
        · simp [row, Pi.single_apply]
      rw [h9]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨x0, hx0, rfl⟩)
        (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (h7 q))
    rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h9 : Pi.single i (v i) = v i • (Pi.single i (1 : ℝ) : Option Q → ℝ) := by
      rw [← Pi.single_smul]; simp
    rw [h9]
    refine Submodule.smul_mem _ _ ?_
    rcases i with _ | q
    · exact h8
    · exact h7 q
  have all : ∀ u v : Option Q → ℝ, apart u v ∈ LinearMap.range π := by
    have a1 : ∀ u, ∀ y ∈ W.one, apart u (row (leaning y)) ∈ LinearMap.range π := by
      intro u y hy
      have hu : u ∈ Submodule.span ℝ ((fun x => row (leaning x)) '' W.one) := by rw [span]; trivial
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨x, hx, rfl⟩ := hu
        exact rows x hx y hy
      | zero =>
        have : apart (0 : Option Q → ℝ) (row (leaning y)) = 0 := by
          funext i j; simp [apart]
        rw [this]; exact Submodule.zero_mem _
      | add u v _ _ hu hv =>
        have : apart (u + v) (row (leaning y)) =
            apart u (row (leaning y)) + apart v (row (leaning y)) := by
          funext i j; simp only [apart, Pi.add_apply]; ring
        rw [this]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
        have : apart (c • u) (row (leaning y)) = c • apart u (row (leaning y)) := by
          funext i j; simp only [apart, Pi.smul_apply, smul_eq_mul]; ring
        rw [this]; exact Submodule.smul_mem _ _ hu
    intro u v
    have hv : v ∈ Submodule.span ℝ ((fun x => row (leaning x)) '' W.one) := by rw [span]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, hy, rfl⟩ := hv
      exact a1 u y hy
    | zero =>
      have : apart u (0 : Option Q → ℝ) = 0 := by
        funext i j; simp [apart]
      rw [this]; exact Submodule.zero_mem _
    | add v w _ _ hv hw =>
      have : apart u (v + w) = apart u v + apart u w := by
        funext i j; simp only [apart, Pi.add_apply]; ring
      rw [this]; exact Submodule.add_mem _ hv hw
    | smul c v _ hv =>
      have : apart u (c • v) = c • apart u v := by
        funext i j; simp only [apart, Pi.smul_apply, smul_eq_mul]; ring
      rw [this]; exact Submodule.smul_mem _ _ hv
  have hrange : LinearMap.range π = oddTables (Option Q) := by
    apply le_antisymm
    · rintro _ ⟨⟨_, s, hs, l, hl, rfl⟩, rfl⟩ i j
      change l * oddPart s i j = -(l * oddPart s j i)
      simp only [oddPart]; ring
    · intro F hF
      have h7 : F = ∑ i, ∑ j, (F i j / 2) • apart (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
        funext a b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, apart, Pi.single_apply, mul_sub,
          Finset.sum_sub_distrib]
        have h8 := hF a b
        simp
        linarith
      rw [h7]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (all _ _)
  -- a step turns the pairs, and done twice it turns their signs
  have hσ : ∀ p ∈ P, ((LinearMap.snd ℝ _ _).prod (-(LinearMap.fst ℝ _ _))) p ∈ P := by
    rintro _ ⟨s, hs, l, hl, rfl⟩
    refine ⟨W.step s, h5 s hs, l, hl, ?_⟩
    rw [h6 s hs, oddPart_trade, smul_neg]
    rfl
  let σ : P →ₗ[ℝ] P := LinearMap.restrict _ hσ
  have hσ2 : σ ∘ₗ σ = -LinearMap.id := by
    refine LinearMap.ext fun p => Subtype.ext ?_
    rfl
  have h7 := even_dimension σ hσ2
  have h8 : Module.finrank ℝ P = Module.finrank ℝ (oddTables (Option Q)) := by
    rw [← LinearMap.finrank_range_of_inj hinj, hrange]
  rw [h8] at h7
  obtain ⟨k, hk⟩ := h7
  have h9 := dimension_odd (Option Q)
  rw [Fintype.card_option, hk] at h9
  refine ⟨k, ?_⟩
  nlinarith

/-- **The number of questions.** Take a world with a finite number of questions, at least one, that
meets *by chance*, *tosses*, *questions*, *each whatever the other*, *a step leads from a way in
which the two can be to a way in which the two can be*, and *two steps are the trade*. Then four
divides the number of questions times the number that is larger by one. So this number can be 3, 4,
7, 8, 11, 12 and so on. -/
theorem four_divides [Fintype Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, i ∉ ({4, 7, 8} : Set (Fin 9)) → Demand W i) :
    4 ∣ Fintype.card Q * (Fintype.card Q + 1) :=
  four_divides_unbounded (fun x hx => ((h 0 (by simp)).1 x hx).add_up)
    (fun s hs => tells_of ((h 0 (by simp)).2 s hs)) (h 1 (by simp)) (h 2 (by simp)) (h 3 (by simp))
    (h 5 (by simp)) (h 6 (by simp))

/-- **Claim A once more.** With one question or two there is no such step: this is what
`four_divides` says of one and of two. -/
theorem three_at_least : ThreeAtLeast := by
  intro Q _ _ W h
  have h1 := four_divides h
  have h2 : 0 < Fintype.card Q := Fintype.card_pos
  by_contra h3
  have h4 : Fintype.card Q = 1 ∨ Fintype.card Q = 2 := by omega
  rcases h4 with h4 | h4 <;> rw [h4] at h1 <;> omega

end parity

end HalfATrade.Worlds

namespace HalfATrade.Worlds
open HalfATrade

section existence

/-- **Where places can be paired.** If there are at least three questions, a finite number, and four
divides this number times the number that is larger by one, then the places of the sheet can be
paired. -/
theorem exists_pairing (Q : Type*) [Fintype Q] (h3 : 3 ≤ Fintype.card Q)
    (h4 : 4 ∣ Fintype.card Q * (Fintype.card Q + 1)) :
    ∃ h : Option Q → Option Q → Option Q, Pairing h := by
  classical
  let e0 := Fintype.equivFin (Option Q)
  let _ : LinearOrder (Option Q) := LinearOrder.lift' e0 e0.injective
  obtain ⟨k, hk⟩ := h4
  -- the places above the diagonal
  let P := {p : Option Q × Option Q // p.1 < p.2}
  have hcard : Fintype.card P = 2 * k := by
    have h5 := card_above (Option Q)
    rw [Fintype.card_option] at h5
    change 2 * Fintype.card P + _ = _ at h5
    nlinarith
  have hQk : Fintype.card Q ≤ k := by nlinarith
  -- among them those that hold a leaning
  let A : Finset P := Finset.univ.filter fun p => p.val.1 = none ∨ p.val.2 = none
  let other : P → Option Q := fun p => if p.val.1 = none then p.val.2 else p.val.1
  have hA : A.card ≤ k := by
    refine le_trans ?_ hQk
    have h5 : Set.InjOn other (A : Set P) := by
      rintro ⟨⟨a, b⟩, hab⟩ ha ⟨⟨c, d⟩, hcd⟩ hc hac
      have ha : a = none ∨ b = none := (Finset.mem_filter.mp ha).2
      have hc : c = none ∨ d = none := (Finset.mem_filter.mp hc).2
      have hab : a < b := hab
      have hcd : c < d := hcd
      have hac : (if a = none then b else a) = if c = none then d else c := hac
      refine Subtype.ext ?_
      change (a, b) = (c, d)
      by_cases h1 : a = none
      · by_cases h2 : c = none
        · rw [ite_eq_left h1, ite_eq_left h2] at hac
          rw [h1, h2, hac]
        · have h3 : d = none := hc.resolve_left h2
          rw [ite_eq_left h1, ite_eq_right h2] at hac
          rw [h1, hac] at hab
          rw [h3] at hcd
          exact absurd hab (not_lt.mpr hcd.le)
      · have h1' : b = none := ha.resolve_left h1
        by_cases h2 : c = none
        · rw [ite_eq_right h1, ite_eq_left h2] at hac
          rw [h1', hac] at hab
          rw [h2] at hcd
          exact absurd hab (not_lt.mpr hcd.le)
        · have h3 : d = none := hc.resolve_left h2
          rw [ite_eq_right h1, ite_eq_right h2] at hac
          rw [h1', h3, hac]
    have h6 : A.image other ⊆ Finset.univ.erase none := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      have hp1 := (Finset.mem_filter.mp hp).2
      by_cases h1 : p.val.1 = none
      · intro h2
        have h2 : (if p.val.1 = none then p.val.2 else p.val.1) = none := h2
        rw [ite_eq_left h1] at h2
        have := p.property
        rw [h1, h2] at this
        exact lt_irrefl _ this
      · intro h2
        have h2 : (if p.val.1 = none then p.val.2 else p.val.1) = none := h2
        rw [ite_eq_right h1] at h2
        exact h1 h2
    have h7 := Finset.card_le_card h6
    rw [Finset.card_image_of_injOn h5, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_option] at h7
    simpa using h7
  -- pair the places off, those that hold a leaning on one side
  obtain ⟨ι⟩ : Nonempty (A ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA)
  have hk0 : 0 < k := by omega
  let f : P → Fin k × Bool := fun p => if hp : p ∈ A then (ι ⟨p, hp⟩, false) else (⟨0, hk0⟩, true)
  have hf : Set.InjOn f (A : Set P) := by
    intro p hp r hr hpr
    have hp : p ∈ A := hp
    have hr : r ∈ A := hr
    simp only [f, hp, hr, dite_true, Prod.mk.injEq, and_true] at hpr
    exact congrArg Subtype.val (ι.injective hpr)
  have hcard2 : Fintype.card P = (Finset.univ : Finset (Fin k × Bool)).card := by
    rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq hcard2 (Finset.subset_univ _) hf
  let e : P ≃ Fin k × Bool := g.trans (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x)
  have he : ∀ p ∈ A, (e p).2 = false := by
    intro p hp
    have h5 : e p = f p := hg p hp
    rw [h5]
    simp only [f, hp, dite_true]
  -- the partner of a place
  let partner : P → P := fun p => e.symm ((e p).1, !(e p).2)
  have hpp : ∀ p, partner (partner p) = p := by
    intro p
    simp only [partner, Equiv.apply_symm_apply, Bool.not_not]
    exact e.symm_apply_apply p
  have hside : ∀ p, (e (partner p)).2 = !(e p).2 := by
    intro p
    simp only [partner, Equiv.apply_symm_apply]
  -- where a place above the diagonal goes
  let up : P → Option Q × Option Q := fun p =>
    if (e p).2 then (partner p).val.swap else (partner p).val
  let out : Option Q × Option Q → Option Q × Option Q := fun x =>
    if hx : x.1 < x.2 then up ⟨x, hx⟩ else if hx : x.2 < x.1 then (up ⟨x.swap, hx⟩).swap else x
  have out_up : ∀ p : P, out p.val = up p := by
    intro p
    simp only [out, p.property, dite_true]
    rfl
  have out_swap : ∀ x, out x.swap = (out x).swap := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h5 | h5 | h5
    · simp only [out, Prod.swap, h5, not_lt.mpr h5.le, dite_true, dite_false]
    · subst h5
      simp only [out, Prod.swap, lt_irrefl, dite_false]
    · simp only [out, Prod.swap, h5, not_lt.mpr h5.le, dite_true, dite_false]
  have out_out_up : ∀ p : P, out (out p.val) = p.val.swap := by
    intro p
    rw [out_up]
    by_cases h5 : (e p).2 = true
    · have h6 : up p = (partner p).val.swap := by simp only [up, h5, ite_true]
      have h7 : (e (partner p)).2 = false := by rw [hside, h5]; rfl
      rw [h6, out_swap, out_up]
      simp only [up, h7, hpp, Bool.false_eq_true, ite_false]
    · have h5 : (e p).2 = false := by simpa using h5
      have h6 : up p = (partner p).val := by simp only [up, h5, Bool.false_eq_true, ite_false]
      have h7 : (e (partner p)).2 = true := by rw [hside, h5]; rfl
      rw [h6, out_up]
      simp only [up, h7, hpp, ite_true]
  have out_out : ∀ x, out (out x) = x.swap := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h5 | h5 | h5
    · exact out_out_up ⟨(a, b), h5⟩
    · subst h5
      have h6 : out (a, a) = (a, a) := by simp only [out, lt_irrefl, dite_false]
      rw [h6, h6]; rfl
    · have h6 := out_out_up ⟨(b, a), h5⟩
      change out (out (b, a)) = (a, b) at h6
      have h7 : ((a, b) : Option Q × Option Q) = Prod.swap (b, a) := rfl
      rw [h7, out_swap, out_swap, h6]
      rfl
  have two : ∀ i j, (out (i, j)).2 = (out (j, i)).1 := by
    intro i j
    have h5 := out_swap (i, j)
    change out (j, i) = (out (i, j)).swap at h5
    rw [h5]; rfl
  -- a place with a leaning goes to a place without
  have away : ∀ p : P, p ∈ A → (up p).1 ≠ none ∧ (up p).2 ≠ none := by
    intro p hp
    have h5 := he p hp
    have h6 : up p = (partner p).val := by simp only [up, h5, Bool.false_eq_true, ite_false]
    have h7 : (e (partner p)).2 = true := by rw [hside, h5]; rfl
    have h8 : partner p ∉ A := fun h9 => by
      rw [he _ h9] at h7
      exact Bool.false_ne_true h7
    rw [h6]
    refine ⟨fun h9 => h8 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h9⟩),
      fun h9 => h8 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h9⟩)⟩
  refine ⟨fun i j => (out (i, j)).1, ⟨?_, fun i j => ?_, fun q => ?_⟩⟩
  · simp only [out, lt_irrefl, dite_false]
  · rw [← two i j]
    change (out (out (i, j))).1 = j
    rw [out_out]; rfl
  · rw [← two (some q) none]
    have hne : (some q : Option Q) ≠ none := by simp
    rcases lt_or_gt_of_ne hne with h5 | h5
    · have h6 := away ⟨(some q, none), h5⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
      rw [← out_up] at h6
      exact h6
    · have h6 := away ⟨(none, some q), h5⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      rw [← out_up] at h6
      change (out (none, some q)).1 ≠ none ∧ (out (none, some q)).2 ≠ none at h6
      rw [two (some q) none]
      refine ⟨?_, h6.1⟩
      rw [← two none (some q)]
      exact h6.2

end existence

theorem three_of_divides {n : ℕ} (h0 : 0 < n) (h4 : 4 ∣ n * (n + 1)) : 3 ≤ n := by
  by_contra h3
  have h5 : n = 1 ∨ n = 2 := by omega
  rcases h5 with h5 | h5 <;> rw [h5] at h4 <;> omega

/-- **Without the bound: 3, 4, 7, 8, 11, 12 and so on.** Take a number of questions above nought.
Ask of *by chance* only that the numbers for the answers add up to one, and that how likely an
answer of the one is does not hang on what the other is asked, nor the other way round; the numbers
may be below nought. There is a world with so many questions in which this and the other eight
demands are met just if four divides this number times the number that is larger by one. -/
theorem numbers_without_bound (n : ℕ) (hn : 0 < n) :
    (∃ W : World (Fin n), (∀ x ∈ W.one, ∀ q, x q true + x q false = 1) ∧ (∀ s ∈ W.two, Tells s) ∧
      ∀ j, j ≠ 0 → Demand W j) ↔ 4 ∣ n * (n + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨W, a1, a2, hW⟩
    have h1 := four_divides_unbounded a1 a2 (hW 1 (by decide)) (hW 2 (by decide))
      (hW 3 (by decide)) (hW 5 (by decide)) (hW 6 (by decide))
    rwa [Fintype.card_fin] at h1
  · intro h4
    obtain ⟨h, hh⟩ := exists_pairing (Fin n) (by simpa using three_of_divides hn h4)
      (by simpa using h4)
    exact ⟨noBoundOf h, fun _ hx => hx, fun _ hs => hs, noBoundOf_meets hh⟩

/-- **Without *still a thing*: 3, 4, 7, 8, 11, 12 and so on.** Take a number of questions above
nought. There is a world with so many questions that meets the other eight demands just if four
divides this number times the number that is larger by one. -/
theorem numbers_without_still_a_thing (n : ℕ) (hn : 0 < n) :
    (∃ W : World (Fin n), ∀ j, j ≠ 4 → Demand W j) ↔ 4 ∣ n * (n + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨W, hW⟩
    have h1 := four_divides (W := W) fun i hi => hW i fun h => hi (by rw [h]; simp)
    rwa [Fintype.card_fin] at h1
  · intro h4
    obtain ⟨h, hh⟩ := exists_pairing (Fin n) (by simpa using three_of_divides hn h4)
      (by simpa using h4)
    exact ⟨_, smallLeaningsOf_meets hh⟩

/-- **Without *nothing to trade, nothing happens*: the same numbers.** Take a number of questions
above nought. There is a world with so many questions that meets the other eight demands just if
four divides this number times the number that is larger by one. -/
theorem numbers_without_nothing_to_trade (n : ℕ) (hn : 0 < n) :
    (∃ W : World (Fin n), ∀ j, j ≠ 7 → Demand W j) ↔ 4 ∣ n * (n + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨W, hW⟩
    have h1 := four_divides (W := W) fun i hi => hW i fun h => hi (by rw [h]; simp)
    rwa [Fintype.card_fin] at h1
  · intro h4
    obtain ⟨h, hh⟩ := exists_pairing (Fin n) (by simpa using three_of_divides hn h4)
      (by simpa using h4)
    exact ⟨_, leaningsMovedOf_meets hh⟩

end HalfATrade.Worlds

/-! ## Beyond the claims: two quantum bits as in the textbooks -/

namespace HalfATrade.Worlds
open HalfATrade Matrix Kronecker ComplexOrder

/-- The unit matrix for *not asked*, and the matrices of three questions at right angles. -/
noncomputable def pauli : Option (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ
  | none => 1
  | some i => ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] i

/-- The matrix of a rule or of a row. -/
noncomputable def spin (e : Option (Fin 3) → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, (e i : ℂ) • pauli i

/-- The matrix of a sheet. -/
noncomputable def density (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • ∑ i, ∑ j, (F i j : ℂ) • (pauli i ⊗ₖ pauli j)

theorem pauli_herm (i : Option (Fin 3)) : (pauli i)ᴴ = pauli i := by
  rcases i with _ | i
  · simp [pauli]
  · fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauli, Matrix.conjTranspose_apply]

theorem trace_pauli (i j : Option (Fin 3)) :
    (pauli i * pauli j).trace = if i = j then 2 else 0 := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp [pauli]
  · fin_cases j <;> simp [pauli, Matrix.trace, Fin.sum_univ_two]
  · fin_cases i <;> simp [pauli, Matrix.trace, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.trace, Fin.sum_univ_two] <;> norm_num

/-- The four matrices are enough to write any matrix of this size. -/
theorem pauli_all (a b c d : Fin 2) :
    ∑ i, pauli i a b * pauli i c d = if a = d ∧ b = c then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fintype.sum_option, Fin.sum_univ_three, pauli] <;> norm_num

theorem spin_herm (e : Option (Fin 3) → ℝ) : (spin e)ᴴ = spin e := by
  unfold spin
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, pauli_herm]
  simp

theorem spin_sq (X : Fin 3 → ℝ) : spin (row X) * spin (row X) =
    (2 : ℝ) • spin (row X) - (1 - ∑ q, X q ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spin, pauli, row, Fintype.sum_option, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

/-- The matrix of a row in the ball is positive. -/
theorem spin_psd {X : Fin 3 → ℝ} (hX : ∑ q, X q ^ 2 ≤ 1) : (spin (row X)).PosSemidef := by
  have h1 : spin (row X) = (1 / 2 : ℝ) • ((spin (row X))ᴴ * spin (row X)) +
      ((1 - ∑ q, X q ^ 2) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [spin_herm, spin_sq, smul_sub, smul_smul, smul_smul]
    norm_num
    rw [sub_add, ← sub_smul]
    ring_nf
    simp
  rw [h1]
  exact ((posSemidef_conjTranspose_mul_self _).smul (by norm_num)).add
    (Matrix.PosSemidef.one.smul (by linarith))

theorem trace_spin (i : Option (Fin 3)) (e : Option (Fin 3) → ℝ) :
    (pauli i * spin e).trace = 2 * (e i : ℂ) := by
  unfold spin
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauli, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

/-- The trace of the matrix of a sheet with the matrices of two rules is what the rules give for the
sheet. -/
theorem trace_density (F : Option (Fin 3) → Option (Fin 3) → ℝ) (e f : Option (Fin 3) → ℝ) :
    (density F * (spin e ⊗ₖ spin f)).trace = (ofSheet F e f : ℂ) := by
  unfold density ofSheet
  rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
  push_cast
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_smul, Matrix.trace_kronecker,
    trace_spin, trace_spin, smul_eq_mul]
  ring

/-- A rule along a line is, twice over, its own square. -/
theorem spin_line {n : Fin 3 → ℝ} (hn : ∑ q, n q ^ 2 = 1) :
    spin (lessThan n) * spin (lessThan n) = (2 : ℝ) • spin (lessThan n) := by
  have e : lessThan n = row (-n) := by
    funext i; rcases i with _ | i <;> rfl
  have h2 : ∑ q, (-n) q ^ 2 = 1 := by simpa using hn
  rw [e, spin_sq, h2]
  simp

/-- The trace of a positive matrix of two with the matrices of two rules along a line is not below
nought. -/
theorem trace_rules {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    {n m : Fin 3 → ℝ} (hn : ∑ q, n q ^ 2 = 1) (hm : ∑ q, m q ^ 2 = 1) :
    0 ≤ (ρ * (spin (lessThan n) ⊗ₖ spin (lessThan m))).trace := by
  have h2 : spin (lessThan n) ⊗ₖ spin (lessThan m) = (1 / 4 : ℝ) •
      ((spin (lessThan n) ⊗ₖ spin (lessThan m)) * (spin (lessThan n) ⊗ₖ spin (lessThan m))) := by
    rw [← Matrix.mul_kronecker_mul, spin_line hn, spin_line hm, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, smul_smul]
    norm_num
  have h3 : (spin (lessThan n) ⊗ₖ spin (lessThan m))ᴴ = spin (lessThan n) ⊗ₖ spin (lessThan m) := by
    rw [Matrix.conjTranspose_kronecker, spin_herm, spin_herm]
  have h4 := (hρ.mul_mul_conjTranspose_same (spin (lessThan n) ⊗ₖ spin (lessThan m))).trace_nonneg
  rw [h3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm] at h4
  rw [h2, Matrix.mul_smul, Matrix.trace_smul]
  exact smul_nonneg (by norm_num) h4

/-- The same for one thing. -/
theorem trace_rule {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef) {n : Fin 3 → ℝ}
    (hn : ∑ q, n q ^ 2 = 1) : 0 ≤ (ρ * spin (lessThan n)).trace := by
  have h2 : spin (lessThan n) = (1 / 2 : ℝ) • (spin (lessThan n) * spin (lessThan n)) := by
    rw [spin_line hn, smul_smul]; norm_num
  have h4 := (hρ.mul_mul_conjTranspose_same (spin (lessThan n))).trace_nonneg
  rw [spin_herm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm] at h4
  rw [h2, Matrix.mul_smul, Matrix.trace_smul]
  exact smul_nonneg (by norm_num) h4

theorem density_good {F : Option (Fin 3) → Option (Fin 3) → ℝ} (h : (density F).PosSemidef) :
    Good F := by
  intro n hn q b
  have h1 := trace_rules h hn (square_one q b)
  rw [lessThan_one, trace_density] at h1
  exact_mod_cast h1

theorem density_apply (F : Option (Fin 3) → Option (Fin 3) → ℝ) (p q : Fin 2 × Fin 2) :
    density F p q = 1 / 4 * ∑ i, ∑ j, (F i j : ℂ) * (pauli i p.1 q.1 * pauli j p.2 q.2) := by
  simp only [density, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul]

theorem density_lin (a b : ℝ) (F G : Option (Fin 3) → Option (Fin 3) → ℝ) :
    density (fun i j => a * F i j + b * G i j) = a • density F + b • density G := by
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, density_apply, Complex.real_smul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The matrix of two things each on its own. -/
theorem density_rows (x y : Option (Fin 3) → ℝ) :
    density (fun i j => x i * y j) = (1 / 4 : ℝ) • (spin x ⊗ₖ spin y) := by
  ext p q
  simp only [density_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, spin, Matrix.sum_apply,
    smul_eq_mul, Complex.real_smul]
  rw [Finset.sum_mul_sum]
  push_cast
  refine congrArg (HMul.hMul (1 / 4 : ℂ)) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  ring

/-! ### The gate -/

/-- The gate that trades two quantum bits. -/
def swapGate : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

/-- **The square root of that gate:** the unit matrix less the imaginary unit times the gate,
divided by the root of two. -/
noncomputable def halfSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((√2)⁻¹ : ℝ) • (1 - Complex.I • swapGate)

theorem swapGate_mul (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p q : Fin 2 × Fin 2) :
    (swapGate * M) p q = M p.swap q := by
  rw [Matrix.mul_apply]
  have : ∀ r : Fin 2 × Fin 2, swapGate p r = if p.swap = r then 1 else 0 := by
    intro r
    simp only [swapGate, Matrix.of_apply]
    congr 1
    exact propext ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [← h, Prod.swap_swap]⟩
  simp only [this, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem mul_swapGate (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p q : Fin 2 × Fin 2) :
    (M * swapGate) p q = M p q.swap := by
  rw [Matrix.mul_apply]
  simp only [swapGate, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem swapGate_herm : swapGateᴴ = swapGate := by
  ext p q
  simp only [Matrix.conjTranspose_apply, swapGate, Matrix.of_apply]
  by_cases h : p = q.swap
  · have h' : q = p.swap := by rw [h, Prod.swap_swap]
    rw [ite_eq_left h, ite_eq_left h']; simp
  · have h' : ¬q = p.swap := fun e => h (by rw [e, Prod.swap_swap])
    rw [ite_eq_right h, ite_eq_right h']; simp

theorem swapGate_sq : swapGate * swapGate = 1 := by
  ext p q
  rw [swapGate_mul]
  simp only [swapGate, Matrix.of_apply, Matrix.one_apply]
  congr 1
  exact propext ⟨fun h => Prod.swap_injective h, fun h => by rw [h]⟩

theorem half_half : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem halfSwap_herm : halfSwapᴴ = ((√2)⁻¹ : ℝ) • (1 + Complex.I • swapGate) := by
  unfold halfSwap
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    swapGate_herm, Matrix.conjTranspose_one]
  simp

/-- The square root of the gate, done twice, is the gate, up to a number of size one in front. -/
theorem halfSwap_twice : halfSwap * halfSwap = -Complex.I • swapGate := by
  unfold halfSwap
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_half]
  have h3 : (1 - Complex.I • swapGate) * (1 - Complex.I • swapGate) =
      -(2 : ℝ) • (Complex.I • swapGate) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, swapGate_sq, smul_smul,
      Complex.I_mul_I, one_mul, mul_one]
    module
  rw [h3, smul_smul]
  norm_num

/-- Undone after being done, the square root of the gate changes nothing. -/
theorem halfSwap_unitary : halfSwapᴴ * halfSwap = 1 := by
  rw [halfSwap_herm]
  unfold halfSwap
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_half]
  have h3 : (1 + Complex.I • swapGate) * (1 - Complex.I • swapGate) =
      (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, swapGate_sq, smul_smul,
      Complex.I_mul_I, one_mul, mul_one]
    module
  rw [h3, smul_smul]
  norm_num

/-- **The square root of the gate as the textbooks write it.** It leaves alone what the gate leaves
alone, and it puts the imaginary unit in front of what the gate gives the other sign. -/
noncomputable def rootSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • swapGate

/-- Done twice, it is just the gate. -/
theorem rootSwap_twice : rootSwap * rootSwap = swapGate := by
  have ha : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = Complex.I / 2 := by
    linear_combination (1 / 4) * Complex.I_sq
  have hb : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -Complex.I / 2 := by
    linear_combination (1 / 4) * Complex.I_sq
  have hc : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) = 1 / 2 := by
    linear_combination (-1 / 4) * Complex.I_sq
  have hd : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 / 2 := by rw [mul_comm, hc]
  unfold rootSwap
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, swapGate_sq, one_mul,
    mul_one, ha, hb, hc, hd]
  module

/-- To each matrix it does what `halfSwap` does: the two differ by a number of size one in front,
and this drops out. -/
theorem rootSwap_same (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    rootSwap * M * rootSwapᴴ = halfSwap * M * halfSwapᴴ := by
  have ha : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = Complex.I / 2 := by
    linear_combination (1 / 4) * Complex.I_sq
  have hb : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -Complex.I / 2 := by
    linear_combination (1 / 4) * Complex.I_sq
  have hc : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) = 1 / 2 := by
    linear_combination (-1 / 4) * Complex.I_sq
  have hd : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 / 2 := by rw [mul_comm, hc]
  have h1 : rootSwapᴴ = ((1 - Complex.I) / 2) • 1 + ((1 + Complex.I) / 2) • swapGate := by
    unfold rootSwap
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      swapGate_herm, Matrix.conjTranspose_one]
    simp [sub_eq_add_neg]
  have h2 : (1 - Complex.I • swapGate) * M * (1 + Complex.I • swapGate) =
      M + swapGate * M * swapGate +
        (Complex.I • (M * swapGate) - Complex.I • (swapGate * M)) := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, one_mul, mul_one]
    module
  rw [h1, halfSwap_herm]
  unfold rootSwap halfSwap
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_half, h2]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one, ha,
    hb, hc, hd]
  module

/-- Trading the two on both sides turns the sheet over. -/
theorem density_over (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    swapGate * density F * swapGate = density fun i j => F j i := by
  ext p q
  rw [mul_swapGate, swapGate_mul, density_apply, density_apply, Finset.sum_comm]
  refine congrArg (HMul.hMul (1 / 4 : ℂ)) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- What sets the two apart, crossed over, is what the gate does on the one side only, less what it
does on the other side only. -/
theorem density_crossed (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    density (crossed F) =
      Complex.I • (density F * swapGate) - Complex.I • (swapGate * density F) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, mul_swapGate, swapGate_mul,
    density_apply, density_apply, density_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fintype.sum_option, Fin.sum_univ_three, pauli, crossed] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- **Half a trade is the square root of the gate.** What half a trade does to a sheet, the square
root of the gate that trades two quantum bits does to its matrix. -/
theorem density_halfTrade (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    density (halfTrade 1 F) = halfSwap * density F * halfSwapᴴ := by
  have h1 : halfTrade 1 F = fun i j => (1 / 2 : ℝ) * (1 * F i j + 1 * F j i) +
      (1 / 2 : ℝ) * crossed F i j := by
    funext i j; simp only [halfTrade]; ring
  have h6 : (1 - Complex.I • swapGate) * density F * (1 + Complex.I • swapGate) =
      density F + swapGate * density F * swapGate +
        (Complex.I • (density F * swapGate) - Complex.I • (swapGate * density F)) := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, one_mul, mul_one]
    module
  rw [h1, density_lin, density_lin, density_crossed, halfSwap_herm]
  unfold halfSwap
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_half, h6, density_over,
    one_smul, one_smul, smul_add (1 / 2 : ℝ) (density F + _)]

/-! ### From states to chances and back -/

/-- What the matrix of two things gives for each two questions, if *not asked* counts as a question.
-/
noncomputable def table (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Option (Fin 3) → Option (Fin 3) → ℝ := fun i j => ((ρ * (pauli i ⊗ₖ pauli j)).trace).re

theorem pauli_spin (i : Option (Fin 3)) : pauli i = spin fun k => if k = i then 1 else 0 := by
  unfold spin
  have : ∀ k, (((if k = i then 1 else 0 : ℝ) : ℂ)) • pauli k = if k = i then pauli k else 0 := by
    intro k; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_ite_eq']; simp

theorem table_density (F : Option (Fin 3) → Option (Fin 3) → ℝ) : table (density F) = F := by
  funext i j
  unfold table
  rw [pauli_spin i, pauli_spin j, trace_density, Complex.ofReal_re]
  unfold ofSheet
  simp [ite_mul, Finset.sum_ite_eq']

/-- A matrix of two that is its own mirror image is told by what it gives. -/
theorem density_table {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : ρ.IsHermitian) :
    density (table ρ) = ρ := by
  have h1 : ∀ i j, ((table ρ i j : ℝ) : ℂ) = (ρ * (pauli i ⊗ₖ pauli j)).trace := by
    intro i j
    refine Complex.conj_eq_iff_re.mp ?_
    have h2 : star (ρ * (pauli i ⊗ₖ pauli j)).trace = (ρ * (pauli i ⊗ₖ pauli j))ᴴ.trace :=
      (Matrix.trace_conjTranspose _).symm
    change star (ρ * (pauli i ⊗ₖ pauli j)).trace = _
    rw [h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, pauli_herm, pauli_herm, h.eq,
      Matrix.trace_mul_comm]
  have h2 : ∀ i j, (ρ * (pauli i ⊗ₖ pauli j)).trace =
      ∑ p, ∑ r, ρ p r * (pauli i r.1 p.1 * pauli j r.2 p.2) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [density_apply]
  simp only [h1, h2]
  have h3 : ∑ i, ∑ j, (∑ p, ∑ r, ρ p r * (pauli i r.1 p.1 * pauli j r.2 p.2)) *
        (pauli i a c * pauli j b d) =
      ∑ p : Fin 2 × Fin 2, ∑ r : Fin 2 × Fin 2, ρ p r *
        ((∑ i, pauli i r.1 p.1 * pauli i a c) * ∑ j, pauli j r.2 p.2 * pauli j b d) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ i, ∑ p : Fin 2 × Fin 2, ∑ j, ∑ r : Fin 2 × Fin 2,
          ρ p r * (pauli i r.1 p.1 * pauli j r.2 p.2) * (pauli i a c * pauli j b d) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p : Fin 2 × Fin 2, ∑ i, ∑ j, ∑ r : Fin 2 × Fin 2,
          ρ p r * (pauli i r.1 p.1 * pauli j r.2 p.2) * (pauli i a c * pauli j b d) :=
          Finset.sum_comm
      _ = ∑ p : Fin 2 × Fin 2, ∑ i, ∑ r : Fin 2 × Fin 2, ∑ j,
          ρ p r * (pauli i r.1 p.1 * pauli j r.2 p.2) * (pauli i a c * pauli j b d) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p : Fin 2 × Fin 2, ∑ r : Fin 2 × Fin 2, ∑ i, ∑ j,
          ρ p r * (pauli i r.1 p.1 * pauli j r.2 p.2) * (pauli i a c * pauli j b d) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => by ring)
  rw [h3]
  simp only [pauli_all]
  rw [Finset.sum_eq_single (a, b), Finset.sum_eq_single (c, d)]
  · simp; ring
  · rintro ⟨c', d'⟩ - hne
    have : ¬(c' = c ∧ d' = d) := fun h => hne (by rw [h.1, h.2])
    by_cases hc : c' = c
    · have hd : ¬d' = d := fun h => this ⟨hc, h⟩
      simp [hd]
    · simp [hc]
  · simp
  · rintro ⟨a', b'⟩ - hne
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases ha : a' = a
    · have hb : ¬b' = b := fun h => hne (by rw [ha, h])
      simp [hb]
    · simp [ha]
  · simp

/-- A state: a positive matrix of trace one. -/
def IsState {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The matrix of the answer `a` to the question `q`. -/
noncomputable def answerOf (q : Fin 3) (a : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • spin (twiceTheChance q (sg a))

/-- The matrix of an answer is its own mirror image and its own square: the answer is a sharp one.
-/
theorem answerOf_sharp (q : Fin 3) (a : Bool) :
    (answerOf q a)ᴴ = answerOf q a ∧ answerOf q a * answerOf q a = answerOf q a := by
  constructor
  · unfold answerOf
    rw [Matrix.conjTranspose_smul, spin_herm]; simp
  · unfold answerOf
    rw [← lessThan_one, Matrix.smul_mul, Matrix.mul_smul, spin_line (square_one q a), smul_smul,
      smul_smul]
    norm_num

/-- The chances of one quantum bit in a state, by the trace rule. -/
noncomputable def chancesOf (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Way (Fin 3) :=
  fun q a => ((ρ * answerOf q a).trace).re

/-- The chances of two quantum bits in a state, by the trace rule. -/
noncomputable def chancesOfBoth (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Both (Fin 3) :=
  fun p a q b => ((ρ * (answerOf p a ⊗ₖ answerOf q b)).trace).re

/-- **Two quantum bits as in the textbooks.** One thing can be in the ways that the states of a
quantum bit give, asked for its spin along three lines at right angles. Two can be together in the
ways that the states of two quantum bits give. A step does the square root of the gate that trades
two quantum bits. -/
noncomputable def quantumBits : World (Fin 3) where
  one := {x | ∃ ρ, IsState ρ ∧ x = chancesOf ρ}
  two := {s | ∃ ρ, IsState ρ ∧ s = chancesOfBoth ρ}
  step := fun s => chancesOfBoth (halfSwap * density (sheet s) * halfSwapᴴ)

theorem spin_twice (q : Fin 3) (b : ℝ) :
    spin (twiceTheChance q b) = pauli none + b • pauli (some q) := by
  unfold spin
  rw [Fintype.sum_option]
  congr 1
  · simp [twiceTheChance]
  · have : ∀ p, ((twiceTheChance q b (some p) : ℝ) : ℂ) • pauli (some p) =
        if p = q then b • pauli (some p) else 0 := by
      intro p
      simp only [twiceTheChance]
      split_ifs
      · ext i j; simp [Complex.real_smul]
      · simp
    simp only [this]
    rw [Finset.sum_ite_eq']; simp

theorem chancesOfBoth_table (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    chancesOfBoth ρ = unsheet (table ρ) := by
  funext p a q b
  simp only [chancesOfBoth, answerOf, unsheet, table, spin_twice, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.mul_smul,
    Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, Complex.smul_re, Complex.add_re,
    smul_eq_mul]
  ring

theorem table_one {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : ρ.trace = 1) :
    table ρ none none = 1 := by
  simp [table, pauli, h]

theorem trace_density_one {F : Option (Fin 3) → Option (Fin 3) → ℝ} (h : F none none = 1) :
    (density F).trace = 1 := by
  have h1 := trace_density F (fun k => if k = none then 1 else 0)
    (fun k => if k = none then 1 else 0)
  rw [← pauli_spin] at h1
  have h2 : ofSheet F (fun k => if k = none then 1 else 0) (fun k => if k = none then 1 else 0)
      = 1 := by
    unfold ofSheet
    simp [ite_mul, Finset.sum_ite_eq', h]
  rw [h2] at h1
  simpa [pauli] using h1

/-- The ways of two quantum bits are those whose sheets have a positive matrix. -/
theorem quantum_two : quantumBits.two = {s | Tells s ∧ (density (sheet s)).PosSemidef} := by
  ext s
  constructor
  · rintro ⟨ρ, ⟨h1, h2⟩, rfl⟩
    rw [chancesOfBoth_table]
    refine ⟨tells_unsheet (table_one h2), ?_⟩
    rw [sheet_unsheet (table_one h2), density_table h1.isHermitian]
    exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨density (sheet s), ⟨h2, trace_density_one rfl⟩, ?_⟩
    rw [chancesOfBoth_table, table_density, unsheet_sheet h1]

theorem quantum_step : quantumBits.step = stepOf (halfTrade 1) := by
  funext s
  change chancesOfBoth (halfSwap * density (sheet s) * halfSwapᴴ) = stepOf (halfTrade 1) s
  rw [← density_halfTrade, chancesOfBoth_table, table_density]
  rfl

theorem trace_spin_one {X : Fin 3 → ℝ} : (spin (row X)).trace = 2 := by
  have h := trace_spin none (row X)
  simpa [pauli, row] using h

/-- The ways of a quantum bit are those that give chances and whose leanings lie in the ball. -/
theorem quantum_one : quantumBits.one = ballWays (Fin 3) := by
  have key : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.trace = 1 →
      chancesOf ρ = leansBy fun q => ((ρ * pauli (some q)).trace).re := by
    intro ρ h
    funext q a
    simp only [chancesOf, answerOf, leansBy, spin_twice, Matrix.mul_smul, Matrix.mul_add,
      Matrix.trace_smul, Matrix.trace_add, Complex.smul_re, Complex.add_re, smul_eq_mul]
    simp only [pauli, mul_one, h, Complex.one_re]
    ring
  ext x
  constructor
  · rintro ⟨ρ, ⟨h1, h2⟩, rfl⟩
    rw [key ρ h2]
    refine leansBy_mem_ball ?_
    have h3 := not_longer (w := fun q => ((ρ * pauli (some q)).trace).re) (r := 1) fun n hn => by
      have h4 := trace_rule h1 hn
      have h5 : (ρ * spin (lessThan n)).trace =
          ρ.trace - ∑ q, (n q : ℂ) * (ρ * pauli (some q)).trace := by
        unfold spin
        rw [Matrix.mul_sum, Matrix.trace_sum, Fintype.sum_option]
        simp only [lessThan, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_neg,
          neg_mul, Finset.sum_neg_distrib]
        simp [pauli, sub_eq_add_neg]
      rw [h5, h2] at h4
      have h6 := (Complex.le_def.mp h4).1
      simp only [Complex.zero_re, Complex.sub_re, Complex.one_re, Complex.re_sum,
        Complex.re_ofReal_mul] at h6
      linarith
    simpa using h3
  · rintro ⟨h1, h2⟩
    refine ⟨(1 / 2 : ℝ) • spin (row (leaning x)), ⟨(spin_psd h2).smul (by norm_num), ?_⟩, ?_⟩
    · rw [Matrix.trace_smul, trace_spin_one, Complex.real_smul]; push_cast; norm_num
    · rw [key _ (by rw [Matrix.trace_smul, trace_spin_one, Complex.real_smul]; push_cast; norm_num)]
      have h3 : (fun q => (((1 / 2 : ℝ) • spin (row (leaning x)) * pauli (some q)).trace).re) =
          leaning x := by
        funext q
        rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, trace_spin, Complex.smul_re]
        simp [row]
      rw [h3, leansBy_leaning h1.add_up]

/-- Two quantum bits are a world of the ball. -/
theorem quantum_ball :
    quantumBits = ballWorldOf (halfTrade 1) fun F => (density F).PosSemidef := by
  have h : ∀ W V : World (Fin 3), W.one = V.one → W.two = V.two → W.step = V.step → W = V := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2 h3
    simp only at h1 h2 h3
    subst h1; subst h2; subst h3; rfl
  exact h _ _ quantum_one quantum_two quantum_step

theorem quantumBits_meets (j : Fin 9) : Demand quantumBits j := by
  rw [quantum_ball]
  refine ballWorldOf_meets (halfTrade_halfStep (Or.inl rfl)) (fun c h0 h1 F G hF hG => ?_)
    (fun X Y hX hY => ?_) (fun F hF => ?_) (fun F hF => density_good hF) j
    (Or.inr (halfTrade_alike 1))
  · rw [density_lin]
    exact (hF.smul h0).add (hG.smul (by linarith))
  · rw [density_rows]
    exact ((spin_psd hX).kronecker (spin_psd hY)).smul (by norm_num)
  · rw [density_halfTrade]
    exact hF.mul_mul_conjTranspose_same _

/-- **Two quantum bits, as in the textbooks, meet all nine demands, and they are as claim B says.**
One thing is a quantum bit, asked for its spin along three lines at right angles; two can be
together in all states of two quantum bits; all chances are given by the trace rule; and a step does
the square root of the gate that trades two quantum bits. -/
theorem quantum_bits_do : (∀ j, Demand quantumBits j) ∧ QuantumBitsHalfTraded quantumBits := by
  refine ⟨quantumBits_meets, ?_⟩
  rw [quantum_ball]
  exact ball_quantum (Or.inl rfl) _

/-- **What a step does to a state.** If the chances of two quantum bits are those of a state, then
after a step they are those of the state that the square root of the gate makes of it. -/
theorem quantum_step_state {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : IsState ρ) :
    quantumBits.step (chancesOfBoth ρ) = chancesOfBoth (halfSwap * ρ * halfSwapᴴ) := by
  change chancesOfBoth (halfSwap * density (sheet (chancesOfBoth ρ)) * halfSwapᴴ) = _
  rw [chancesOfBoth_table ρ, sheet_unsheet (table_one h.2), density_table h.1.isHermitian]

end HalfATrade.Worlds

/-! ## Beyond the claims: how two can be together is left open -/

namespace HalfATrade.Worlds
open HalfATrade Matrix ComplexOrder

variable {Q : Type*}

/-- The sheets of two things of the ball, each on its own. -/
def ownSheets (Q : Type*) [Fintype Q] : Set (Option Q → Option Q → ℝ) :=
  {F | ∃ X Y : Q → ℝ, ∑ q, X q ^ 2 ≤ 1 ∧ ∑ q, Y q ^ 2 ≤ 1 ∧ F = fun i j => row X i * row Y j}

/-- **The least world of the ball**, for a given step of sheets. Two can be together only as two
things each on its own, as these are after a step, and as tosses between such ways give. -/
noncomputable def least [Fintype Q] (T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ) :
    World Q := ballWorldOf T fun F => F ∈ convexHull ℝ (ownSheets Q ∪ T '' ownSheets Q)

theorem convex_of_mix {S : Set (Option Q → Option Q → ℝ)}
    (h : ∀ c, 0 ≤ c → c ≤ 1 → ∀ F ∈ S, ∀ G ∈ S, (fun i j => c * F i j + (1 - c) * G i j) ∈ S) :
    Convex ℝ S := by
  intro F hF G hG a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact h a ha (by linarith) F hF G hG

theorem hull_mix {S : Set (Option Q → Option Q → ℝ)} {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
    {F G : Option Q → Option Q → ℝ} (hF : F ∈ convexHull ℝ S) (hG : G ∈ convexHull ℝ S) :
    (fun i j => c * F i j + (1 - c) * G i j) ∈ convexHull ℝ S :=
  convex_convexHull ℝ S hF hG h0 (by linarith) (by ring)

/-- The least world of the ball meets the demands, if its step of sheets does what it has to do and
two things of the ball, each on its own, have a good sheet after a step. *Nothing to trade, nothing
happens* needs one thing more: the step has to leave each sheet as it is that is the same for both
things. -/
theorem least_meets [Fintype Q] [DecidableEq Q]
    {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ} (hT : HalfStep T)
    (h3 : ∀ X Y : Q → ℝ, ∑ q, X q ^ 2 ≤ 1 → ∑ q, Y q ^ 2 ≤ 1 →
      Good (T fun i j => row X i * row Y j)) (j : Fin 9)
    (h7 : j ≠ 7 ∨ ∀ F, (∀ i j, F i j = F j i) → T F = F) : Demand (least T) j := by
  refine ballWorldOf_meets hT (fun c h0 h1 F G hF hG => hull_mix h0 h1 hF hG)
    (fun X Y hX hY => subset_convexHull ℝ _ (Or.inl ⟨X, Y, hX, hY, rfl⟩))
    (fun F hF => ?_) (fun F hF => ?_) j h7
  · have h : convexHull ℝ (ownSheets Q ∪ T '' ownSheets Q) ⊆
        {F | T F ∈ convexHull ℝ (ownSheets Q ∪ T '' ownSheets Q)} := by
      refine convexHull_min ?_ (convex_of_mix fun c h0 h1 F hF G hG => ?_)
      · rintro F (hF | ⟨G, ⟨X, Y, hX, hY, rfl⟩, rfl⟩)
        · exact subset_convexHull ℝ _ (Or.inr ⟨F, hF, rfl⟩)
        · refine subset_convexHull ℝ _ (Or.inl ⟨Y, X, hY, hX, ?_⟩)
          rw [hT.twice]
          funext i j; exact mul_comm _ _
      · change T (fun i j => c * F i j + (1 - c) * G i j) ∈
          convexHull ℝ (ownSheets Q ∪ T '' ownSheets Q)
        rw [hT.mix]
        exact hull_mix h0 h1 hF hG
    exact h hF
  · have h : convexHull ℝ (ownSheets Q ∪ T '' ownSheets Q) ⊆ {F | Good F} := by
      refine convexHull_min ?_ (convex_of_mix fun c h0 h1 F hF G hG => good_mix h0 h1 hF hG)
      rintro F (⟨X, Y, hX, hY, rfl⟩ | ⟨G, ⟨X, Y, hX, hY, rfl⟩, rfl⟩)
      · exact good_own hX hY
      · exact h3 X Y hX hY
    exact h hF

/-- **Always the same answer:** at even odds each, and whenever both are asked the same question,
both say the same; if they are asked two different questions, neither answer tells anything of the
other. -/
noncomputable def alwaysTheSame : Both (Fin 3) :=
  unsheet fun i j => if i = j then 1 else 0

/-- **Always the other answer:** at even odds each, and whenever both are asked the same question,
the one says what the other does not; if they are asked two different questions, neither answer
tells anything of the other. -/
noncomputable def alwaysTheOther : Both (Fin 3) :=
  unsheet fun i j => if i = j then (if i = none then 1 else -1) else 0

theorem sheet_same : sheet alwaysTheSame = fun i j => if i = j then 1 else 0 :=
  sheet_unsheet (by simp)

theorem sheet_other :
    sheet alwaysTheOther = fun i j => if i = j then (if i = none then 1 else -1) else 0 :=
  sheet_unsheet (by simp)

theorem same_mem_largest : alwaysTheSame ∈ (threeQuestions 1).two := by
  refine ⟨tells_unsheet (by simp), ?_⟩
  change GoodForBoth (sheet alwaysTheSame) ∧ GoodForBoth (halfTrade 1 (sheet alwaysTheSame))
  have h1 : ∀ i j, sheet alwaysTheSame i j = sheet alwaysTheSame j i := by
    intro i j; rw [sheet_same]; simp only [eq_comm]
  have h2 : (fun i j => sheet alwaysTheSame j i) = sheet alwaysTheSame := by
    funext i j; exact h1 j i
  rw [halfTrade_alike 1 _ h1]
  have h3 : Good (sheet alwaysTheSame) := by
    intro n hn q b
    rw [ofSheet_twice, ofRow_lessThan, sheet_same]
    have h4 : ∑ p, n p * ((if (some p : Option (Fin 3)) = none then (1 : ℝ) else 0) +
        sg b * if (some p : Option (Fin 3)) = some q then 1 else 0) = n q * sg b := by
      simp [Finset.sum_ite_eq']
    rw [h4]
    have h5 : n q ^ 2 ≤ 1 := by
      rw [← hn]
      exact Finset.single_le_sum (f := fun i => n i ^ 2) (fun i _ => sq_nonneg (n i))
        (Finset.mem_univ q)
    have h6 := sg_sq b
    simp
    nlinarith [sq_nonneg (n q - sg b)]
  have h4 : GoodForBoth (sheet alwaysTheSame) := ⟨h3, by rw [h2]; exact h3⟩
  exact ⟨h4, h4⟩

theorem density_same : density (sheet alwaysTheSame) = (1 / 2 : ℝ) • swapGate := by
  rw [sheet_same]
  ext p q
  rw [density_apply, Matrix.smul_apply, Complex.real_smul]
  have h1 : ∑ i, ∑ j, (((if i = j then 1 else 0 : ℝ) : ℂ)) * (pauli i p.1 q.1 * pauli j p.2 q.2) =
      ∑ i, pauli i p.1 q.1 * pauli i p.2 q.2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [h1, pauli_all]
  have h2 : (p.1 = q.2 ∧ q.1 = p.2) ↔ p = q.swap := by
    rw [Prod.ext_iff]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  simp only [h2, swapGate, Matrix.of_apply]
  split_ifs <;> push_cast <;> norm_num

/-- For two quantum bits the three matches on the same question add up to at most one. -/
theorem quantum_matches {s : Both (Fin 3)} (hs : s ∈ quantumBits.two) :
    ∑ q, sheet s (some q) (some q) ≤ 1 := by
  rw [quantum_two] at hs
  obtain ⟨-, h⟩ := hs
  have h0 : sheet s none none = 1 := rfl
  -- the difference of *first up, second down* and *first down, second up*
  have h1 := h.dotProduct_mulVec_nonneg
    (fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0)
  have h2 := (Complex.le_def.mp h1).1
  rw [Fin.sum_univ_three]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, density_apply,
    Fintype.sum_option, Fin.sum_univ_three, pauli, h0] at h2
  linarith

theorem other_mem_quantum : alwaysTheOther ∈ quantumBits.two := by
  rw [quantum_two]
  refine ⟨tells_unsheet (by simp), ?_⟩
  have h1 : density (sheet alwaysTheOther) =
      ((1 / 2 : ℝ) • (1 - swapGate))ᴴ * ((1 / 2 : ℝ) • (1 - swapGate)) := by
    have h2 : sheet alwaysTheOther = fun i j =>
        2 * (row (fun _ => 0) i * row (fun _ => 0) j) + (-1) * sheet alwaysTheSame i j := by
      rw [sheet_other, sheet_same]
      funext i j
      rcases i with _ | i <;> rcases j with _ | j
      · simp [row]; norm_num
      · simp [row]
      · simp [row]
      · simp only [row, Option.some.injEq]
        split_ifs <;> simp_all
    have h3 : spin (row fun _ => 0) = 1 := by
      unfold spin
      rw [Fintype.sum_option]; simp [row, pauli]
    have h4 : ((1 / 2 : ℝ) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - swapGate))ᴴ =
        (1 / 2 : ℝ) • (1 - swapGate) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, swapGate_herm,
        Matrix.conjTranspose_one]; simp
    have h5 : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - swapGate) * (1 - swapGate) =
        (2 : ℝ) • (1 - swapGate) := by
      simp only [sub_mul, mul_sub, swapGate_sq, one_mul, mul_one]
      module
    rw [h2, density_lin, density_rows, h3, density_same, Matrix.one_kronecker_one, h4,
      Matrix.smul_mul, Matrix.mul_smul, h5]
    module
  rw [h1]
  exact posSemidef_conjTranspose_mul_self _

/-- In the least world with half a trade the three matches on the same question add up to at least
minus one. -/
theorem least_matches {s : Both (Fin 3)} (hs : s ∈ (least (halfTrade 1)).two) :
    -1 ≤ ∑ q, sheet s (some q) (some q) := by
  obtain ⟨-, h⟩ := hs
  have h1 : convexHull ℝ (ownSheets (Fin 3) ∪ halfTrade 1 '' ownSheets (Fin 3)) ⊆
      {F | -1 ≤ ∑ q, F (some q) (some q)} := by
    have own : ∀ X Y : Fin 3 → ℝ, ∑ q, X q ^ 2 ≤ 1 → ∑ q, Y q ^ 2 ≤ 1 →
        -1 ≤ ∑ q, row X (some q) * row Y (some q) := by
      intro X Y hX hY
      have h2 : ∑ q, -(X q * Y q) ≤ ∑ q, (X q ^ 2 + Y q ^ 2) / 2 :=
        Finset.sum_le_sum fun q _ => by nlinarith [sq_nonneg (X q + Y q)]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h2
      simp only [row]
      linarith
    refine convexHull_min ?_ (convex_of_mix fun c h0 h1 F hF G hG => ?_)
    · rintro F (⟨X, Y, hX, hY, rfl⟩ | ⟨G, ⟨X, Y, hX, hY, rfl⟩, rfl⟩)
      · exact own X Y hX hY
      · have h2 : ∑ q, halfTrade 1 (fun i j => row X i * row Y j) (some q) (some q) =
            ∑ q, row X (some q) * row Y (some q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          fin_cases q <;> simp [halfTrade, crossed]
        change -1 ≤ ∑ q, halfTrade 1 (fun i j => row X i * row Y j) (some q) (some q)
        rw [h2]
        exact own X Y hX hY
    · change -1 ≤ ∑ q, (c * F (some q) (some q) + (1 - c) * G (some q) (some q))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h2 : -1 ≤ ∑ q, F (some q) (some q) := hF
      have h3 : -1 ≤ ∑ q, G (some q) (some q) := hG
      nlinarith
  exact h1 h

theorem least_sub_quantum : (least (halfTrade 1)).two ⊆ quantumBits.two := by
  rw [quantum_two]
  rintro s ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have h3 : convexHull ℝ (ownSheets (Fin 3) ∪ halfTrade 1 '' ownSheets (Fin 3)) ⊆
      {F | (density F).PosSemidef} := by
    refine convexHull_min ?_ (convex_of_mix fun c h0 h1 F hF G hG => ?_)
    · rintro F (⟨X, Y, hX, hY, rfl⟩ | ⟨G, ⟨X, Y, hX, hY, rfl⟩, rfl⟩)
      · change (density _).PosSemidef
        rw [density_rows]
        exact ((spin_psd hX).kronecker (spin_psd hY)).smul (by norm_num)
      · change (density _).PosSemidef
        rw [density_halfTrade, density_rows]
        refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
        exact ((spin_psd hX).kronecker (spin_psd hY)).smul (by norm_num)
    · change (density _).PosSemidef
      rw [density_lin]
      exact (Matrix.PosSemidef.smul hF h0).add (Matrix.PosSemidef.smul hG (by linarith))
  exact h3 h2

/-- Take a step of sheets that does what it has to do. Whatever the world, if its things are those
of the ball at most, if it meets *by chance*, *still a thing*, *a step leads from a way in which the
two can be to a way in which the two can be* and *two steps are the trade*, and if its step is the
given one, then two can be together there only in ways of the largest world. -/
theorem sub_largest [Fintype Q] [DecidableEq Q]
    {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ} (hT : HalfStep T) {W : World Q}
    (h0 : Demand W 0) (h4 : Demand W 4) (h5 : Demand W 5) (h6 : Demand W 6)
    (hone : W.one ⊆ ballWays Q) (hstep : ∀ s ∈ W.two, W.step s = stepOf T s) :
    W.two ⊆ (largest T).two := by
  have good : ∀ s ∈ W.two, Good (sheet s) := fun s hs =>
    good_of_heard (h0.2 s hs) fun q b h => (hone (h4 s hs q b h)).2
  have both : ∀ s ∈ W.two, GoodForBoth (sheet s) := by
    intro s hs
    have h7 : trade s ∈ W.two := by rw [← h6 s hs]; exact h5 _ (h5 s hs)
    have h8 := good _ h7
    have h9 : sheet (trade s) = fun i j => sheet s j i := by
      funext i j; exact sheet_trade s i j
    rw [h9] at h8
    exact ⟨good s hs, h8⟩
  intro s hs
  refine ⟨tells_of (h0.2 s hs), both s hs, ?_⟩
  have h7 := both _ (h5 s hs)
  rw [hstep s hs, sheet_stepOf hT] at h7
  exact h7

/-- Whatever the world, if its things are those of the ball at least, if it meets *tosses*, *each
whatever the other* and *a step leads from a way in which the two can be to a way in which the two
can be*, and if its step is the given step of sheets, then two can be together there in all ways of
the least world. -/
theorem least_sub [Fintype Q]
    {T : (Option Q → Option Q → ℝ) → Option Q → Option Q → ℝ} {W : World Q}
    (h1 : Demand W 1) (h3 : Demand W 3) (h5 : Demand W 5) (hone : ballWays Q ⊆ W.one)
    (hstep : ∀ s ∈ W.two, W.step s = stepOf T s) : (least T).two ⊆ W.two := by
  rintro s ⟨h7, h8⟩
  have own : ∀ X Y : Q → ℝ, ∑ q, X q ^ 2 ≤ 1 → ∑ q, Y q ^ 2 ≤ 1 →
      onTheirOwn (leansBy X) (leansBy Y) ∈ W.two ∧
        sheet (onTheirOwn (leansBy X) (leansBy Y)) = fun i j => row X i * row Y j := by
    intro X Y hX hY
    refine ⟨h3 _ (hone (leansBy_mem_ball hX)) _ (hone (leansBy_mem_ball hY)), ?_⟩
    rw [sheet_own (leansBy_adds_up X) (leansBy_adds_up Y), leaning_leansBy, leaning_leansBy]
  have h9 : convexHull ℝ (ownSheets Q ∪ T '' ownSheets Q) ⊆ {F | unsheet F ∈ W.two} := by
    refine convexHull_min ?_ (convex_of_mix fun c hc0 hc1 F hF G hG => ?_)
    · rintro F (⟨X, Y, hX, hY, rfl⟩ | ⟨G, ⟨X, Y, hX, hY, rfl⟩, rfl⟩)
      · change unsheet _ ∈ W.two
        rw [← (own X Y hX hY).2,
          unsheet_sheet (tells_own (leansBy_adds_up X) (leansBy_adds_up Y))]
        exact (own X Y hX hY).1
      · change unsheet _ ∈ W.two
        have h10 := h5 _ (own X Y hX hY).1
        rw [hstep _ (own X Y hX hY).1] at h10
        unfold stepOf at h10
        rw [(own X Y hX hY).2] at h10
        exact h10
    · change unsheet _ ∈ W.two
      rw [unsheet_mix]
      exact (h1.2 _ hF _ hG c hc0 hc1).1
  have h10 := h9 h8
  change unsheet (sheet s) ∈ W.two at h10
  rw [unsheet_sheet h7] at h10
  exact h10

/-- **The nine demands do not settle how two things can be together.** There are three worlds with
three questions that meet all nine demands, with the same ways of one thing, those that give chances
and whose leanings lie in the ball of radius one, and with the same step, half a trade. The second
is two quantum bits as in the textbooks. All ways of two things in the first are ways of two things
in the second, and all those in the second are ways in the third. Two quantum bits can be so that,
whichever of the three questions both are asked, the one always says what the other does not; in the
first world two things cannot be so. Two quantum bits cannot be so that, whichever of the three
questions both are asked, both always say the same; in the third world two things can be so. -/
theorem two_left_open : ∃ A B C : World (Fin 3),
    (∀ j, Demand A j) ∧ (∀ j, Demand B j) ∧ (∀ j, Demand C j) ∧ B = quantumBits ∧
    (A.one = B.one ∧ C.one = B.one ∧ B.one = {x | ChancesOfOne x ∧ ∑ q, leaning x q ^ 2 ≤ 1}) ∧
    (A.step = B.step ∧ C.step = B.step ∧
      ∀ s ∈ B.two, sheet (B.step s) = halfTrade 1 (sheet s)) ∧
    A.two ⊆ B.two ∧ B.two ⊆ C.two ∧
    ((∃ s ∈ B.two, ∀ q, s q true q true = 0 ∧ s q false q false = 0) ∧
      ¬∃ s ∈ A.two, ∀ q, s q true q true = 0 ∧ s q false q false = 0) ∧
    (∃ s ∈ C.two, ∀ q, s q true q false = 0 ∧ s q false q true = 0) ∧
      ¬∃ s ∈ B.two, ∀ q, s q true q false = 0 ∧ s q false q true = 0 := by
  have hT := halfTrade_halfStep (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  refine ⟨least (halfTrade 1), quantumBits, threeQuestions 1,
    fun j => least_meets hT (good_half (Or.inl rfl)) j (Or.inr (halfTrade_alike 1)),
    quantumBits_meets, threeQuestions_meets (Or.inl rfl), rfl,
    ⟨quantum_one.symm, quantum_one.symm, quantum_one⟩,
    ⟨quantum_step.symm, quantum_step.symm,
      fun s _ => by rw [quantum_step]; exact sheet_stepOf hT s⟩,
    least_sub_quantum, ?_,
    ⟨⟨alwaysTheOther, other_mem_quantum, fun q => ?_⟩, ?_⟩,
    ⟨alwaysTheSame, same_mem_largest, fun q => ?_⟩, ?_⟩
  · exact sub_largest hT (quantumBits_meets 0) (quantumBits_meets 4) (quantumBits_meets 5)
      (quantumBits_meets 6) quantum_one.subset fun s _ => by rw [quantum_step]
  · constructor <;> simp [alwaysTheOther, unsheet, sg]
  · rintro ⟨s, hs, h⟩
    have h1 := least_matches hs
    have h2 : ∀ q, sheet s (some q) (some q) = -1 := by
      intro q
      have h3 := hs.1.add_up q q
      have h4 := h q
      simp only [sheet]; linarith [h4.1, h4.2]
    simp only [h2] at h1
    norm_num at h1
  · constructor <;> simp [alwaysTheSame, unsheet, sg]
  · rintro ⟨s, hs, h⟩
    have h1 := quantum_matches hs
    have h2 : ∀ q, sheet s (some q) (some q) = 1 := by
      intro q
      have h3 := ((quantumBits_meets 0).2 s hs).add_up q q
      have h4 := h q
      simp only [sheet]; linarith [h4.1, h4.2]
    simp only [h2] at h1
    norm_num at h1

/-- **And this is the whole room there is.** Take any world with three questions that meets all nine
demands, in which the ways of one thing are those that give chances and whose leanings lie in the
ball of radius one, and in which a step is half a trade. Then two can be together there in all ways
of the least world and only in ways of the largest: in the least world they are together as two
things each on its own, as these are after a step, and as tosses between such ways give; in the
largest in all ways in which each of the two is still a thing when the other has answered, before a
step and after it (`largest_two`). -/
theorem two_between {W : World (Fin 3)} (h : ∀ j, Demand W j)
    (hone : W.one = {x | ChancesOfOne x ∧ ∑ q, leaning x q ^ 2 ≤ 1})
    (hstep : ∀ s ∈ W.two, sheet (W.step s) = halfTrade 1 (sheet s)) :
    (least (halfTrade 1)).two ⊆ W.two ∧ W.two ⊆ (largest (halfTrade 1)).two := by
  have hs : ∀ s ∈ W.two, W.step s = stepOf (halfTrade 1) s := by
    intro s hs
    unfold stepOf
    rw [← hstep s hs, unsheet_sheet (tells_of ((h 0).2 _ (h 5 s hs)))]
  exact ⟨least_sub (h 1) (h 3) (h 5) hone.ge hs,
    sub_largest (halfTrade_halfStep (Or.inl rfl)) (h 0) (h 4) (h 5) (h 6) hone.le hs⟩

end HalfATrade.Worlds

/-! ## Beyond the claims: the same questions under more names -/

namespace HalfATrade.Worlds
open HalfATrade

variable {Q Q' : Type*}

/-- **The same world with more names for its questions.** `f` says which question a new name stands
for, and `g` gives one new name to each question. -/
def renamed (f : Q' → Q) (g : Q → Q') (W : World Q) : World Q' where
  one := {x | ∃ y ∈ W.one, x = fun q => y (f q)}
  two := {s | ∃ t ∈ W.two, s = fun p a q b => t (f p) a (f q) b}
  step := fun s p a q b => W.step (fun p a q b => s (g p) a (g q) b) (f p) a (f q) b

/-- If each question has a new name that stands for it, then the world with the new names meets each
demand that the old one meets, but for *questions*. -/
theorem renamed_meets {f : Q' → Q} {g : Q → Q'} (h : ∀ q, f (g q) = q) {W : World Q} (j : Fin 9)
    (hj : j ≠ 2) (hW : Demand W j) : Demand (renamed f g W) j := by
  have back : ∀ t : Both Q, (renamed f g W).step (fun p a q b => t (f p) a (f q) b) =
      fun p a q b => W.step t (f p) a (f q) b := by
    intro t
    simp only [renamed, h]
  fin_cases j
  · constructor
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨fun q a => (hW.1 y hy).not_below _ _, fun q => (hW.1 y hy).add_up _⟩
    · rintro s ⟨t, ht, rfl⟩
      have h1 := hW.2 t ht
      exact ⟨fun p a q b => h1.not_below _ _ _ _, fun p q => h1.add_up _ _,
        fun p a q r => h1.one_by_itself _ _ _ _, fun q b p r => h1.other_by_itself _ _ _ _⟩
  · constructor
    · rintro x ⟨y, hy, rfl⟩ x' ⟨y', hy', rfl⟩ c h0 h1
      exact ⟨_, hW.1 y hy y' hy' c h0 h1, rfl⟩
    · rintro s ⟨t, ht, rfl⟩ s' ⟨t', ht', rfl⟩ c h0 h1
      refine ⟨⟨_, (hW.2 t ht t' ht' c h0 h1).1, rfl⟩, ?_⟩
      have h2 : toss c (fun p a q b => t (f p) a (f q) b) (fun p a q b => t' (f p) a (f q) b) =
          fun p a q b => toss c t t' (f p) a (f q) b := rfl
      rw [h2, back, back, back, (hW.2 t ht t' ht' c h0 h1).2]
      rfl
  · exact absurd rfl hj
  · rintro x ⟨y, hy, rfl⟩ x' ⟨y', hy', rfl⟩
    exact ⟨_, hW y hy y' hy', rfl⟩
  · rintro s ⟨t, ht, rfl⟩ q b h1
    exact ⟨_, hW t ht (f q) b h1, rfl⟩
  · rintro s ⟨t, ht, rfl⟩
    rw [back]
    exact ⟨_, hW t ht, rfl⟩
  · rintro s ⟨t, ht, rfl⟩
    rw [back, back, hW t ht]
    rfl
  · rintro x ⟨y, hy, rfl⟩
    have h2 : onTheirOwn (fun q => y (f q)) (fun q => y (f q)) =
        fun p a q b => onTheirOwn y y (f p) a (f q) b := rfl
    rw [h2, back, hW y hy]
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨_, hW y hy, rfl⟩

/-- **Without *questions* there can be any number of names from three on, even for two quantum
bits.** For each number from three on there is a world with so many questions that meets the other
eight demands, in which each question is one of the three questions of a quantum bit, each of these
three is there, and one thing and two things answer just as quantum bits do. -/
theorem without_questions (n : ℕ) (hn : 3 ≤ n) : ∃ (f : Fin n → Fin 3) (W : World (Fin n)),
    Function.Surjective f ∧ (∀ j, j ≠ 2 → Demand W j) ∧
    W.one = {x | ∃ y ∈ quantumBits.one, x = fun q => y (f q)} ∧
    W.two = {s | ∃ t ∈ quantumBits.two, s = fun p a q b => t (f p) a (f q) b} := by
  obtain ⟨f, h⟩ : ∃ f : Fin n → Fin 3, ∀ q, f (Fin.castLE hn q) = q := by
    refine ⟨fun k => if h : k.val < 3 then ⟨k.val, h⟩ else 2, fun q => ?_⟩
    have : (Fin.castLE hn q).val < 3 := q.isLt
    simp only [this, dite_true]
    rfl
  exact ⟨f, renamed f (Fin.castLE hn) quantumBits, fun q => ⟨_, h q⟩,
    fun j hj => renamed_meets h j hj (quantumBits_meets j), rfl, rfl⟩
end HalfATrade.Worlds

/-! ## The axioms used: see the end of `Main.lean` -/
