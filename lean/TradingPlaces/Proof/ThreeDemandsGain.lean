import TradingPlaces.Proof.ThreeDemandsSentence
import TradingPlaces.Proof.ThreeDemandsGainTrade

/-!
# What the one gains the other loses (part 5)

*The sentence:* **Any two things can trade places in two equal steps, whatever else there is, and in
each step what the one gains the other loses.**

In `ThreeDemandsSentence.lean` its last part reads: *a step leaves two that are alike as they are.*
Here it is said in another way: **what the one gains the other loses.** Take any two things that are
each on their own. For each question, how likely the one gives an answer and how likely the other
gives it add up to as much after a step as before (`GainIsLoss`). The words of the first two theorems
were settled before their proofs, but not saved beforehand.

* `two_steps_are_the_trade`: from the first two parts of the sentence it follows already that two
  steps are the trade in full, with no tie left between the two.
* `gain_is_loss_iff`: if the first two parts hold, the third says the same as this: what the one
  gains the other loses.

Both hold with less than was claimed, see `two_steps_are_the_trade_anyhow` (any list of questions,
and the thing may be in one way only) and `gain_is_loss_iff_anyhow` (a finite list, and again the
thing may be in one way only).

**The way, in plain words.** For the first: what shows as a trade is a trade
(`ThreeDemandsGainTrade.lean`). For the second: a step does not care which of the two is called
the first, for three steps are a step and a trade, in whichever order. So what the second shows
after a step of `x` and `y` is what the first shows after a step of `y` and `x`. From left to
right: put in two that are alike, each in `x` or in `y` by an even toss. They show the same after
a step as before; take away what comes of two in `x` and of two in `y`; what is left are the two
cases with one in `x` and one in `y`. From right to left: put in two that are alike. After a step
both show the same, and it adds up to twice what they showed before.

Beyond the claims:

* `gain_is_loss_for_all_pairs`, `gain_is_loss_among_others`: it holds then for any two things among
  others, tied to each other and to the others as it may be.
* `kept_on_average`: so, if all things of a group are asked the same question, how many say yes, on
  average, is the same after any step as before.
* `by_gain_iff`, `by_gain_is_enough`, `no_part_by_gain_can_go`: with these words half of the
  second part is enough: *after two equal steps the one shows what the other showed, and what the
  one gains the other loses, whatever else there is.* None of the three parts of it can go.
-/

set_option linter.deprecated false

namespace HalfATrade

open AnyNumber Gather Matrix Levels Three.LeftOut

variable {Q : Type*}

/-- **What the one gains the other loses.** Take any two things that are each on their own. For
each question, how likely the one gives an answer and how likely the other gives it add up to as
much after a step as before. -/
def GainIsLoss (W : Beginning Q) : Prop :=
  ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w → ∀ q b,
    otherSays (trade (W.step (onTheirOwn (byItself v) (byItself w)))) q b +
      otherSays (W.step (onTheirOwn (byItself v) (byItself w))) q b =
        byItself v q b + byItself w q b

namespace Gain

/-! ## What each of two shows by itself -/

/-- Of two that are each on their own the other shows its own way. (Of the first only this is used:
its answers add up to one.) -/
theorem other_shows {x y : Way Q} (hx : ∀ q, x q true + x q false = 1) (q : Q) (b : Bool) :
    otherSays (onTheirOwn x y) q b = y q b := by
  simp only [otherSays, onTheirOwn]
  linear_combination (y q b) * hx q

/-- And the one shows its own way. -/
theorem one_shows {x y : Way Q} (hy : ∀ q, y q true + y q false = 1) (q : Q) (b : Bool) :
    otherSays (trade (onTheirOwn x y)) q b = x q b := by
  simp only [otherSays, trade, onTheirOwn]
  linear_combination (x q b) * hy q

/-- By the first part of the sentence the answers of a single thing that comes about add up to
one. -/
theorem adds_up {W : Beginning Q} (h0 : TheSentence W 0) {x : Way Q} (hx : x ∈ comeWays W) :
    ∀ q, x q true + x q false = 1 :=
  (chances_one_of_row (h0 1 _ hx)).add_up

/-! ## Any number of steps -/

/-- What comes of any number of steps of two that come about comes about. -/
theorem steps_come {W : Beginning Q} (k : ℕ) {s : Both Q} (hs : CanComeAbout W 2 (rowOfTwo s)) :
    CanComeAbout W 2 (rowOfTwo ((W.step ^ k) s)) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [pow_succ']
    exact Three.step_can_come ih

/-- **What shows as a trade is a trade,** for any number `k` of steps. Let whatever comes about
come by chance. If after `k` steps of any two that were each on their own each shows by itself
what the other showed before, then `k` steps of the two are their trade, in full. -/
theorem many_steps {W : Beginning Q} (h0 : TheSentence W 0) (k : ℕ)
    (h : ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      EachShowsTheSame ((W.step ^ k) (onTheirOwn (byItself v) (byItself w)))
        (onTheirOwn (byItself w) (byItself v))) :
    ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      (W.step ^ k) (onTheirOwn (byItself v) (byItself w)) =
        onTheirOwn (byItself w) (byItself v) := by
  intro v w hv hw
  refine trade_of_shown h0 (W.step ^ k) (fun x hx y hy => ⟨steps_come k (own_comes hx hy),
    fun q b => ?_⟩) (byItself_mem hv) (byItself_mem hw)
  have h1 := h _ _ hx hy q b
  rw [byItself_rowOfOne, byItself_rowOfOne] at h1
  exact ⟨h1.1.trans (other_shows (adds_up h0 hy) q b), h1.2.trans (one_shows (adds_up h0 hx) q b)⟩

end Gain

open Gain

/-- **Two steps are the trade in full,** already from the first two parts of the sentence,
whatever the list of questions is, and also if a thing can be in one way only. -/
theorem two_steps_are_the_trade_anyhow (W : Beginning Q) (h0 : TheSentence W 0)
    (h1 : TheSentence W 1) : AsksOfAny W 1 := by
  intro v w hv hw
  have h := many_steps h0 2 (fun v w hv hw => by
    rw [pow_two]
    exact h1 v w hv hw) v w hv hw
  rw [pow_two] at h
  exact h

set_option linter.unusedVariables false in
set_option linter.unusedFintypeInType false in
/-- **Two steps are the trade in full,** already from the first two parts of the sentence. -/
theorem two_steps_are_the_trade (Q : Type) [Fintype Q] (W : Beginning Q) (h0 : TheSentence W 0)
    (h1 : TheSentence W 1) (hm : MoreThanOneWay W) : AsksOfAny W 1 :=
  two_steps_are_the_trade_anyhow W h0 h1

namespace Gain

/-! ## The heart of the second theorem -/

/-- **A step does not care which of the two is called the first.** Let whatever comes about come
by chance, for a finite list of questions, and let two steps be the trade. Then a step of the two,
called the other way round, gives the same, called the other way round: both are three steps. -/
theorem step_with_trade [Finite Q] {W : Beginning Q} (h0 : TheSentence W 0) (h1 : AsksOfAny W 1)
    {v w : Row Q 1} (hv : CanComeAbout W 1 v) (hw : CanComeAbout W 1 w) :
    W.step (onTheirOwn (byItself w) (byItself v)) =
      trade (W.step (onTheirOwn (byItself v) (byItself w))) := by
  have h2 := (second_demand_for_all_pairs h0).1 h1
  have h3 := own_comes (byItself_mem hv) (byItself_mem hw)
  rw [← h2 _ (Three.step_can_come h3), h1 v w hv hw]

/-- **The heart of the second theorem.** Let whatever comes about come by chance, and let a step
not care which of the two is called the first. Then this says the same: two that are alike each
show after a step what they showed; and what the one gains the other loses. (The list of questions
need not be finite, and nothing is said of two steps.) -/
theorem gain_iff_of_no_first {W : Beginning Q} (h0 : TheSentence W 0)
    (hs : ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      W.step (onTheirOwn (byItself w) (byItself v)) =
        trade (W.step (onTheirOwn (byItself v) (byItself w)))) :
    TheSentence W 2 ↔ GainIsLoss W := by
  have c1 : ∀ {v}, CanComeAbout W 1 v → ∀ q, byItself v q true + byItself v q false = 1 :=
    fun hv => adds_up h0 (byItself_mem hv)
  constructor
  · intro h2 v w hv hw q b
    -- `u` is an even toss between the two ways
    have hu : CanComeAbout W 1 (tossRow (1 / 2) v w) :=
      .toss (1 / 2) (by norm_num) (by norm_num) hv hw
    have e : onTheirOwn (byItself v) (byItself w) + onTheirOwn (byItself w) (byItself v) =
        (4 : ℝ) • onTheirOwn (byItself (tossRow (1 / 2) v w)) (byItself (tossRow (1 / 2) v w)) -
          onTheirOwn (byItself v) (byItself v) - onTheirOwn (byItself w) (byItself w) := by
      funext p a r c
      simp only [onTheirOwn, byItself, tossRow, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have e1 := congrArg W.step e
    rw [map_add, map_sub, map_sub, map_smul] at e1
    have e2 := congrFun (congrFun (congrFun (congrFun e1 q) b) q) true
    have e3 := congrFun (congrFun (congrFun (congrFun e1 q) b) q) false
    have a1 := (h2 _ hv q b).2.trans (one_shows (c1 hv) q b)
    have a2 := (h2 _ hw q b).2.trans (one_shows (c1 hw) q b)
    have a3 := (h2 _ hu q b).2.trans (one_shows (c1 hu) q b)
    have a4 := congrArg (fun s => otherSays (trade s) q b) (hs v w hv hw)
    have a5 : byItself (tossRow (1 / 2) v w) q b =
        1 / 2 * byItself v q b + (1 - 1 / 2) * byItself w q b := rfl
    simp only [otherSays, trade, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith
  · intro h v hv q b
    have h1 := h v v hv hv q b
    have h2 := congrArg (fun s => otherSays s q b) (hs v v hv hv)
    rw [other_shows (c1 hv), one_shows (c1 hv)]
    constructor <;> linarith

end Gain

/-- **What the one gains the other loses, says the same as the third part,** for a finite list of
questions, and also if a thing can be in one way only. -/
theorem gain_is_loss_iff_anyhow [Finite Q] (W : Beginning Q) (h0 : TheSentence W 0)
    (h1 : TheSentence W 1) : TheSentence W 2 ↔ GainIsLoss W :=
  gain_iff_of_no_first h0 fun _ _ hv hw =>
    step_with_trade h0 (two_steps_are_the_trade_anyhow W h0 h1) hv hw

set_option linter.unusedVariables false in
set_option linter.unusedFintypeInType false in
/-- **What the one gains the other loses, says the same as the third part.** -/
theorem gain_is_loss_iff (Q : Type) [Fintype Q] (W : Beginning Q) (h0 : TheSentence W 0)
    (h1 : TheSentence W 1) (hm : MoreThanOneWay W) : TheSentence W 2 ↔ GainIsLoss W :=
  gain_is_loss_iff_anyhow W h0 h1

/-! ## Beyond the claims: any two among others -/

namespace Gain

/-- How likely the one says `b`, asked `q`, and how likely the other does, added up. -/
def bothSay (q : Q) (b : Bool) : Both Q →ₗ[ℝ] ℝ where
  toFun s := otherSays (trade s) q b + otherSays s q b
  map_add' s t := by
    simp only [otherSays, trade, Pi.add_apply]
    ring
  map_smul' c s := by
    simp only [otherSays, trade, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- What holds for two that are each on their own holds for all tables that are made of such two. -/
theorem gain_on_made {W : Beginning Q} (h0 : TheSentence W 0) (h : GainIsLoss W) {s : Both Q}
    (hs : s ∈ Submodule.span ℝ {t | ∃ x ∈ comeWays W, ∃ y ∈ comeWays W, onTheirOwn x y = t})
    (q : Q) (b : Bool) : bothSay q b (W.step s) = bothSay q b s := by
  refine LinearMap.eqOn_span' (f := bothSay q b ∘ₗ W.step) (g := bothSay q b) ?_ hs
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h1 := h _ _ hx hy q b
  rw [byItself_rowOfOne, byItself_rowOfOne] at h1
  change _ = otherSays (trade (onTheirOwn x y)) q b + otherSays (onTheirOwn x y) q b
  rw [one_shows (adds_up h0 hy), other_shows (adds_up h0 hx)]
  exact h1

end Gain

/-- **What the one gains the other loses, for any two that have come about together,** tied to
each other or not. Let whatever comes about come by chance, for a finite list of questions. Then
this says the same as for two that are each on their own. (Nothing is said of two steps, nor of
two that are alike.) -/
theorem gain_is_loss_for_all_pairs [Finite Q] {W : Beginning Q} (h0 : TheSentence W 0) :
    GainIsLoss W ↔ ∀ s : Both Q, CanComeAbout W 2 (rowOfTwo s) → ∀ q b,
      otherSays (trade (W.step s)) q b + otherSays (W.step s) q b =
        otherSays (trade s) q b + otherSays s q b := by
  constructor
  · exact fun h s hs => gain_on_made h0 h (pair_made_of_own (h0 2) hs)
  · intro h v w hv hw q b
    rw [h _ (own_comes (byItself_mem hv) (byItself_mem hw)) q b,
      one_shows (adds_up h0 (byItself_mem hw)), other_shows (adds_up h0 (byItself_mem hv))]

/-- **What the one gains the other loses, whatever else there is.** Let whatever comes about come
by chance, for a finite list of questions, and let what the one gains be what the other loses, for
any two that are each on their own. Then it is so for any two different things in any group that
can come about, tied to each other and to the others as it may be, and whatever the others are
asked and answer. -/
theorem gain_is_loss_among_others [Finite Q] {W : Beginning Q} (h0 : TheSentence W 0)
    (h : GainIsLoss W) {n : ℕ} {w : Row Q n} (hw : CanComeAbout W n w) {i j : Fin n} (hij : i ≠ j)
    (y : Fin n → Q) (a : Fin n → Bool) (q : Q) (b : Bool) :
    otherSays (trade (theTwoAt (stepAmong W.step i j w) i j y a)) q b +
        otherSays (theTwoAt (stepAmong W.step i j w) i j y a) q b =
      otherSays (trade (theTwoAt w i j y a)) q b + otherSays (theTwoAt w i j y a) q b := by
  rw [theTwoAt_stepped W.step hij]
  exact gain_on_made h0 h (two_among_made h0 hw hij y a) q b

/-- **How many say `b`, on average,** if all things of a group are asked the same question `q`. -/
def onAverage {n : ℕ} (w : Row Q n) (q : Q) (b : Bool) : ℝ :=
  ∑ a : Fin n → Bool, (∑ m, if a m = b then 1 else 0) * w (fun _ => q) a

/-- **In all nothing is gained and nothing lost.** Let whatever comes about come by chance, for a
finite list of questions, and let what the one gains be what the other loses, for any two that are
each on their own. Ask all things of a group the same question. How many of them say yes, on
average, is the same after a step of any two of them as before, whatever ties the things to each
other. So is how many say no. -/
theorem kept_on_average [Finite Q] {W : Beginning Q} (h0 : TheSentence W 0) (h : GainIsLoss W)
    {n : ℕ} {w : Row Q n} (hw : CanComeAbout W n w) {i j : Fin n} (hij : i ≠ j) (q : Q) (b : Bool) :
    onAverage (stepAmong W.step i j w) q b = onAverage w q b := by
  -- to change the answers of the two to all four pairs is to go through all rows four times
  have h1 : ∀ G : (Fin n → Bool) → ℝ,
      ∑ a, ∑ c, ∑ d, G (Function.update (Function.update a i c) j d) = 4 * ∑ a, G a := by
    intro G
    rw [sum_twice i fun a => ∑ d, G (Function.update a j d), sum_twice j]
    ring
  -- how many say `b`: the one, the other, and the rest
  have h2 : ∀ (a : Fin n → Bool) (c d : Bool),
      (∑ m, if Function.update (Function.update a i c) j d m = b then (1 : ℝ) else 0) =
        (if c = b then 1 else 0) + (if d = b then 1 else 0) +
          ∑ m ∈ (Finset.univ.erase i).erase j, if a m = b then 1 else 0 := by
    intro a c d
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩), Function.update_of_ne hij,
      Function.update_self, Function.update_self, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have h3 := Finset.mem_erase.1 hm
    rw [Function.update_of_ne h3.1, Function.update_of_ne (Finset.mem_erase.1 h3.2).1]
  have h3 : ∀ a, ∑ c, ∑ d, (∑ m, if Function.update (Function.update a i c) j d m = b then (1 : ℝ)
      else 0) * stepAmong W.step i j w (fun _ => q) (Function.update (Function.update a i c) j d) =
        ∑ c, ∑ d, (∑ m, if Function.update (Function.update a i c) j d m = b then (1 : ℝ) else 0) *
          w (fun _ => q) (Function.update (Function.update a i c) j d) := by
    intro a
    have g := fun b => gain_on_made h0 h (two_among_made h0 hw hij (fun _ => q) a) q b
    have e1 : ∀ c d, stepAmong W.step i j w (fun _ => q)
        (Function.update (Function.update a i c) j d) =
          W.step (theTwoAt w i j (fun _ => q) a) q c q d := by
      intro c d
      simp only [stepAmong, theTwoAt_answer_other w hij, theTwoAt_answer_one, Function.update_self,
        Function.update_of_ne hij]
    have e2 : ∀ c d, w (fun _ => q) (Function.update (Function.update a i c) j d) =
        theTwoAt w i j (fun _ => q) a q c q d := by
      intro c d
      simp only [theTwoAt, Function.update_eq_self_iff.2]
    have g1 := g b
    have g2 := g true
    have g3 := g false
    simp only [bothSay, LinearMap.coe_mk, AddHom.coe_mk, otherSays, trade] at g1 g2 g3
    simp only [h2, e1, e2, Fintype.sum_bool]
    set r := ∑ m ∈ (Finset.univ.erase i).erase j, if a m = b then (1 : ℝ) else 0
    cases b <;> simp only [reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      linear_combination g1 + r / 2 * (g2 + g3)
  have h4 := h1 fun a => (∑ m, if a m = b then (1 : ℝ) else 0) *
    stepAmong W.step i j w (fun _ => q) a
  have h5 := h1 fun a => (∑ m, if a m = b then (1 : ℝ) else 0) * w (fun _ => q) a
  simp only [h3] at h4
  simp only [onAverage]
  linarith
/-! ## Beyond the claims: the sentence in these words -/

/-- **The sentence with gain and loss in it.**

0. *Can, whatever else there is.* Whatever comes about, all answers come by chance.
1. *After two equal steps the one shows what the other showed.* This is half of the second part of
   `TheSentence`: nothing is said of what the other shows after two steps.
2. *What the one gains the other loses.* -/
def TheSentenceByGain (W : Beginning Q) : Fin 3 → Prop
  | 0 => TheSentence W 0
  | 1 => ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w → ∀ q b,
      otherSays (trade (W.step (W.step (onTheirOwn (byItself v) (byItself w))))) q b =
        byItself w q b
  | 2 => GainIsLoss W

/-- **It says the same as the sentence,** for a finite list of questions. -/
theorem by_gain_iff [Finite Q] (W : Beginning Q) :
    (∀ i, TheSentenceByGain W i) ↔ ∀ i, TheSentence W i := by
  constructor
  · intro h
    have h0 : TheSentence W 0 := h 0
    have h1 : TheSentence W 1 := by
      intro v w hv hw q b
      have mv := adds_up h0 (byItself_mem hv)
      have mw := adds_up h0 (byItself_mem hw)
      have c0 := own_comes (byItself_mem hv) (byItself_mem hw)
      have g1 := h 2 v w hv hw q b
      have g2 := (gain_is_loss_for_all_pairs h0).1 (h 2) _ (Three.step_can_come c0) q b
      have g3 := h 1 v w hv hw q b
      rw [other_shows mw, one_shows mv]
      exact ⟨by linarith, g3⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact (gain_is_loss_iff_anyhow W h0 h1).2 (h 2)
  · intro h i
    have h0 := h 0
    fin_cases i
    · exact h0
    · exact fun v w hv hw q b =>
        (h 1 v w hv hw q b).2.trans (one_shows (adds_up h0 (byItself_mem hv)) q b)
    · exact (gain_is_loss_iff_anyhow W h0 (h 1)).1 (h 2)

/-- **It is enough.** Take things of one kind with a finite list of questions, in any groups and
any ways at the beginning. Whatever comes about, let all answers come by chance; after two steps
let the one show what the other showed; let what the one gains be what the other loses; and let a
thing be in more than one way. Then they are quantum things, a step is half the trade, and this
for any number of them, as in `the_sentence_is_enough`. -/
theorem by_gain_is_enough (Q : Type) [Finite Q] (W : Beginning Q)
    (h : ∀ i, TheSentenceByGain W i) (hm : MoreThanOneWay W) :
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumRows E n := by
  have := Fintype.ofFinite Q
  exact the_sentence_is_enough Q W ((by_gain_iff W).1 h) hm

namespace Gain

/-- **Gain and loss say nothing of chances below nought.** As in `trade_demands_of_kind`: take a
kind of thing with a finite list of questions, one at least, whose ways and whose pairs after one
step are steady, and let it meet the demands 1, 2 and 3 of the four. Take its step, and let the
groups that are there at the beginning be any steady rows. Then the second and the third part of
`TheSentenceByGain` hold. -/
theorem gain_of_kind [Finite Q] [Nonempty Q] {K : KindOfThing Q} (he : SteadyAtFirst K)
    (d1 : Asks K 1) (d2 : Asks K 2) (d3 : Asks K 3) {W : Beginning Q} (hT : W.step = K.step)
    (hg : ∀ n, ∀ w ∈ W.groups n, Steady w) : TheSentenceByGain W 1 ∧ TheSentenceByGain W 2 := by
  have := Fintype.ofFinite Q
  have hs : ∀ v, CanComeAbout W 1 v → ∀ q, byItself v q true + byItself v q false = 1 :=
    fun v hv => byItself_steady
      (steady_of_groups (by rw [hT]; exact keeps_sums he d1 d2 d3) hg hv)
  have hm : ∀ v, CanComeAbout W 1 v → byItself v ∈ steadySums Q := fun v hv p q => by
    rw [hs v hv, hs v hv]
  constructor
  · intro v w hv hw q b
    rw [hT, twice_on_pairs he d1 d2 _ (own_mem (hm v hv) (hm w hw)), trade_own,
      one_shows (hs v hv)]
  · intro v w hv hw q b
    have m := own_mem (hm v hv) (hm w hw)
    have e1 := either_way_on_pairs he d1 d3 _ m
    have e2 := twice_on_pairs he d1 d2 _ (steady_step he d1 _ m)
    rw [twice_on_pairs he d1 d2 _ m] at e2
    rw [map_add, e2] at e1
    have a1 := congrFun (congrFun (congrFun (congrFun e1 q) true) q) b
    have a2 := congrFun (congrFun (congrFun (congrFun e1 q) false) q) b
    have a3 := other_shows (x := byItself v) (y := byItself w) (hs v hv) q b
    have a4 := one_shows (x := byItself v) (y := byItself w) (hs w hw) q b
    rw [hT]
    simp only [otherSays, trade, Pi.add_apply] at *
    linarith

end Gain

/-- **No part of it can go.** Whichever of the three parts of `TheSentenceByGain` is left out,
there are things with three questions that meet the two others and can be in more than one way,
and the ways of one of them are not all among those of a quantum thing that is asked a list which
tells all, with no number of levels. (The worlds are those of `none_of_the_three_can_go`.) -/
theorem no_part_by_gain_can_go :
    ∀ i : Fin 3, ∃ W : Beginning (Fin 3), (∀ j, j ≠ i → TheSentenceByGain W j) ∧
      MoreThanOneWay W ∧ ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧
        ∀ w, CanComeAbout W 1 w → byItself w ∈ quantumWays E := by
  intro i
  fin_cases i
  · -- all chances, and the step of the quantum bit
    obtain ⟨E, hE, -⟩ :
        ∃ E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, FullList E ∧ ∀ q, (E q).trace = (2 : ℕ) / 2 :=
      exists_fullList 2 (by norm_num)
    have h1 : ∀ k, CanComeAbout (allChances (quantumKind hE)) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (chances_of_faceUp k)
    have hK := quantumKind_meets hE
    have h2 := gain_of_kind (W := allChances (quantumKind hE)) (steady_at_first (hK 0))
      (hK 1) (hK 2) (hK 3) rfl (singles_all fun x hx => steady_of_chances (chances_rowOfOne hx))
    refine ⟨_, fun j hj => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h2.1
    · exact h2.2
  · -- all chances, and a step that does nothing
    have h1 : ∀ k, CanComeAbout (singles (allStill 2)) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (chances_of_faceUp k)
    have h0 : TheSentence (singles (allStill 2)) 0 := fun n w hw =>
      chances_of_still rfl (singles_all fun x hx => chances_rowOfOne hx) hw
    refine ⟨_, fun j hj => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact h0
    · exact absurd rfl hj
    · intro v w hv hw q b
      change otherSays (trade (onTheirOwn (byItself v) (byItself w))) q b +
        otherSays (onTheirOwn (byItself v) (byItself w)) q b = _
      rw [one_shows (adds_up h0 (byItself_mem hw)), other_shows (adds_up h0 (byItself_mem hv))]
  · -- the die with four faces
    have h1 : ∀ k, CanComeAbout (singles fourFaces) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (sure_is_way goOver ⟨k, rfl⟩)
    have h2 : AsksOfAny (singles fourFaces) 0 ∧ AsksOfAny (singles fourFaces) 1 :=
      dice_meet goOver_twice
    refine ⟨_, fun j hj => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact h2.1
    · intro v w hv hw q b
      rw [h2.2 v w hv hw]
      exact one_shows (adds_up h2.1 (byItself_mem hv)) q b
    · exact absurd rfl hj

end HalfATrade
