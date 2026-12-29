import TradingPlaces.Proof.AnyNumberNoneCanGoCoins

/-!
# None of the eight can go: a step by jumps, without half of the demand 1 (part 4, beyond P)

**What is proved here.** The demand 1, *tosses*, asks for two things: that a toss between two ways
is a way, and that a step of two goes along with the toss. The world `jumping` (one question, all
chances, and the step by jumps of `HalfATradeCanBe.lean`) meets the first and all the other seven
demands, but not the second (`jumping_meets`, `jumping_not_along`).

`step_of_coins`: with one question, a step that leads from chances of two to chances of two leads
from chances of any number to chances of that number, whatever else it does.

**The way, in plain words.** With one question nobody can be told anything by what another is asked.
So it is enough that the chances add up. To add them up, change the answers of the two to all four
pairs of answers: then each row of answers is met four times.
-/

namespace HalfATrade.AnyNumber.CanBe

open HalfATrade.Worlds

variable {Q : Type*} {n : ℕ}

/-! ## Sums over rows of answers, by the answers of two of them -/

/-- To go through all rows and to change the answer at `i` to yes and to no is to go through all
rows twice. -/
theorem sum_change (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    ∑ a, ∑ b, f (Function.update a i b) = 2 * ∑ a, f a := by
  have h : ∑ a, ∑ b, f (Function.update a i b) =
      ∑ p : (Fin n → Bool) × Bool, f (Function.update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
  have e : Function.Involutive
      fun p : (Fin n → Bool) × Bool => (Function.update p.1 i p.2, p.1 i) := by
    rintro ⟨a, b⟩
    simp
  rw [h, e.bijective.sum_comp (fun p : (Fin n → Bool) × Bool => f p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
    ← Finset.mul_sum]
  norm_num

/-- The same for two places: all rows four times. -/
theorem sum_change_two (i j : Fin n) (f : (Fin n → Bool) → ℝ) :
    ∑ a, ∑ b, ∑ d, f (Function.update (Function.update a i b) j d) = 4 * ∑ a, f a := by
  have h1 := sum_change i fun a => ∑ d, f (Function.update a j d)
  rw [h1, sum_change j f]
  ring

theorem update_two_two {α : Type*} (a : Fin n → α) {i j : Fin n} (hij : i ≠ j) (b d b' d' : α) :
    Function.update (Function.update (Function.update (Function.update a i b) j d) i b') j d' =
      Function.update (Function.update a i b') j d' := by
  funext m
  by_cases h1 : m = j
  · subst h1
    simp
  · by_cases h2 : m = i
    · subst h2
      simp [Function.update_of_ne h1]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

/-- What the two do does not hang on what is written in their places. -/
theorem theTwoAt_change (w : Row Q n) {i j : Fin n} (hij : i ≠ j) (x : Fin n → Q)
    (a : Fin n → Bool) (b d : Bool) :
    theTwoAt w i j x (Function.update (Function.update a i b) j d) = theTwoAt w i j x a := by
  funext p b' q d'
  simp only [theTwoAt, update_two_two a hij]

theorem othersAnswer_change (w : Row Q n) {i j : Fin n} (hij : i ≠ j) (x : Fin n → Q)
    (a : Fin n → Bool) (b d : Bool) :
    othersAnswer w i j x (Function.update (Function.update a i b) j d) =
      othersAnswer w i j x a := by
  simp only [othersAnswer, theTwoAt_change w hij]

/-- **After a step of two among many the numbers add up as before,** if for all rows the four
numbers that a step gives to the two add up to one whenever the others can answer so. -/
theorem sum_stepOfTwo (step : Both Q → Both Q) (w : Row Q n) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Q) (h : ∀ a, othersAnswer w i j x a ≠ 0 → ∑ b, ∑ d,
      step (fun p b q d => theTwoAt w i j x a p b q d / othersAnswer w i j x a) (x i) b (x j) d
        = 1) :
    ∑ a, stepOfTwo step i j w x a = ∑ a, w x a := by
  have key : ∀ a, ∑ b, ∑ d,
      stepOfTwo step i j w x (Function.update (Function.update a i b) j d) =
        ∑ b, ∑ d, w x (Function.update (Function.update a i b) j d) := by
    intro a
    have e : ∀ b d, stepOfTwo step i j w x (Function.update (Function.update a i b) j d) =
        othersAnswer w i j x a * step (fun p b q d => theTwoAt w i j x a p b q d /
          othersAnswer w i j x a) (x i) b (x j) d := by
      intro b d
      simp only [stepOfTwo, theTwoAt_change w hij, othersAnswer_change w hij]
      rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
    simp only [e, ← Finset.mul_sum]
    have e2 : ∑ b, ∑ d, w x (Function.update (Function.update a i b) j d) =
        othersAnswer w i j x a := by
      simp only [othersAnswer, theTwoAt, updated_back]
    rw [e2]
    by_cases h0 : othersAnswer w i j x a = 0
    · rw [h0, zero_mul]
    · rw [h a h0, mul_one]
  have h1 := sum_change_two i j fun a => stepOfTwo step i j w x a
  have h2 := sum_change_two i j fun a => w x a
  simp only [key] at h1
  linarith

/-! ## One question -/

/-- With one question a row of numbers not below nought that add up to one is a row of chances. -/
theorem chances_of_coins {w : Row (Fin 1) n} (h0 : ∀ x a, 0 ≤ w x a) (h1 : ∀ x, ∑ a, w x a = 1) :
    ChancesOfRow w :=
  ⟨h0, h1, fun i x a q => by rw [Subsingleton.elim (Function.update x i q) x]⟩

/-- Two coins among many are two coins, once the others have answered. -/
theorem two_coins {w : Row (Fin 1) n} (hw : ChancesOfRow w) {i j : Fin n} (x : Fin n → Fin 1)
    (a : Fin n → Bool) (h : othersAnswer w i j x a ≠ 0) :
    ChancesOfTwo fun p b q d => theTwoAt w i j x a p b q d / othersAnswer w i j x a := by
  have h0 : ∀ p b q d, 0 ≤ theTwoAt w i j x a p b q d := fun _ _ _ _ => hw.not_below _ _
  have hm : 0 ≤ othersAnswer w i j x a :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h0 _ _ _ _
  refine ⟨fun p b q d => div_nonneg (h0 _ _ _ _) hm, fun p q => ?_, fun p b q r => ?_,
    fun q b p r => ?_⟩
  · rw [Subsingleton.elim p (x i), Subsingleton.elim q (x j), ← add_div, ← add_div, ← add_div,
      div_eq_one_iff_eq h]
    simp only [othersAnswer, Fintype.sum_bool]
    ring
  · rw [Subsingleton.elim q r]
  · rw [Subsingleton.elim p r]

/-- **A step of two coins among many.** With one question: if a step leads from chances of two to
chances of two, then a step of two different ones among many leads from chances to chances. -/
theorem step_of_coins {step : Both (Fin 1) → Both (Fin 1)}
    (h : ∀ s, ChancesOfTwo s → ChancesOfTwo (step s)) {w : Row (Fin 1) n} (hw : ChancesOfRow w)
    {i j : Fin n} (hij : i ≠ j) : ChancesOfRow (stepOfTwo step i j w) := by
  refine chances_of_coins (fun x a => ?_) fun x => ?_
  · have hm : 0 ≤ othersAnswer w i j x a :=
      (hw.not_below x a).trans (le_othersAnswer hw.not_below i j x a)
    simp only [stepOfTwo]
    by_cases h0 : othersAnswer w i j x a = 0
    · rw [h0, zero_mul]
    · exact mul_nonneg hm ((h _ (two_coins hw x a h0)).not_below _ _ _ _)
  · rw [sum_stepOfTwo step w hij x fun a h0 => ?_, hw.add_up]
    have h1 := (h _ (two_coins hw x a h0)).add_up (x i) (x j)
    simp only [Fintype.sum_bool]
    linarith

/-! ## The world of jumps -/

/-- **A step by jumps,** for any number of coins: one question, all chances, and the step of
`Worlds.byJumps`. -/
noncomputable def jumping : Many (Fin 1) := allWith byJumps.step

/-- The step by jumps does not go along with a toss: there are two ways of two coins, and a fair
toss between them, so that a step after the toss is not the toss after the steps. -/
theorem jumping_not_along : ∃ s ∈ jumping.two, ∃ t ∈ jumping.two,
    jumping.step (toss (1 / 2) s t) ≠ toss (1 / 2) (jumping.step s) (jumping.step t) := by
  have hx : ChancesOfOne (leansBy fun _ : Fin 1 => (1 : ℝ)) :=
    chances_leansBy fun _ => by norm_num
  have hy : ChancesOfOne (leansBy fun _ : Fin 1 => (-1 : ℝ)) :=
    chances_leansBy fun _ => by norm_num
  have hs := chances_own hx hy
  have ht := chances_toss (c := 1 / 2) (by norm_num) (by norm_num) hs (chances_own hy hx)
  refine ⟨_, by rw [jumping, allWith_two]; exact hs, _, by rw [jumping, allWith_two]; exact ht,
    fun h => ?_⟩
  have h1 := congrFun (congrFun (congrFun (congrFun h 0) true) 0) false
  simp only [jumping, allWith, byJumps, jump, tilt, differ, turned, toss, onTheirOwn, leansBy,
    sg] at h1
  norm_num at h1

/-- **Without half of the demand 1.** With one question and all chances of any number of things
there is a step of two, by jumps, that meets all eight demands but the number 1, and this one is not
met. Of the number 1 the first half is met: a toss between two ways is a way. -/
theorem jumping_meets (j : Fin 8) : Asked jumping j ↔ j ≠ 1 := by
  obtain ⟨h0, h2, h3, h4⟩ := allWith_meets byJumps.step
  have e1 : jumping.one = byJumps.one := allWith_one _
  have e2 : jumping.two = byJumps.two := allWith_two _
  constructor
  · rintro h rfl
    obtain ⟨s, hs, t, ht, hst⟩ := jumping_not_along
    exact hst (h.2 s hs t ht _ (by norm_num) (by norm_num))
  · intro hj
    fin_cases j
    · exact h0
    · exact absurd rfl hj
    · exact h2
    · exact h3
    · exact h4
    · intro n w hw i j hij
      exact step_of_coins (fun s hs => byJumps_meets 5 (by decide) s hs) hw hij
    · intro s hs
      rw [e2] at hs
      exact byJumps_meets 6 (by decide) s hs
    · intro x hx
      rw [e1] at hx
      exact byJumps_meets 7 (by decide) x hx

end HalfATrade.AnyNumber.CanBe
