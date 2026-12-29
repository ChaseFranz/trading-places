import TradingPlaces.Proof.FourDemandsGatheredDemands

/-!
# Four demands are enough: all that can be heard of what comes of steps (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is step 2 of the argument by hand (a note that is not here). Take a row that comes of steps, for any
number of things. Ask some of them and go by one row of their answers. What is left for the rest is
a *part* of the row. (It is not scaled: its numbers add up to how likely these answers are.)
`Gathered K` holds the parts and all that sums and factors from nought on make of them.

What is proved here, in plain words:

* `gathered_step`, `gathered_heard`: a step of two among others, and one more of the things that
  answers, lead from what is gathered to what is gathered.
* `gathered_of_comesAbout`: all that comes about by steps, by tosses and by asking some of the
  things is gathered, if no chance of a row that comes of steps is below nought.
* `not_below_of_comesAbout`: so no chance of what comes about is below nought.
* `chances_of_comesAbout`: **what comes about has chances.** If the four demands are met, for a
  finite list of questions, one at least, then in each row that comes about no chance is below
  nought, for each row of questions the chances add up to one, and how likely the answers of the
  others are does not hang on what the one is asked.

The places of the things that are left are told by a one-to-one map `e` into the places of all. So
nothing has to be numbered anew when one more has answered.
-/

namespace HalfATrade

open AnyNumber

variable {Q : Type*}

namespace Gather

/-! ## Rows in which some places are filled -/

section Extend

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

theorem extend_update {e : α → β} (he : Function.Injective e) (f : α → γ) (g : β → γ) (i : α)
    (c : γ) : Function.extend e (Function.update f i c) g =
      Function.update (Function.extend e f g) (e i) c := by
  funext k
  by_cases hk : ∃ j, e j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [he.extend_apply]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne (he.ne hj), he.extend_apply]
  · rw [Function.extend_apply' _ _ _ hk, Function.update_of_ne fun h => hk ⟨i, h.symm⟩,
      Function.extend_apply' _ _ _ hk]

theorem extend_insertNth {n : ℕ} {e : Fin (n + 1) → β} (he : Function.Injective e) (i : Fin (n + 1))
    (c : γ) (f : Fin n → γ) (g : β → γ) :
    Function.extend e (Fin.insertNth (α := fun _ => γ) i c f) g =
      Function.extend (fun j => e (i.succAbove j)) f (Function.update g (e i) c) := by
  have he' : Function.Injective fun j => e (i.succAbove j) := he.comp Fin.succAbove_right_injective
  funext k
  by_cases hk : ∃ j, e j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [he.extend_apply]
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · rw [Fin.insertNth_apply_same, Function.extend_apply', Function.update_self]
      rintro ⟨l, hl⟩
      exact Fin.succAbove_ne _ _ (he hl)
    · rw [Fin.insertNth_apply_succAbove]
      exact (he'.extend_apply _ _ l).symm
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply', Function.update_of_ne]
    · exact fun h => hk ⟨i, h.symm⟩
    · rintro ⟨l, hl⟩
      exact hk ⟨_, hl⟩

end Extend

end Gather

/-! ## Parts, and what is gathered -/

/-- **A part:** what is left for some of `m` things once the others have answered. The things at
the places `e 0`, `e 1` and so on are asked and answer; the others are asked as in `y` and have
said as in `a`. -/
noncomputable def partOf {n m : ℕ} (e : Fin n → Fin m) (v : Row Q m) (y : Fin m → Q)
    (a : Fin m → Bool) : Row Q n := fun y' a' => v (Function.extend e y' y) (Function.extend e a' a)

/-- **What is gathered:** the parts of rows that come of steps, for any number of things, and all
that sums and factors from nought on make of them. -/
inductive Gathered (K : KindOfThing Q) {n : ℕ} : Row Q n → Prop
  | part {m : ℕ} (e : Fin n → Fin m) (he : Function.Injective e) {v : Row Q m}
      (hv : ComesOfSteps K v) (y : Fin m → Q) (a : Fin m → Bool) : Gathered K (partOf e v y a)
  | sum {w v : Row Q n} (hw : Gathered K w) (hv : Gathered K v) : Gathered K (w + v)
  | size {w : Row Q n} (t : ℝ) (ht : 0 ≤ t) (hw : Gathered K w) : Gathered K (t • w)

variable {K : KindOfThing Q}

namespace Gather

/-- A step of two of those that are left goes along with taking a part. -/
theorem stepAmong_partOf (T : Both Q →ₗ[ℝ] Both Q) {n m : ℕ} {e : Fin n → Fin m}
    (he : Function.Injective e) (v : Row Q m) (y : Fin m → Q) (a : Fin m → Bool) (i j : Fin n) :
    stepAmong T i j (partOf e v y a) = partOf e (stepAmong T (e i) (e j) v) y a := by
  funext y' a'
  have h : theTwoAt (partOf e v y a) i j y' a' =
      theTwoAt v (e i) (e j) (Function.extend e y' y) (Function.extend e a' a) := by
    funext p b q d
    simp only [theTwoAt, partOf, extend_update he]
  simp only [stepAmong, partOf, h, he.extend_apply]

theorem stepAmong_add (T : Both Q →ₗ[ℝ] Both Q) {n : ℕ} (i j : Fin n) (w v : Row Q n) :
    stepAmong T i j (w + v) = stepAmong T i j w + stepAmong T i j v := by
  funext y a
  have h : theTwoAt (w + v) i j y a = theTwoAt w i j y a + theTwoAt v i j y a := rfl
  simp only [stepAmong, h, map_add, Pi.add_apply]

theorem stepAmong_smul (T : Both Q →ₗ[ℝ] Both Q) {n : ℕ} (i j : Fin n) (t : ℝ) (w : Row Q n) :
    stepAmong T i j (t • w) = t • stepAmong T i j w := by
  funext y a
  have h : theTwoAt (t • w) i j y a = t • theTwoAt w i j y a := rfl
  simp only [stepAmong, h, map_smul, Pi.smul_apply]

theorem tossRow_eq {n : ℕ} (c : ℝ) (w v : Row Q n) : tossRow c w v = c • w + (1 - c) • v := rfl

/-- A step of two among others goes along with a toss. -/
theorem stepAmong_toss (T : Both Q →ₗ[ℝ] Both Q) {n : ℕ} (i j : Fin n) (c : ℝ) (w v : Row Q n) :
    stepAmong T i j (tossRow c w v) = tossRow c (stepAmong T i j w) (stepAmong T i j v) := by
  rw [tossRow_eq, tossRow_eq, stepAmong_add, stepAmong_smul, stepAmong_smul]

/-- What comes of steps is gathered. -/
theorem gathered_of_steps {n : ℕ} {w : Row Q n} (h : ComesOfSteps K w) (q : Q) : Gathered K w := by
  have e : partOf id w (fun _ => q) (fun _ => true) = w := by
    funext y a
    simp only [partOf, Function.extend_id]
  rw [← e]
  exact .part id Function.injective_id h _ _

/-- **A step** of two different ones leads from what is gathered to what is gathered. -/
theorem gathered_step {n : ℕ} {w : Row Q n} (h : Gathered K w) {i j : Fin n} (hij : i ≠ j) :
    Gathered K (stepAmong K.step i j w) := by
  induction h with
  | part e he hv y a =>
    rw [stepAmong_partOf K.step he]
    exact .part e he (.step _ _ (he.ne hij) hv) y a
  | sum _ _ h1 h2 =>
    rw [stepAmong_add]
    exact .sum h1 h2
  | size t ht _ h1 =>
    rw [stepAmong_smul]
    exact .size t ht h1

/-- **One more has answered:** this leads from what is gathered to what is gathered. -/
theorem gathered_heard {n : ℕ} {w : Row Q (n + 1)} (h : Gathered K w) (i : Fin (n + 1)) (q : Q)
    (b : Bool) : Gathered K (andTheOneAt i w q b) := by
  induction h with
  | @part m e he v hv y a =>
    have h1 : andTheOneAt i (partOf e v y a) q b = partOf (fun j => e (i.succAbove j)) v
        (Function.update y (e i) q) (Function.update a (e i) b) := by
      funext y' a'
      simp only [andTheOneAt, partOf, extend_insertNth he]
    rw [h1]
    exact .part _ (he.comp Fin.succAbove_right_injective) hv _ _
  | sum _ _ h1 h2 => exact .sum h1 h2
  | size t ht _ h1 => exact .size t ht h1

/-- No number of what is gathered is below nought, if no chance of a row that comes of steps is. -/
theorem not_below_of_gathered
    (h0 : ∀ (m : ℕ) (v : Row Q m), ComesOfSteps K v → ∀ y a, 0 ≤ v y a) {n : ℕ} {w : Row Q n}
    (h : Gathered K w) : ∀ y a, 0 ≤ w y a := by
  induction h with
  | part e he hv y a => exact fun y' a' => h0 _ _ hv _ _
  | sum _ _ h1 h2 => exact fun y a => add_nonneg (h1 y a) (h2 y a)
  | size t ht _ h1 => exact fun y a => mul_nonneg ht (h1 y a)

/-- **What comes about is gathered,** if no chance of a row that comes of steps is below nought and
if there is a question. -/
theorem gathered_of_comesAbout [Nonempty Q]
    (h0 : ∀ (m : ℕ) (v : Row Q m), ComesOfSteps K v → ∀ y a, 0 ≤ v y a) {n : ℕ} {w : Row Q n}
    (h : ComesAbout K n w) : Gathered K w := by
  induction h with
  | apart x hx => exact gathered_of_steps (.apart x hx) (Classical.arbitrary Q)
  | step i j hij _ ih => exact gathered_step ih hij
  | toss c hc hc' _ _ ih1 ih2 =>
    rw [tossRow_eq]
    exact .sum (.size c hc ih1) (.size _ (sub_nonneg.mpr hc') ih2)
  | @heard n w i q b m hm _ hs ih =>
    have h1 := gathered_heard ih i q b
    have h2 : 0 ≤ m := by
      rw [← hs fun _ => q]
      exact Finset.sum_nonneg fun a _ => not_below_of_gathered h0 h1 _ _
    have e : (fun x a => andTheOneAt i w q b x a / m) = m⁻¹ • andTheOneAt i w q b := by
      funext x a
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [e]
    exact .size _ (inv_nonneg.mpr h2) h1

/-- No chance of what comes about is below nought, if no chance of a row that comes of steps is and
if there is a question. -/
theorem not_below_of_comesAbout [Nonempty Q]
    (h0 : ∀ (m : ℕ) (v : Row Q m), ComesOfSteps K v → ∀ y a, 0 ≤ v y a) {n : ℕ} {w : Row Q n}
    (h : ComesAbout K n w) : ∀ y a, 0 ≤ w y a :=
  not_below_of_gathered h0 (gathered_of_comesAbout h0 h)

/-- **What comes about is steady:** how likely the answers of the others are does not hang on what
the one is asked, and the chances add up to one. Conditions: the step keeps sums, and in each way
of one thing the chances add up to one. -/
theorem steady_of_comesAbout (hK : KeepsSums K.step)
    (h1 : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1) {n : ℕ} {w : Row Q n}
    (h : ComesAbout K n w) : OthersByThemselves w ∧ ∀ y, ∑ a, w y a = 1 := by
  induction h with
  | apart x hx => exact steady_of_steps hK h1 (.apart x hx)
  | step i j hij _ ih =>
    exact ⟨others_stepAmong hK.steady ih.1 hij, fun y => by rw [total_stepAmong hK ih.1 hij, ih.2]⟩
  | toss c _ _ _ _ ih1 ih2 =>
    refine ⟨fun i x a q => ?_, fun y => ?_⟩
    · simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [ih1.1 i x a q, ih2.1 i x a q]
    · simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [ih1.2, ih2.2]
      ring
  | heard i q b m hm _ hs ih =>
    refine ⟨fun j x a p => ?_, fun y => ?_⟩
    · simp only [← Finset.sum_div]
      rw [others_andTheOneAt ih.1 i q b j x a p]
    · rw [← Finset.sum_div, hs, div_self hm]

end Gather

open Gather in
/-- **What comes about has chances.** Conditions: a finite list of questions, one at least, and the
four demands are met. Then for any number of things and each way of theirs that comes about by
steps, by tosses and by asking some of them: no chance is below nought, for each row of questions
the chances add up to one, and how likely the answers of the others are does not hang on what the
one is asked. -/
theorem chances_of_comesAbout [Fintype Q] [Nonempty Q] (h : ∀ i, Asks K i) {n : ℕ} {w : Row Q n}
    (hw : ComesAbout K n w) : ChancesOfRow w := by
  have h0 := steady_at_first (h 0)
  have h1 := steady_of_comesAbout (keeps_sums h0 (h 1) (h 2) (h 3)) h0.one hw
  exact ⟨not_below_of_comesAbout (fun m v hv => (h 0 m v hv).not_below) hw, h1.2, h1.1⟩

end HalfATrade
