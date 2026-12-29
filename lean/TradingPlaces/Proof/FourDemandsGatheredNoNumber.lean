import TradingPlaces.Proof.FourDemandsGatheredClock
import Mathlib.Algebra.Order.Chebyshev

/-!
# Four demands: no fixed number of things is enough (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The first demand speaks of *any* number of things. Would it do to ask it for up to three things, or
for up to a hundred? No.

What is proved here, in plain words:

* `no_fixed_number_will_do`: for each number `m` there is a kind of thing with four questions that
  meets the demands 1, 2 and 3 and for which all answers come by chance, whatever steps are taken,
  as long as there are no more than `m` things. But these things are no quantum things asked a full
  list of questions, with no number of levels: such a list has never just four questions.
* `well_up_to_some_number`: and with some number of things greater than `m` a chance does fall
  below nought.

The way: the step is the one of `FourDemandsGatheredClock.lean`. A row of `n` things is a sum of
rows in which each thing is on one of the five axes, each with a number. A step of two never
changes the sum of the squares of these numbers, and it leaves the number at the first axis for all
as it is. So if the ways of one thing lean only by very little, all other numbers of a row of `m`
things stay so small that no chance falls below nought.
-/

namespace HalfATrade

open Gather AnyNumber Matrix Levels

variable {n : ℕ}

namespace Gather

/-! ## Rows on axes -/

/-- Things that are each on their own, the one at `i` on the axis `k i`. -/
noncomputable def onAxes (k : Fin n → Fin 5) : Row (Fin 4) n := allApart fun i => axis (k i)

/-- The clock for the two at `i` and `j`. -/
def clockAt (i j : Fin n) (k : Fin n → Fin 5) : Fin n → Fin 5 :=
  Function.update (Function.update k i (half (k i) (k j))) j (half (k j) (k i))

/-- The clock turned back. -/
def backAt (i j : Fin n) (k : Fin n → Fin 5) : Fin n → Fin 5 :=
  Function.update (Function.update k i (half (k j) (k i))) j (half (k i) (k j))

theorem update_two {i j : Fin n} (hij : i ≠ j) (k : Fin n → Fin 5) (u v u' v' : Fin 5) :
    Function.update (Function.update (Function.update (Function.update k i u) j v) i u') j v' =
      Function.update (Function.update k i u') j v' := by
  rw [Function.update_comm hij.symm, Function.update_idem, Function.update_idem]

theorem read_one {i j : Fin n} (hij : i ≠ j) (k : Fin n → Fin 5) (u v : Fin 5) :
    Function.update (Function.update k i u) j v i = u := by
  rw [Function.update_of_ne hij, Function.update_self]

theorem clockAt_twice {i j : Fin n} (hij : i ≠ j) (k : Fin n → Fin 5) :
    clockAt i j (clockAt i j k) = Function.update (Function.update k i (k j)) j (k i) := by
  simp only [clockAt, update_two hij, read_one hij, Function.update_self, half_half]

/-- The clock for two different things, as a renumbering of the rows of axes. -/
def clock {i j : Fin n} (hij : i ≠ j) : Equiv.Perm (Fin n → Fin 5) where
  toFun := clockAt i j
  invFun := backAt i j
  left_inv k := by
    simp only [clockAt, backAt, update_two hij, read_one hij, Function.update_self, half_half,
      Function.update_eq_self]
  right_inv k := by
    simp only [clockAt, backAt, update_two hij, read_one hij, Function.update_self, half_half,
      Function.update_eq_self]

theorem clock_four {i j : Fin n} (hij : i ≠ j) (k : Fin n → Fin 5) :
    clock hij (clock hij (clock hij (clock hij k))) = k := by
  change clockAt i j (clockAt i j (clockAt i j (clockAt i j k))) = k
  rw [clockAt_twice hij, clockAt_twice hij]
  simp only [update_two hij, read_one hij, Function.update_self, Function.update_eq_self]

theorem clock_zero {i j : Fin n} (hij : i ≠ j) : clock hij 0 = 0 := by
  change clockAt i j 0 = 0
  simp only [clockAt, Pi.zero_apply, half_zero]
  rw [← Pi.zero_apply (M := fun _ : Fin n => Fin 5) i, Function.update_eq_self, Pi.zero_apply,
    ← Pi.zero_apply (M := fun _ : Fin n => Fin 5) j, Function.update_eq_self]

/-- A row on axes, read off at two places. -/
theorem onAxes_two {i j : Fin n} (hij : i ≠ j) (k : Fin n → Fin 5) (u v : Fin 5) (y : Fin n → Fin 4)
    (a : Fin n → Bool) : onAxes (Function.update (Function.update k i u) j v) y a =
      (∏ m ∈ (Finset.univ.erase i).erase j, axis (k m) (y m) (a m)) *
        onTheirOwn (axis u) (axis v) (y i) (a i) (y j) (a j) := by
  have h1 : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [onAxes, allApart, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ h1, read_one hij, Function.update_self]
  have h2 : ∏ m ∈ (Finset.univ.erase i).erase j,
      axis (Function.update (Function.update k i u) j v m) (y m) (a m) =
        ∏ m ∈ (Finset.univ.erase i).erase j, axis (k m) (y m) (a m) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hj := Finset.ne_of_mem_erase hm
    have hi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    rw [Function.update_of_ne hj, Function.update_of_ne hi]
  rw [h2, onTheirOwn]
  ring

/-- **A step of two on axes, among others.** -/
theorem step_onAxes {i j : Fin n} (hij : i ≠ j) (k : Fin n → Fin 5) :
    stepAmong fiveStep i j (onAxes k) =
      (1 / 2 : ℝ) • (onAxes k + onAxes (clock hij (clock hij k))) +
        (1 / 2 : ℝ) • (onAxes ((clock hij).symm k) - onAxes (clock hij k)) := by
  funext y a
  set c := ∏ m ∈ (Finset.univ.erase i).erase j, axis (k m) (y m) (a m) with hc
  have h1 : theTwoAt (onAxes k) i j y a = c • onTheirOwn (axis (k i)) (axis (k j)) := by
    funext p b q d
    have h2 := onAxes_two hij k (k i) (k j) (Function.update (Function.update y i p) j q)
      (Function.update (Function.update a i b) j d)
    rw [Function.update_eq_self, Function.update_eq_self] at h2
    rw [theTwoAt, h2]
    simp only [Function.update_self, Function.update_of_ne hij, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hj := Finset.ne_of_mem_erase hm
    have hi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    rw [Function.update_of_ne hj, Function.update_of_ne hi, Function.update_of_ne hj,
      Function.update_of_ne hi]
  have h3 : onAxes k y a = c * onTheirOwn (axis (k i)) (axis (k j)) (y i) (a i) (y j) (a j) := by
    have h4 := onAxes_two hij k (k i) (k j) y a
    rwa [Function.update_eq_self, Function.update_eq_self] at h4
  have h5 : onAxes (clock hij (clock hij k)) y a =
      c * onTheirOwn (axis (k j)) (axis (k i)) (y i) (a i) (y j) (a j) := by
    change onAxes (clockAt i j (clockAt i j k)) y a = _
    rw [clockAt_twice hij, onAxes_two hij]
  have h6 : onAxes ((clock hij).symm k) y a = c *
      onTheirOwn (axis (half (k j) (k i))) (axis (half (k i) (k j))) (y i) (a i) (y j) (a j) :=
    onAxes_two hij k _ _ y a
  have h7 : onAxes (clock hij k) y a = c *
      onTheirOwn (axis (half (k i) (k j))) (axis (half (k j) (k i))) (y i) (a i) (y j) (a j) :=
    onAxes_two hij k _ _ y a
  rw [stepAmong, h1, map_smul, fiveStep_axes]
  simp only [stepOfAxes, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, h3, h5, h6, h7]
  ring

/-! ## The squares -/

/-- What a step makes of the numbers of a row on axes. -/
noncomputable def turned {I : Type*} (σ : Equiv.Perm I) (G : I → ℝ) : I → ℝ := fun k =>
  1 / 2 * (G k + G (σ (σ k))) + 1 / 2 * (G (σ k) - G (σ.symm k))

/-- **The sum of the squares stays,** if the renumbering done four times changes nothing. -/
theorem squares_turned {I : Type*} [Fintype I] (σ : Equiv.Perm I) (h : ∀ k, σ (σ (σ (σ k))) = k)
    (G : I → ℝ) : ∑ k, turned σ G k ^ 2 = ∑ k, G k ^ 2 := by
  have hb : ∀ k, σ.symm k = σ (σ (σ k)) := fun k => by rw [Equiv.symm_apply_eq, h]
  have h1 : ∀ F : I → ℝ, ∑ k, (F k + F (σ k) + F (σ (σ k)) + F (σ (σ (σ k)))) = 4 * ∑ k, F k := by
    intro F
    have e1 := Equiv.sum_comp σ F
    have e2 := Equiv.sum_comp σ fun k => F (σ k)
    have e3 := Equiv.sum_comp σ fun k => F (σ (σ k))
    simp only [Finset.sum_add_distrib]
    linarith
  have h2 := h1 fun k => turned σ G k ^ 2
  have h3 := h1 fun k => G k ^ 2
  have h4 : ∀ k, turned σ G k ^ 2 + turned σ G (σ k) ^ 2 + turned σ G (σ (σ k)) ^ 2 +
      turned σ G (σ (σ (σ k))) ^ 2 =
        G k ^ 2 + G (σ k) ^ 2 + G (σ (σ k)) ^ 2 + G (σ (σ (σ k))) ^ 2 := by
    intro k
    simp only [turned, hb, h]
    ring
  simp only [h4] at h2
  linarith

/-- **A step of two goes over into the numbers of the row.** -/
theorem step_of_numbers {i j : Fin n} (hij : i ≠ j) (G : (Fin n → Fin 5) → ℝ) :
    stepAmong fiveStep i j (∑ k, G k • onAxes k) = ∑ k, turned (clock hij) G k • onAxes k := by
  have h1 : ∀ s : Finset (Fin n → Fin 5), stepAmong fiveStep i j (∑ k ∈ s, G k • onAxes k) =
      ∑ k ∈ s, G k • stepAmong fiveStep i j (onAxes k) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h0 := stepAmong_smul fiveStep i j 0 (0 : Row (Fin 4) n)
      rw [zero_smul, zero_smul] at h0
      rw [Finset.sum_empty, Finset.sum_empty, h0]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, stepAmong_add, stepAmong_smul, ih]
  have hb : ∀ k, (clock hij).symm ((clock hij).symm k) = clock hij (clock hij k) := fun k => by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, clock_four hij]
  have e1 : ∑ k, G k • onAxes (clock hij (clock hij k)) =
      ∑ k, G (clock hij (clock hij k)) • onAxes k := by
    rw [← Equiv.sum_comp ((clock hij).trans (clock hij)) fun k =>
      G (clock hij (clock hij k)) • onAxes k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Equiv.trans_apply, clock_four hij]
  have e2 : ∑ k, G k • onAxes ((clock hij).symm k) = ∑ k, G (clock hij k) • onAxes k := by
    rw [← Equiv.sum_comp (clock hij).symm fun k => G (clock hij k) • onAxes k]
    simp only [Equiv.apply_symm_apply]
  have e3 : ∑ k, G k • onAxes (clock hij k) = ∑ k, G ((clock hij).symm k) • onAxes k := by
    rw [← Equiv.sum_comp (clock hij) fun k => G ((clock hij).symm k) • onAxes k]
    simp only [Equiv.symm_apply_apply]
  rw [h1]
  simp only [step_onAxes hij, smul_add, smul_sub, smul_comm _ (1 / 2 : ℝ), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum, e1, e2, e3]
  simp only [turned, add_smul, mul_add, mul_sub, sub_smul, mul_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum]

/-! ## Things that lean by little -/

/-- Things with four questions that lean by little: the sum of the squares of the five numbers of
one thing is no more than `1 + δ`, and the first of them is one. -/
noncomputable def leanLittle (δ : ℝ) : KindOfThing (Fin 4) where
  ways := {x | ∃ v : Fin 5 → ℝ, v 0 = 1 ∧ ∑ l, v l ^ 2 ≤ 1 + δ ∧ ∑ l, v l • axis l = x}
  step := fiveStep

/-- Whatever comes of steps is a sum of rows on axes, the first with the number one, and the sum of
the squares of the numbers is no more than `(1 + δ) ^ n`. -/
theorem numbers_of_steps {δ : ℝ} {w : Row (Fin 4) n} (hw : ComesOfSteps (leanLittle δ) w) :
    ∃ G : (Fin n → Fin 5) → ℝ, G 0 = 1 ∧ ∑ k, G k ^ 2 ≤ (1 + δ) ^ n ∧ ∑ k, G k • onAxes k = w := by
  induction hw with
  | apart x hx =>
    choose v hv0 hv1 hv2 using hx
    refine ⟨fun k => ∏ i, v i (k i), Finset.prod_eq_one fun i _ => hv0 i, ?_, ?_⟩
    · have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 5)))
        fun i l => v i l ^ 2
      rw [Fintype.piFinset_univ] at h
      simp only [← Finset.prod_pow, ← h]
      calc ∏ i, ∑ l, v i l ^ 2 ≤ ∏ _i : Fin n, (1 + δ) :=
            Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
              fun i _ => hv1 i
        _ = (1 + δ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · funext y a
      have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 5)))
        fun i l => v i l * axis l (y i) (a i)
      rw [Fintype.piFinset_univ] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, onAxes, allApart, ← hv2,
        ← Finset.prod_mul_distrib, h]
  | step i j hij _ ih =>
    obtain ⟨G, h0, h1, rfl⟩ := ih
    refine ⟨turned (clock hij) G, ?_, ?_, (step_of_numbers hij G).symm⟩
    · have h2 : (clock hij).symm 0 = 0 := by rw [Equiv.symm_apply_eq, clock_zero hij]
      simp only [turned, clock_zero hij, h2, h0]
      norm_num
    · rwa [squares_turned _ (clock_four hij)]

/-- No number of a row on axes is more than one over two to the `n`. -/
theorem abs_onAxes_le (k : Fin n → Fin 5) (y : Fin n → Fin 4) (a : Fin n → Bool) :
    |onAxes k y a| ≤ (1 / 2) ^ n := by
  rw [onAxes, allApart, Finset.abs_prod]
  calc ∏ i, |axis (k i) (y i) (a i)| ≤ ∏ _i : Fin n, (1 / 2 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_axis_le _ _ _
    _ = (1 / 2) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Small numbers, no chance below nought.** If the number at the first axis for all is one and
the sum of all squares is no more than `1 + (1 / 5) ^ n`, then no number of the row is below
nought. -/
theorem not_below_of_squares {G : (Fin n → Fin 5) → ℝ} (h0 : G 0 = 1)
    (h1 : ∑ k, G k ^ 2 ≤ 1 + (1 / 5) ^ n) (y : Fin n → Fin 4) (a : Fin n → Bool) :
    0 ≤ (∑ k, G k • onAxes k) y a := by
  have e0 : onAxes (0 : Fin n → Fin 5) y a = (1 / 2) ^ n := by
    simp only [onAxes, allApart, Pi.zero_apply, axis_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  set s := Finset.univ.erase (0 : Fin n → Fin 5) with hs
  have h2 : ∑ k ∈ s, |G k| ^ 2 ≤ (1 / 5) ^ n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → Fin 5)), h0] at h1
    simp only [sq_abs]
    linarith
  have h3 : (s.card : ℝ) ≤ 5 ^ n := by
    have h4 : s.card ≤ Fintype.card (Fin n → Fin 5) := Finset.card_le_univ s
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at h4
    exact_mod_cast h4
  have h4 : ∑ k ∈ s, |G k| ≤ 1 := by
    have h5 : (∑ k ∈ s, |G k|) ^ 2 ≤ s.card * ∑ k ∈ s, |G k| ^ 2 := sq_sum_le_card_mul_sum_sq
    have h6 : (s.card : ℝ) * ∑ k ∈ s, |G k| ^ 2 ≤ 5 ^ n * (1 / 5) ^ n :=
      mul_le_mul h3 h2 (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
    have h7 : (5 : ℝ) ^ n * (1 / 5) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h8 : 0 ≤ ∑ k ∈ s, |G k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    nlinarith
  have h5 : |∑ k ∈ s, G k * onAxes k y a| ≤ (1 / 2) ^ n := by
    calc |∑ k ∈ s, G k * onAxes k y a| ≤ ∑ k ∈ s, |G k * onAxes k y a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ s, |G k| * (1 / 2) ^ n := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_onAxes_le k y a) (abs_nonneg _)
      _ = (∑ k ∈ s, |G k|) * (1 / 2) ^ n := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / 2) ^ n := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (1 / 2) ^ n := one_mul _
  have h6 := (abs_le.mp h5).1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → Fin 5)), h0, e0]
  linarith

/-! ## The demands 1, 2 and 3 -/

theorem little_one {δ : ℝ} {x : Way (Fin 4)} (hx : x ∈ (leanLittle δ).ways) (q : Fin 4) :
    x q true + x q false = 1 := by
  obtain ⟨v, h0, -, rfl⟩ := hx
  have h : ∀ l, axis l q true + axis l q false = if l = 0 then 1 else 0 := by
    intro l
    simp only [axis, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> norm_num
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← mul_add, h,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h0]

theorem little_questions {δ : ℝ} (hδ : 0 < δ) : Asks (leanLittle δ) 1 := by
  intro q
  have h1 : ∑ l, (Pi.single 0 1 : Fin 5 → ℝ) l • axis l = axis 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [Pi.single_eq_same, one_smul]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl, zero_smul]
    · simp
  have h2 : ∑ l, (Pi.single 0 1 + Pi.single q.succ √δ : Fin 5 → ℝ) l • axis l =
      axis 0 + √δ • axis q.succ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [h1, Finset.sum_eq_single q.succ]
    · rw [Pi.single_eq_same]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl, zero_smul]
    · simp
  refine ⟨axis 0, ⟨_, Pi.single_eq_same _ _, ?_, h1⟩, axis 0 + √δ • axis q.succ, ⟨_, ?_, ?_, h2⟩,
    fun h => ?_, fun p hp => ?_⟩
  · rw [Finset.sum_eq_single 0]
    · rw [Pi.single_eq_same]
      linarith
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl]
      norm_num
    · simp
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero q).symm, add_zero]
  · rw [Fin.sum_univ_succ, Finset.sum_eq_single q]
    · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero q).symm,
        Pi.single_eq_of_ne (Fin.succ_ne_zero q), zero_add, add_zero, Real.sq_sqrt hδ.le]
      norm_num
    · intro l _ hl
      have hl' : l.succ ≠ q.succ := fun h => hl (Fin.succ_injective _ h)
      rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero l), Pi.single_eq_of_ne hl']
      norm_num
    · simp
  · have h3 := congrFun h true
    have h4 : axis q.succ q true = 1 / 2 := by simp [axis]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4] at h3
    have h5 := Real.sqrt_pos.mpr hδ
    linarith
  · funext b
    have h4 : axis q.succ p b = 0 := by
      simp only [axis, ite_eq_right (Fin.succ_ne_zero q), Fin.succ_inj, ite_eq_right (Ne.symm hp)]
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h4, smul_zero, add_zero]

/-- Two things that are each on their own, on axes. -/
theorem own_on_axes (v v' : Fin 5 → ℝ) : onTheirOwn (∑ l, v l • axis l) (∑ l, v' l • axis l) =
    ∑ k, ∑ l, (v k * v' l) • onTheirOwn (axis k) (axis l) := by
  have h : ∀ x y : Way (Fin 4), onTheirOwn x y = ownMap (Fin 4) x y := fun _ _ => rfl
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

theorem little_twice (δ : ℝ) : Asks (leanLittle δ) 2 := by
  rintro x ⟨v, -, -, rfl⟩ y ⟨v', -, -, rfl⟩
  change fiveStep (fiveStep _) = _
  rw [own_on_axes, own_on_axes]
  simp only [map_sum, map_smul, fiveStep_twice]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

theorem little_either_way (δ : ℝ) : Asks (leanLittle δ) 3 := by
  rintro x ⟨v, -, -, rfl⟩ y ⟨v', -, -, rfl⟩
  change fiveStep _ = _
  have h1 : ∀ x y : Way (Fin 4),
      eitherWay x y = (1 / 2 : ℝ) • (onTheirOwn x y + onTheirOwn y x) := by
    intro x y
    funext p a q b
    simp only [eitherWay, toss, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h2 : onTheirOwn (∑ l, v l • axis l) (∑ l, v' l • axis l) +
      onTheirOwn (∑ l, v' l • axis l) (∑ l, v l • axis l) = ∑ k, ∑ l, (v k * v' l) •
        (onTheirOwn (axis k) (axis l) + onTheirOwn (axis l) (axis k)) := by
    rw [own_on_axes, own_on_axes, Finset.sum_comm (f := fun k l => (v' k * v l) • _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm (v' l), smul_add]
  rw [h1, h2, map_smul]
  simp only [map_sum, map_smul, fiveStep_either_way]

/-- For each number `m` there is room for a little lean. -/
theorem exists_little (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ m ≤ 1 + (1 / 5) ^ m := by
  have h1 : Filter.Tendsto (fun δ : ℝ => (1 + δ) ^ m) (nhds 0) (nhds ((1 + 0) ^ m)) :=
    ((continuous_const.add continuous_id).pow m).tendsto 0
  have h2 : ((1 : ℝ) + 0) ^ m < 1 + (1 / 5) ^ m := by
    rw [add_zero, one_pow]
    have : (0 : ℝ) < (1 / 5) ^ m := by positivity
    linarith
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds h2))
  refine ⟨ε / 2, by positivity, (h ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- For each number `m` there is a lean so little that all goes well with up to `m + 1` things. -/
theorem well_if_little (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ n, n ≤ m + 1 → ∀ w : Row (Fin 4) n,
    ComesOfSteps (leanLittle δ) w → ChancesOfRow w := by
  obtain ⟨δ, hδ, h1⟩ := exists_little (m + 1)
  refine ⟨δ, hδ, fun n hn w hw => ?_⟩
  have he : SteadyAtFirst (leanLittle δ) :=
    ⟨fun x hx => little_one hx, fun _ _ _ _ => fiveStep_mem _⟩
  have h2 := steady_of_steps
    (keeps_sums he (little_questions hδ) (little_twice δ) (little_either_way δ)) he.one hw
  refine ⟨?_, h2.2, h2.1⟩
  obtain ⟨G, h3, h4, rfl⟩ := numbers_of_steps hw
  refine not_below_of_squares h3 (h4.trans ?_)
  calc (1 + δ) ^ n ≤ (1 + δ) ^ (m + 1) := pow_le_pow_right₀ (by linarith) hn
    _ ≤ 1 + (1 / 5) ^ (m + 1) := h1
    _ ≤ 1 + (1 / 5) ^ n := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) hn
      linarith

/-- There is no full list of just four questions, with no number of levels. -/
theorem four_never_full (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ¬FullList E := by
  intro hE
  have h := hE.card_add_one
  simp only [Fintype.card_fin] at h
  have h2 : N < 3 := by nlinarith
  interval_cases N <;> omega

end Gather

/-- **No fixed number of things is enough.** For each number `m` there is a kind of thing with four
questions such that

* all answers come by chance as long as there are no more than `m` things: they begin each on its
  own, any two of them take a step, again and again, and then no chance is below nought, for each
  row of questions the chances add up to one, and how likely the answers of the others are does not
  hang on what the one is asked,
* in each way of one thing there are chances, each question asks for something of its own, two
  steps are the trade for two that are each on their own, and a step changes nothing if a toss has
  settled which of the two is in which way,

and these things are not quantum things that are asked a full list of questions, with no number of
levels. -/
theorem no_fixed_number_will_do (m : ℕ) : ∃ K : KindOfThing (Fin 4),
    (∀ n, n ≤ m → ∀ w : Row (Fin 4) n, ComesOfSteps K w → ChancesOfRow w) ∧
      (∀ x ∈ K.ways, ChancesOfOne x) ∧ Asks K 1 ∧ Asks K 2 ∧ Asks K 3 ∧
        ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ), FullList E ∧ K.ways ⊆ quantumWays E := by
  obtain ⟨δ, hδ, hc⟩ := well_if_little m
  refine ⟨leanLittle δ, fun n hn => hc n (by omega), fun x hx => ?_, little_questions hδ,
    little_twice δ, little_either_way δ, fun ⟨N, E, hE, _⟩ => four_never_full N E hE⟩
  have h2 := hc 1 (by omega) _ (ComesOfSteps.apart (fun _ => x) fun _ => hx)
  rw [allApart_one] at h2
  exact chances_one_of_row h2

/-- **It goes well with up to `m` things, and not with more.** For each number `m` there is a kind
of thing with four questions such that each question asks for something of its own, two steps are
the trade for two that are each on their own, a step changes nothing if a toss has settled which of
the two is in which way, and all answers come by chance as long as there are no more than `m`
things. But for some number of things greater than `m` there is a row that comes of steps and has a
number below nought. (This rests on the theorem of part 2.) -/
theorem well_up_to_some_number (m : ℕ) : ∃ K : KindOfThing (Fin 4), Asks K 1 ∧ Asks K 2 ∧ Asks K 3 ∧
    (∀ n, n ≤ m → ∀ w : Row (Fin 4) n, ComesOfSteps K w → ChancesOfRow w) ∧
      ∃ n, m < n ∧ ∃ w : Row (Fin 4) n, ComesOfSteps K w ∧ ∃ y a, w y a < 0 := by
  obtain ⟨δ, hδ, hc⟩ := well_if_little m
  refine ⟨leanLittle δ, little_questions hδ, little_twice δ, little_either_way δ,
    fun n hn => hc n (by omega), ?_⟩
  by_contra h
  have h0 : NeverBelow (leanLittle δ) := by
    intro n w hw y a
    by_contra h1
    push Not at h h1
    by_cases hn : n ≤ m
    · exact absurd ((hc n (by omega) w hw).not_below y a) (not_le.mpr h1)
    · exact absurd (h n (by omega) w hw y a) (not_le.mpr h1)
  obtain ⟨N, -, E, hE, -⟩ := less_is_enough (Fin 4) (leanLittle δ)
    ⟨fun x hx => little_one hx, fun _ _ _ _ => fiveStep_mem _⟩ h0 (little_questions hδ)
    (little_twice δ) (little_either_way δ)
  exact four_never_full N E hE

end HalfATrade
