import TradingPlaces.Proof.FourDemandsGatheredLess

/-!
# Four demands: a step on a clock with five hours (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This file makes a step for things with four questions. It is used in
`FourDemandsGatheredNoNumber.lean` to show that no fixed number of things is enough for the first
demand.

One thing has five numbers, a sum and four leanings, so two things have twenty-five, one for each
pair `(i, j)` of numbers from 0 to 4. Count with these as on a clock with five hours, and send the
pair `(i, j)` to `(2 j - i, 2 i - j)`. Done twice this is the trade, and pairs of equal numbers
stay where they are. Let the step be this on all that a trade turns into its opposite, and nothing
on the rest.

What is proved here, in plain words:

* `fiveStep_twice`: two steps are the trade, for two things on any two of the five axes.
* `fiveStep_either_way`: a step changes nothing on two things on two axes together with their trade.
* `fiveStep_mem`: after a step how likely an answer of the one is does not hang on what the other
  is asked, both ways round, whatever the table was before.
-/

namespace HalfATrade.Gather

open AnyNumber Matrix Levels

/-! ## Five numbers for one thing -/

/-- The five axes: `axis 0` answers all questions evenly, and `axis (q + 1)` is half the direction
of the question `q`. -/
noncomputable def axis (k : Fin 5) : Way (Fin 4) := fun q b =>
  if k = 0 then 1 / 2 else if k = q.succ then (if b then 1 / 2 else -(1 / 2)) else 0

/-- How much of the axis `k` there is: for 0 the sum of the chances of yes and no, for the others
how far one leans to yes. -/
def along (k : Fin 5) : Way (Fin 4) →ₗ[ℝ] ℝ where
  toFun x := Fin.cases (motive := fun _ => ℝ) (x 0 true + x 0 false)
    (fun q => x q true - x q false) k
  map_add' x y := by
    refine Fin.cases ?_ (fun q => ?_) k
    · simp only [Fin.cases_zero, Pi.add_apply]
      ring
    · simp only [Fin.cases_succ, Pi.add_apply]
      ring
  map_smul' c x := by
    refine Fin.cases ?_ (fun q => ?_) k
    · simp only [Fin.cases_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

theorem along_zero (x : Way (Fin 4)) : along 0 x = x 0 true + x 0 false := rfl

theorem along_succ (q : Fin 4) (x : Way (Fin 4)) : along q.succ x = x q true - x q false := rfl

theorem along_axis (k l : Fin 5) : along k (axis l) = if k = l then 1 else 0 := by
  refine Fin.cases ?_ (fun q => ?_) k <;> refine Fin.cases ?_ (fun r => ?_) l
  · rw [along_zero]
    simp only [axis, ite_true]
    norm_num
  · rw [along_zero, ite_eq_right (Fin.succ_ne_zero r).symm]
    simp only [axis, ite_eq_right (Fin.succ_ne_zero r)]
    split_ifs <;> simp_all
  · rw [along_succ, ite_eq_right (Fin.succ_ne_zero q)]
    simp only [axis, ite_true]
    norm_num
  · rw [along_succ]
    simp only [axis, ite_eq_right (Fin.succ_ne_zero r), Fin.succ_inj]
    by_cases h : r = q
    · subst h
      simp only [ite_true, Bool.false_eq_true, ite_false]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h), sub_zero]

/-- No number of an axis is more than a half. -/
theorem abs_axis_le (k : Fin 5) (q : Fin 4) (b : Bool) : |axis k q b| ≤ 1 / 2 := by
  simp only [axis]
  split_ifs <;> norm_num

theorem axis_zero (q : Fin 4) (b : Bool) : axis 0 q b = 1 / 2 := by simp [axis]

theorem axis_steady (k : Fin 5) : axis k ∈ steadySums (Fin 4) := by
  intro p q
  simp only [axis]
  split_ifs <;> simp_all

/-! ## The step -/

/-- The clock with five hours: `(i, j)` goes to `(half i j, half j i)`, and twice this is the
trade. -/
def half (i j : Fin 5) : Fin 5 := 2 * j - i

theorem half_half (i j : Fin 5) : half (half i j) (half j i) = j := by
  revert i j
  decide

theorem half_zero : half 0 0 = 0 := by decide

/-- What a step makes of two things on the axes `k` and `l`. -/
noncomputable def stepOfAxes (k l : Fin 5) : Both (Fin 4) :=
  (1 / 2 : ℝ) • (onTheirOwn (axis k) (axis l) + onTheirOwn (axis l) (axis k)) +
    (1 / 2 : ℝ) • (onTheirOwn (axis (half l k)) (axis (half k l)) -
      onTheirOwn (axis (half k l)) (axis (half l k)))

/-- How much of the pair of axes `(k, l)` there is in a table of two. -/
def alongTwo (k l : Fin 5) : Both (Fin 4) →ₗ[ℝ] ℝ where
  toFun s := along k fun p b => along l (s p b)
  map_add' s t := by
    rw [← map_add]
    congr 1
    funext p b
    exact map_add (along l) (s p b) (t p b)
  map_smul' c s := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext p b
    exact map_smul (along l) c (s p b)

theorem alongTwo_own (k l : Fin 5) (x y : Way (Fin 4)) :
    alongTwo k l (onTheirOwn x y) = along k x * along l y := by
  have h : (fun p b => along l (onTheirOwn x y p b)) = along l y • x := by
    funext p b
    have e : onTheirOwn x y p b = x p b • y := rfl
    rw [e, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  change along k (fun p b => along l (onTheirOwn x y p b)) = _
  rw [h, map_smul, smul_eq_mul, mul_comm]

/-- **The step** on the clock with five hours. -/
noncomputable def fiveStep : Both (Fin 4) →ₗ[ℝ] Both (Fin 4) :=
  ∑ k, ∑ l, (alongTwo k l).smulRight (stepOfAxes k l)

theorem fiveStep_apply (s : Both (Fin 4)) :
    fiveStep s = ∑ k, ∑ l, alongTwo k l s • stepOfAxes k l := by
  simp only [fiveStep, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem fiveStep_axes (k l : Fin 5) : fiveStep (onTheirOwn (axis k) (axis l)) = stepOfAxes k l := by
  rw [fiveStep_apply, Finset.sum_eq_single k, Finset.sum_eq_single l]
  · rw [alongTwo_own, along_axis, along_axis, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_smul]
  · intro l' _ h
    rw [alongTwo_own, along_axis, along_axis, ite_eq_right h, mul_zero, zero_smul]
  · simp
  · intro k' _ h
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [alongTwo_own, along_axis, ite_eq_right h, zero_mul, zero_smul]
  · simp

/-- Two steps are the trade, for two things on axes. -/
theorem fiveStep_twice (k l : Fin 5) :
    fiveStep (fiveStep (onTheirOwn (axis k) (axis l))) = onTheirOwn (axis l) (axis k) := by
  rw [fiveStep_axes, stepOfAxes]
  simp only [map_add, map_sub, map_smul, fiveStep_axes, stepOfAxes, half_half]
  module

/-- A step changes nothing on a pair of axes together with its trade. -/
theorem fiveStep_either_way (k l : Fin 5) :
    fiveStep (onTheirOwn (axis k) (axis l) + onTheirOwn (axis l) (axis k)) =
      onTheirOwn (axis k) (axis l) + onTheirOwn (axis l) (axis k) := by
  rw [map_add, fiveStep_axes, fiveStep_axes, stepOfAxes, stepOfAxes]
  module

/-- What a step makes is always a steady pair. -/
theorem fiveStep_mem (s : Both (Fin 4)) : fiveStep s ∈ steadyPairs (Fin 4) := by
  have h : ∀ k l, onTheirOwn (axis k) (axis l) ∈ steadyPairs (Fin 4) := fun k l =>
    own_mem (axis_steady k) (axis_steady l)
  rw [fiveStep_apply]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ _) (h _ _)))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (h _ _) (h _ _)))

end HalfATrade.Gather
