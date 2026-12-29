import TradingPlaces.Proof.FourDemandsWords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Four demands: small worlds, common ground (part 5)

**What is proved here.** Things that all four worlds of claim V need.

* `chances_of_allApart`: things that are each on their own, each in a way that comes by chance,
  answer by chance together.
* `chances_of_mix`: if odds decide between rows of chances, the outcome is a row of chances.
  `chances_of_numbers`: also with numbers that may be below nought, as long as the outcome is not.
* `theTwoAt_allApart`: the two at two places among things that are each on their own.
* `stepAmongMap`: a step of two among others is linear.
* `stepAmong_nothing`: if a step of two does nothing, a step of two among others does nothing.
* `three_iff_alike`: if an even toss between two ways of one thing is a way, too, then the demand
  3 says no more than this: two that are alike, each on its own, are left as they are.
* `not_four_questions`, `not_one_question`: there is no full list of four questions, nor of one,
  with any number of levels.
-/

namespace HalfATrade

open Matrix Levels

variable {Q : Type*} {n : ℕ}

/-! ## Things that are each on their own -/

/-- One place set apart from the others in a product of real numbers. -/
theorem prod_one_apart (i : Fin n) (f : Fin n → ℝ) :
    ∏ m, f m = f i * ∏ m ∈ Finset.univ.erase i, f m :=
  (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm

/-- Two places set apart from the others in a product of real numbers. -/
theorem prod_two_apart {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∏ m, f m = f i * f j * ∏ m ∈ (Finset.univ.erase i).erase j, f m := by
  rw [prod_one_apart i, mul_assoc,
    Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]

/-- **By chance, each on its own.** If each of `n` things is in a way that comes by chance and
they are each on their own, then all answers come by chance. -/
theorem chances_of_allApart {x : Fin n → Way Q} (h : ∀ i, ChancesOfOne (x i)) :
    ChancesOfRow (allApart x) where
  not_below y a := Finset.prod_nonneg fun i _ => (h i).not_below (y i) (a i)
  add_up y := by
    simp only [allApart]
    rw [← Fintype.prod_sum fun i b => x i (y i) b]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    exact (h i).add_up (y i)
  others_by_themselves i y a q := by
    have e : ∀ (z : Fin n → Q) (b : Bool), (∀ m, m ≠ i → z m = y m) →
        allApart x z (Function.update a i b) =
          x i (z i) b * ∏ m ∈ Finset.univ.erase i, x m (y m) (a m) := by
      intro z b hz
      rw [allApart, prod_one_apart i, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm), hz m (Finset.ne_of_mem_erase hm)]
    rw [Finset.sum_congr rfl fun b _ => e (Function.update y i q) b
        fun m hm => Function.update_of_ne hm _ _,
      Finset.sum_congr rfl fun b _ => e y b fun _ _ => rfl, ← Finset.sum_mul, ← Finset.sum_mul,
      Fintype.sum_bool, Fintype.sum_bool, (h i).add_up, (h i).add_up]

/-- The two at two different places `i` and `j` among things that are each on their own: they are
each on their own, times how likely it is that the others answer so. -/
theorem theTwoAt_allApart (x : Fin n → Way Q) {i j : Fin n} (hij : i ≠ j) (y : Fin n → Q)
    (a : Fin n → Bool) : theTwoAt (allApart x) i j y a =
      (∏ m ∈ (Finset.univ.erase i).erase j, x m (y m) (a m)) • onTheirOwn (x i) (x j) := by
  funext p b q d
  simp only [theTwoAt, allApart, Pi.smul_apply, smul_eq_mul, onTheirOwn]
  rw [prod_two_apart hij, Function.update_self, Function.update_self, Function.update_of_ne hij,
    Function.update_of_ne hij, Function.update_self, Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have h1 := Finset.ne_of_mem_erase hm
  have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
  rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h2]

/-! ## Odds between rows, and steps of two among others -/

/-- **Numbers between rows.** Let finitely many rows of chances be summed up with numbers `m` that
add up to one. If no number of the outcome is below nought, the outcome is a row of chances. (The
numbers `m` may be below nought.) -/
theorem chances_of_numbers {F : Type*} [Fintype F] {m : F → ℝ} (h1 : ∑ f, m f = 1)
    {w : F → Row Q n} (h : ∀ f, ChancesOfRow (w f)) (h0 : ∀ y a, 0 ≤ (∑ f, m f • w f) y a) :
    ChancesOfRow (∑ f, m f • w f) := by
  have e : ∀ y a, (∑ f, m f • w f) y a = ∑ f, m f * w f y a := by
    intro y a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨h0, ?_, ?_⟩
  · intro y
    simp only [e]
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, (h f).add_up, mul_one]
  · intro i y a q
    simp only [e]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Bool))]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, (h f).others_by_themselves]

/-- **Odds between rows.** If odds `m`, not below nought and adding up to one, decide between
finitely many rows of chances, the outcome is a row of chances. -/
theorem chances_of_mix {F : Type*} [Fintype F] {m : F → ℝ} (h0 : ∀ f, 0 ≤ m f) (h1 : ∑ f, m f = 1)
    {w : F → Row Q n} (h : ∀ f, ChancesOfRow (w f)) : ChancesOfRow (∑ f, m f • w f) := by
  refine chances_of_numbers h1 h fun y a => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun f _ => mul_nonneg (h0 f) ((h f).not_below y a)

/-- A step of two among others as a linear map. -/
def stepAmongMap (T : Both Q →ₗ[ℝ] Both Q) (i j : Fin n) : Row Q n →ₗ[ℝ] Row Q n where
  toFun := stepAmong T i j
  map_add' w v := by
    funext y a
    have e : theTwoAt (w + v) i j y a = theTwoAt w i j y a + theTwoAt v i j y a := rfl
    simp only [stepAmong, e, map_add, Pi.add_apply]
  map_smul' c w := by
    funext y a
    have e : theTwoAt (c • w) i j y a = c • theTwoAt w i j y a := rfl
    simp only [stepAmong, e, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- A step of two among others goes along with sums of multiples. -/
theorem stepAmong_mix {F : Type*} [Fintype F] (T : Both Q →ₗ[ℝ] Both Q) (i j : Fin n) (m : F → ℝ)
    (w : F → Row Q n) : stepAmong T i j (∑ f, m f • w f) = ∑ f, m f • stepAmong T i j (w f) := by
  have h : stepAmongMap T i j (∑ f, m f • w f) = ∑ f, m f • stepAmongMap T i j (w f) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun f _ => map_smul _ _ _
  exact h

/-- What is written again at two places is what was there. -/
theorem written_again {α : Type*} (y : Fin n → α) (i j : Fin n) :
    Function.update (Function.update y i (y i)) j (y j) = y := by
  rw [Function.update_eq_self, Function.update_eq_self]

/-- If a step of two does nothing, a step of two among others does nothing. -/
theorem stepAmong_nothing (i j : Fin n) (w : Row Q n) : stepAmong LinearMap.id i j w = w := by
  funext y a
  simp only [stepAmong, LinearMap.id_apply, theTwoAt, written_again]

/-! ## Two that are alike, and a toss that has settled which is which -/

/-- If a toss has settled which of two is in the way `x` and which in the way `y`: half the one
table and half the other. -/
theorem eitherWay_eq (x y : Way Q) :
    eitherWay x y = (1 / 2 : ℝ) • (onTheirOwn x y + onTheirOwn y x) := by
  funext p a q b
  simp only [eitherWay, toss, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- If both are in the same way, there is nothing for a toss to settle. -/
theorem eitherWay_self (x : Way Q) : eitherWay x x = onTheirOwn x x := by
  rw [eitherWay_eq]
  module

/-- **The demand 3 holds two that are alike:** if it is met, then two that are in the same way,
each on its own, are left as they are. -/
theorem alike_of_three {K : KindOfThing Q} (h : Asks K 3) :
    ∀ x ∈ K.ways, K.step (onTheirOwn x x) = onTheirOwn x x := by
  intro x hx
  have h1 := h x hx x hx
  rwa [eitherWay_self] at h1

/-- **If tosses make ways, two that are alike are enough.** Let an even toss between two ways of
one thing be a way, too. Then the demand 3 says no more than this: two that are in the same way,
each on its own, are left as they are. -/
theorem three_iff_alike {K : KindOfThing Q}
    (ht : ∀ x ∈ K.ways, ∀ y ∈ K.ways, tossOne (1 / 2) x y ∈ K.ways) :
    Asks K 3 ↔ ∀ x ∈ K.ways, K.step (onTheirOwn x x) = onTheirOwn x x := by
  refine ⟨alike_of_three, fun h x hx y hy => ?_⟩
  have e : onTheirOwn (tossOne (1 / 2) x y) (tossOne (1 / 2) x y) =
      (1 / 4 : ℝ) • onTheirOwn x x + (1 / 4 : ℝ) • onTheirOwn y y +
        (1 / 2 : ℝ) • eitherWay x y := by
    funext p a q b
    simp only [onTheirOwn, tossOne, eitherWay, toss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := h _ (ht x hx y hy)
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, h x hx, h y hy] at h1
  have h2 := congrArg (fun s => (2 : ℝ) • s) (add_left_cancel h1)
  simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using h2

/-! ## Numbers of questions that no full list has -/

/-- There is no full list of four questions, with any number of levels: five is no square. -/
theorem not_four_questions {N : ℕ} (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ¬FullList E := by
  intro hE
  have h := hE.card_add_one
  simp only [Fintype.card_fin] at h
  have h1 : N < 3 := by nlinarith
  interval_cases N <;> omega

/-- There is no full list of one question, with any number of levels: two is no square. -/
theorem not_one_question {N : ℕ} (E : Fin 1 → Matrix (Fin N) (Fin N) ℂ) : ¬FullList E := by
  intro hE
  have h := hE.card_add_one
  simp only [Fintype.card_fin] at h
  have h1 : N < 2 := by nlinarith
  interval_cases N <;> omega

end HalfATrade
