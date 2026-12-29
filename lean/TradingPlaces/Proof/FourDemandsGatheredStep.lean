import TradingPlaces.Proof.FourDemandsGatheredSums

/-!
# Four demands are enough: what a step keeps, for two and among others (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

`KeepsSums T` says of a rule `T` for tables of two: it leads from steady pairs to steady pairs, and
the four chances have the same sum after it as before.

What is proved here, in plain words:

* `chances_one_of_row`, `chances_two_of_row`: a row of one or of two that has chances is a way of
  one or of two that has chances.
* `others_stepAmong`, `total_stepAmong`: if `T` keeps sums, then a step of two different ones among
  others keeps them, too: how likely the answers of the others are still does not hang on what the
  one is asked, and all chances of a row of questions have the same sum as before.

The way: the table of the two at `i` and `j`, whatever the others say, is a steady pair. A sum over
all answers is counted out by changing the answer of the one at `i` in both ways, and then that of
the one at `j`.
-/

namespace HalfATrade.Gather

open AnyNumber

variable {Q : Type*} {n : ℕ}

/-! ## Rows of one and of two -/

/-- If a row of one thing has chances, so has the way of this thing. -/
theorem chances_one_of_row {x : Way Q} (h : ChancesOfRow (rowOfOne x)) : ChancesOfOne x where
  not_below q a := h.not_below (fun _ => q) fun _ => a
  add_up q := by
    have h1 := h.add_up fun _ => q
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at h1
    simpa [rowOfOne] using h1

/-- A row of two in which how likely the answers of the others are does not hang on what the one is
asked is a steady pair. -/
theorem steady_of_row {s : Both Q} (h : OthersByThemselves (rowOfTwo s)) : s ∈ steadyPairs Q := by
  constructor
  · intro p a q r
    have h1 := h 1 ![p, r] ![a, a] q
    simpa [rowOfTwo] using h1
  · intro q b p r
    have h1 := h 0 ![r, q] ![b, b] p
    simpa [rowOfTwo] using h1

/-- The sum of the four chances of two things that are asked `p` and `q`. -/
def fourTogether (p q : Q) : Both Q →ₗ[ℝ] ℝ where
  toFun s := ∑ b, ∑ d, s p b q d
  map_add' s t := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c s := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]

theorem fourTogether_apply (p q : Q) (s : Both Q) :
    fourTogether p q s = ∑ b, ∑ d, s p b q d := rfl

theorem fourTogether_trade (p q : Q) (s : Both Q) :
    fourTogether p q (trade s) = fourTogether q p s := by
  rw [fourTogether_apply, fourTogether_apply, Finset.sum_comm]
  rfl

theorem fourTogether_own (p q : Q) (x y : Way Q) : fourTogether p q (onTheirOwn x y) =
    (x p true + x p false) * (y q true + y q false) := by
  simp only [fourTogether_apply, onTheirOwn, Fintype.sum_bool]
  ring

/-- In a steady pair the sum of the four chances does not hang on the questions. -/
theorem fourTogether_steady {s : Both Q} (hs : s ∈ steadyPairs Q) (p q p' q' : Q) :
    fourTogether p q s = fourTogether p' q' s := by
  simp only [fourTogether_apply, Fintype.sum_bool]
  have h1 := hs.1 p true q q'
  have h2 := hs.1 p false q q'
  have h3 := hs.2 q' true p p'
  have h4 := hs.2 q' false p p'
  linarith

theorem sum_rowOfTwo (s : Both Q) (y : Fin 2 → Q) :
    ∑ a, rowOfTwo s y a = fourTogether (y 0) (y 1) s := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- If a row of two things has chances, so has the way of these two. -/
theorem chances_two_of_row {s : Both Q} (h : ChancesOfRow (rowOfTwo s)) : ChancesOfTwo s where
  not_below p a q b := by
    have h1 := h.not_below ![p, q] ![a, b]
    simpa [rowOfTwo] using h1
  add_up p q := by
    have h1 := h.add_up ![p, q]
    rw [sum_rowOfTwo] at h1
    simp only [fourTogether_apply, Fintype.sum_bool, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1
    linarith
  one_by_itself := (steady_of_row h.others_by_themselves).1
  other_by_itself := (steady_of_row h.others_by_themselves).2

/-! ## A step that keeps sums -/

/-- **A step keeps sums:** it leads from steady pairs to steady pairs, and the four chances have the
same sum after it as before. -/
structure KeepsSums (T : Both Q →ₗ[ℝ] Both Q) : Prop where
  steady : ∀ s ∈ steadyPairs Q, T s ∈ steadyPairs Q
  four : ∀ s ∈ steadyPairs Q, ∀ p q, fourTogether p q (T s) = fourTogether p q s

/-- The two at `i` and `j` among others, as a rule that goes along with sums. -/
def twoAtMap (i j : Fin n) (y : Fin n → Q) (a : Fin n → Bool) : Row Q n →ₗ[ℝ] Both Q where
  toFun w := theTwoAt w i j y a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Whatever the others are asked and answer, the table of the two at `i` and `j` is a steady pair,
if `i` is not `j` and if how likely the answers of the others are never hangs on what the one is
asked. -/
theorem theTwoAt_steady {w : Row Q n} (hw : OthersByThemselves w) {i j : Fin n} (hij : i ≠ j)
    (y : Fin n → Q) (a : Fin n → Bool) : theTwoAt w i j y a ∈ steadyPairs Q := by
  have h1 : ∀ p b q, ∑ d, theTwoAt w i j y a p b q d =
      ∑ d, w (Function.update y i p) (Function.update (Function.update a i b) j d) := by
    intro p b q
    exact hw j (Function.update y i p) (Function.update a i b) q
  have h2 : ∀ q d p, ∑ b, theTwoAt w i j y a p b q d =
      ∑ b, w (Function.update y j q) (Function.update (Function.update a j d) i b) := by
    intro q d p
    rw [← hw i (Function.update y j q) (Function.update a j d) p]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [theTwoAt, Function.update_comm hij, Function.update_comm hij]
  constructor
  · intro p b q r
    rw [← Fintype.sum_bool (theTwoAt w i j y a p b q),
      ← Fintype.sum_bool (theTwoAt w i j y a p b r), h1, h1]
  · intro q d p r
    rw [← Fintype.sum_bool fun b => theTwoAt w i j y a p b q d,
      ← Fintype.sum_bool fun b => theTwoAt w i j y a r b q d, h2, h2]

/-- The table of the two at `i` and `j` does not hang on what is written down for the one at `i`:
not on the question. -/
theorem theTwoAt_question_one (w : Row Q n) (i j : Fin n) (y : Fin n → Q) (a : Fin n → Bool)
    (q : Q) : theTwoAt w i j (Function.update y i q) a = theTwoAt w i j y a := by
  funext p c r d
  simp only [theTwoAt, Function.update_idem]

/-- And not on the answer. -/
theorem theTwoAt_answer_one (w : Row Q n) (i j : Fin n) (y : Fin n → Q) (a : Fin n → Bool)
    (b : Bool) : theTwoAt w i j y (Function.update a i b) = theTwoAt w i j y a := by
  funext p c r d
  simp only [theTwoAt, Function.update_idem]

/-- The table of the two at `i` and `j` does not hang on what is written down for the one at `j`:
not on the question. -/
theorem theTwoAt_question_other (w : Row Q n) {i j : Fin n} (hij : i ≠ j) (y : Fin n → Q)
    (a : Fin n → Bool) (q : Q) :
    theTwoAt w i j (Function.update y j q) a = theTwoAt w i j y a := by
  funext p c r d
  simp only [theTwoAt]
  rw [Function.update_comm hij.symm, Function.update_idem]

/-- And not on the answer. -/
theorem theTwoAt_answer_other (w : Row Q n) {i j : Fin n} (hij : i ≠ j) (y : Fin n → Q)
    (a : Fin n → Bool) (b : Bool) :
    theTwoAt w i j y (Function.update a j b) = theTwoAt w i j y a := by
  funext p c r d
  simp only [theTwoAt]
  rw [Function.update_comm hij.symm, Function.update_idem]

/-- **A step of two among others:** how likely the answers of the others are still does not hang on
what the one is asked. Conditions: this is so before the step, the two are not the same, and the
step leads from steady pairs to steady pairs. -/
theorem others_stepAmong {T : Both Q →ₗ[ℝ] Both Q} (hT : ∀ s ∈ steadyPairs Q, T s ∈ steadyPairs Q)
    {w : Row Q n} (hw : OthersByThemselves w) {i j : Fin n} (hij : i ≠ j) :
    OthersByThemselves (stepAmong T i j w) := by
  intro k y a q
  have hs := hT _ (theTwoAt_steady hw hij y a)
  by_cases hki : k = i
  · subst hki
    simp only [stepAmong, theTwoAt_question_one, theTwoAt_answer_one, Function.update_self,
      Function.update_of_ne hij.symm, Fintype.sum_bool]
    exact hs.2 (y j) (a j) q (y k)
  by_cases hkj : k = j
  · subst hkj
    simp only [stepAmong, theTwoAt_question_other w hij, theTwoAt_answer_other w hij,
      Function.update_self, Function.update_of_ne hij, Fintype.sum_bool]
    exact hs.1 (y i) (a i) q (y k)
  · have e : ∑ b, theTwoAt w i j (Function.update y k q) (Function.update a k b) =
        ∑ b, theTwoAt w i j y (Function.update a k b) := by
      funext p b r d
      simp only [Finset.sum_apply, theTwoAt]
      have h := hw k (Function.update (Function.update y i p) j r)
        (Function.update (Function.update a i b) j d) q
      simp only [Function.update_comm hki, Function.update_comm hkj]
      exact h
    have h := congrArg (fun s => T s (y i) (a i) (y j) (a j)) e
    simp only [map_sum, Finset.sum_apply] at h
    simp only [stepAmong, Function.update_of_ne (Ne.symm hki), Function.update_of_ne (Ne.symm hkj)]
    exact h

/-- To sum over all rows of answers, and each time over both answers of the one at `i`, counts each
row twice. -/
theorem sum_twice (i : Fin n) (G : (Fin n → Bool) → ℝ) :
    ∑ a, ∑ b, G (Function.update a i b) = 2 * ∑ a, G a := by
  have h1 : ∀ a : Fin n → Bool, ∑ b, G (Function.update a i b) =
      G a + G (Function.update a i !a i) := by
    intro a
    rw [Fintype.sum_bool]
    cases h : a i
    · have e : Function.update a i false = a := by rw [← h, Function.update_eq_self]
      rw [e, add_comm, Bool.not_false]
    · have e : Function.update a i true = a := by rw [← h, Function.update_eq_self]
      rw [e, Bool.not_true]
  have h2 : Function.Involutive fun a : Fin n → Bool => Function.update a i !a i := by
    intro a
    simp
  have h3 : ∑ a, G (Function.update a i !a i) = ∑ a, G a :=
    Equiv.sum_comp (h2.toPerm _) G
  simp only [h1, Finset.sum_add_distrib, h3]
  ring

/-- **A step of two among others:** the chances of a row of questions have the same sum as before.
Conditions: how likely the answers of the others are does not hang on what the one is asked before
the step, the two are not the same, and the step keeps sums. -/
theorem total_stepAmong {T : Both Q →ₗ[ℝ] Both Q} (hT : KeepsSums T) {w : Row Q n}
    (hw : OthersByThemselves w) {i j : Fin n} (hij : i ≠ j) (y : Fin n → Q) :
    ∑ a, stepAmong T i j w y a = ∑ a, w y a := by
  have h1 : ∀ G : (Fin n → Bool) → ℝ,
      ∑ a, ∑ b, ∑ d, G (Function.update (Function.update a i b) j d) = 4 * ∑ a, G a := by
    intro G
    rw [sum_twice i fun a => ∑ d, G (Function.update a j d), sum_twice j]
    ring
  have h2 : ∀ a, ∑ b, ∑ d, stepAmong T i j w y (Function.update (Function.update a i b) j d) =
      ∑ b, ∑ d, w y (Function.update (Function.update a i b) j d) := by
    intro a
    have h := hT.four _ (theTwoAt_steady hw hij y a) (y i) (y j)
    simp only [fourTogether_apply] at h
    simp only [stepAmong, theTwoAt_answer_other w hij, theTwoAt_answer_one, Function.update_self,
      Function.update_of_ne hij]
    rw [h]
    simp only [theTwoAt, Function.update_eq_self]
  have h3 := h1 (stepAmong T i j w y)
  have h4 := h1 (w y)
  simp only [h2] at h3
  linarith

end HalfATrade.Gather
