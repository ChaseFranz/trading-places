import TradingPlaces.Proof.AnyNumberCanBe

/-!
# None of the eight can go: rows of chances (part 4, beyond claim P)

**What is proved here.** Tools for the worlds of the next files.

* Rows of chances stay rows of chances: after a toss (`chances_tossRow`), with one more on its own
  (`chances_oneMoreAlone`), and once one of them has answered (`chances_heard_row`).
* `chances_rowOfOne`, `chances_rowOfTwo`: chances of one thing and of two are rows of chances.
* `stepOfTwo_id`: a step that does nothing to two does nothing to two among many.
* `NoQuantumThing`: what it means that the ways of one thing are not those of a quantum thing,
  whatever the number of levels and the full list. `not_asQuantumThings`: then the things are not as
  the claims have it. `noQuantumThing_of_card`: this is so if the number of questions and one more
  is no square, for then there is no full list with so many questions.

**The way, in plain words.** Sums over rows of answers are taken apart: first the answer at one
place, then the answers at the others.
-/

namespace HalfATrade.AnyNumber.CanBe

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {n : ℕ}

/-! ## Rows of chances -/

/-- A sum over rows of answers is taken apart at one place. -/
theorem sum_row_apart (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ a, f a = ∑ b, ∑ a : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) i b a) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type]
  rfl

theorem chances_tossRow {w v : Row Q n} (hw : ChancesOfRow w) (hv : ChancesOfRow v) {c : ℝ}
    (h0 : 0 ≤ c) (h1 : c ≤ 1) : ChancesOfRow (tossRow c w v) where
  not_below x a := add_nonneg (mul_nonneg h0 (hw.not_below x a))
    (mul_nonneg (sub_nonneg.mpr h1) (hv.not_below x a))
  add_up x := by
    simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum, hw.add_up, hv.add_up]
    ring
  others_by_themselves i x a q := by
    simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum, hw.others_by_themselves i x a q,
      hv.others_by_themselves i x a q]

theorem oneMoreAlone_at (w : Row Q n) (c : Way Q) (x : Fin (n + 1) → Q) (b : Bool)
    (a : Fin n → Bool) :
    oneMoreAlone w c x (Fin.insertNth (α := fun _ => Bool) (Fin.last n) b a) =
      w (fun i => x i.castSucc) a * c (x (Fin.last n)) b := by
  simp only [oneMoreAlone, Fin.insertNth_last', Fin.snoc_castSucc, Fin.snoc_last]

theorem update_front {α : Type*} (x : Fin (n + 1) → α) (j : Fin n) (q : α) :
    (fun i : Fin n => Function.update x j.castSucc q i.castSucc) =
      Function.update (fun i : Fin n => x i.castSucc) j q := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne fun e => h (Fin.castSucc_injective n e)]

theorem update_last_front {α : Type*} (x : Fin (n + 1) → α) (q : α) :
    (fun i : Fin n => Function.update x (Fin.last n) q i.castSucc) = fun i => x i.castSucc := by
  funext i
  rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]

theorem update_front_last {α : Type*} (x : Fin (n + 1) → α) (j : Fin n) (q : α) :
    Function.update x j.castSucc q (Fin.last n) = x (Fin.last n) :=
  Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _

theorem chances_oneMoreAlone {w : Row Q n} (hw : ChancesOfRow w) {c : Way Q}
    (hc : ChancesOfOne c) : ChancesOfRow (oneMoreAlone w c) where
  not_below x a := mul_nonneg (hw.not_below _ _) (hc.not_below _ _)
  add_up x := by
    rw [sum_row_apart (Fin.last n)]
    simp only [oneMoreAlone_at, ← Finset.sum_mul, hw.add_up, one_mul, Fintype.sum_bool, hc.add_up]
  others_by_themselves i x a q := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [oneMoreAlone, update_last_front, Function.update_self, ← Finset.mul_sum,
        Fintype.sum_bool, hc.add_up]
    · simp only [oneMoreAlone, update_front, update_front_last, ← Finset.sum_mul]
      rw [hw.others_by_themselves j]

/-- **Once one of them has answered,** the others are in a row of chances, if they were with it
before. -/
theorem chances_heard_row {w : Row Q (n + 1)} (hw : ChancesOfRow w) (i : Fin (n + 1)) (q : Q)
    (b : Bool) {m : ℝ} (hm : m ≠ 0) (h : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
    ChancesOfRow fun x a => andTheOneAt i w q b x a / m := by
  have h0 : ∀ x a, 0 ≤ andTheOneAt i w q b x a := fun x a => hw.not_below _ _
  have hm0 : 0 ≤ m := by
    rw [← h fun _ => q]
    exact Finset.sum_nonneg fun a _ => h0 _ a
  refine ⟨fun x a => div_nonneg (h0 x a) hm0, fun x => ?_, fun j x a p => ?_⟩
  · rw [← Finset.sum_div, h, div_self hm]
  · rw [← Finset.sum_div, ← Finset.sum_div,
      others_andTheOneAt hw.others_by_themselves i q b j x a p]

/-- How likely a row of answers is, is no more than how likely the answers of the others are,
whatever the two say. -/
theorem le_othersAnswer {w : Row Q n} (hw : ∀ x a, 0 ≤ w x a) (i j : Fin n) (x : Fin n → Q)
    (a : Fin n → Bool) : w x a ≤ othersAnswer w i j x a := by
  have h0 : ∀ b d, 0 ≤ theTwoAt w i j x a (x i) b (x j) d := fun b d => hw _ _
  have h1 : theTwoAt w i j x a (x i) (a i) (x j) (a j) = w x a := by
    rw [theTwoAt, updated_back, updated_back]
  rw [← h1, othersAnswer]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun b => ∑ d, theTwoAt w i j x a (x i) b (x j) d)
    (fun b _ => Finset.sum_nonneg fun d _ => h0 b d) (Finset.mem_univ (a i)))
  exact Finset.single_le_sum (f := fun d => theTwoAt w i j x a (x i) (a i) (x j) d)
    (fun d _ => h0 _ d) (Finset.mem_univ (a j))

/-- **A step that does nothing** to two does nothing to two among many. -/
theorem stepOfTwo_id {w : Row Q n} (hw : ∀ x a, 0 ≤ w x a) (i j : Fin n) :
    stepOfTwo id i j w = w := by
  funext x a
  have h1 : theTwoAt w i j x a (x i) (a i) (x j) (a j) = w x a := by
    rw [theTwoAt, updated_back, updated_back]
  simp only [stepOfTwo, id]
  rw [h1]
  by_cases h : othersAnswer w i j x a = 0
  · have h2 := le_othersAnswer hw i j x a
    rw [h] at h2 ⊢
    rw [zero_mul]
    exact le_antisymm (hw x a) h2
  · exact mul_div_cancel₀ _ h

/-! ## Rows of one and rows of two -/

theorem sum_one_place (f : (Fin 1 → Bool) → ℝ) : ∑ a, f a = ∑ b, f fun _ => b :=
  ((Equiv.funUnique (Fin 1) Bool).symm.sum_comp f).symm

theorem sum_two_places (f : (Fin 2 → Bool) → ℝ) : ∑ a, f a = ∑ b, ∑ d, f ![b, d] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Chances of one thing are rows of chances, and the other way round. -/
theorem chances_rowOfOne {x : Way Q} : ChancesOfRow (rowOfOne x) ↔ ChancesOfOne x := by
  constructor
  · refine fun h => ⟨fun q a => h.not_below (fun _ => q) fun _ => a, fun q => ?_⟩
    have h1 := h.add_up fun _ => q
    rwa [sum_one_place, Fintype.sum_bool] at h1
  · refine fun h => ⟨fun y a => h.not_below _ _, fun y => ?_, fun i y a q => ?_⟩
    · rw [sum_one_place, Fintype.sum_bool]
      exact h.add_up (y 0)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [rowOfOne, Function.update_self, Fintype.sum_bool, h.add_up]

/-- Chances of two things are rows of chances, and the other way round. -/
theorem chances_rowOfTwo {s : Both Q} : ChancesOfRow (rowOfTwo s) ↔ ChancesOfTwo s := by
  constructor
  · refine fun h => ⟨fun p a q b => h.not_below ![p, q] ![a, b], fun p q => ?_, fun p a q r => ?_,
      fun q b p r => ?_⟩
    · have h1 := h.add_up ![p, q]
      rw [sum_two_places] at h1
      simp only [Fintype.sum_bool] at h1
      rw [← h1]
      simp only [rowOfTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · have h1 := h.others_by_themselves 1 ![p, r] ![a, true] q
      simpa [rowOfTwo] using h1
    · have h1 := h.others_by_themselves 0 ![r, q] ![true, b] p
      simpa [rowOfTwo] using h1
  · refine fun h => ⟨fun y a => h.not_below _ _ _ _, fun y => ?_, fun i y a q => ?_⟩
    · rw [sum_two_places]
      simp only [Fintype.sum_bool, rowOfTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← h.add_up (y 0) (y 1)]
      ring
    · fin_cases i
      · simpa [rowOfTwo] using h.other_by_itself (y 1) (a 1) q (y 0)
      · simpa [rowOfTwo] using h.one_by_itself (y 0) (a 0) q (y 1)

/-! ## No quantum thing -/

/-- **No quantum thing.** Whatever the number of levels and the full list of questions, the ways of
one thing, the rim counted in, are not the ways of one quantum thing. -/
def NoQuantumThing (X : Set (Way Q)) : Prop :=
  ∀ (N : ℕ) (E : Q → Matrix (Fin N) (Fin N) ℂ), FullList E → closure X ≠ (quantum E).one

/-- If the single thing is no quantum thing, then the things are not as the claims have it. -/
theorem not_asQuantumThings {M : Many Q} (h : NoQuantumThing M.one) : ¬AsQuantumThings M := by
  rintro ⟨N, -, E, hE, h1, -⟩
  refine h N E hE ?_
  ext x
  rw [mem_closure_one, h1, ← quantumMany_one]
  rfl

/-- **By counting.** If the number of questions and one more is no square, there is no full list
with so many questions, and no thing with these questions is a quantum thing. -/
theorem noQuantumThing_of_card [Fintype Q] (h : ∀ N : ℕ, N ^ 2 ≠ Fintype.card Q + 1)
    (X : Set (Way Q)) : NoQuantumThing X := by
  intro N E hE _
  have h1 := hE.card_add_one
  rw [Fintype.card_fin] at h1
  exact h N h1.symm

/-- Two is no square. So a thing with one question is no quantum thing. -/
theorem noQuantumThing_coin (X : Set (Way (Fin 1))) : NoQuantumThing X := by
  refine noQuantumThing_of_card (fun N h => ?_) X
  rw [Fintype.card_fin] at h
  rcases Nat.lt_or_ge N 2 with h1 | h1
  · interval_cases N <;> omega
  · nlinarith

/-- Five is no square. So a thing with four questions is no quantum thing. -/
theorem noQuantumThing_four (X : Set (Way (Fin 4))) : NoQuantumThing X := by
  refine noQuantumThing_of_card (fun N h => ?_) X
  rw [Fintype.card_fin] at h
  rcases Nat.lt_or_ge N 3 with h1 | h1
  · interval_cases N <;> omega
  · nlinarith

end HalfATrade.AnyNumber.CanBe
