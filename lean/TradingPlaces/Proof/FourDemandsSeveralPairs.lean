import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TradingPlaces.Proof.AnyNumberTableHeard

/-!
# Four demands: a step of two pairs is not made of steps of single things, matrices
(part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Four things make two pairs. Half the trade of the two pairs is a matrix for four things. Is it a
product of matrices, each of which is half the trade of two of the four?

What is proved here, in plain words:

* `Pairs.no_product`: no. For things with two levels at least, no product of half trades of two of
  four things is half the trade of the first two with the last two.

The way: look at rows of levels in which all four things but one are in the first level, and that
one is in the second. There are four such rows, one for each place, and half the trade of two things
is a matrix with four rows on them, with the determinant `i`. Half the trade of the two pairs has
the determinant `-1` there. Now look at the rows in which two of the four are in the first level and
two in the second. They make three pairings of the four things (who is with whom). On the pairings,
too, half the trade of two things has the determinant `i`, but half the trade of the two pairs
leaves all three alone, so it has the determinant `1`. So the number of the half trades in such a
product would have to be two more than a multiple of four, and a multiple of four as well.
-/

namespace HalfATrade

open Matrix Complex AnyNumber

namespace Pairs

/-! ## Half the trade on a few rows -/

section Few

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Half the trade as a matrix for a few things `X`, if a trade takes `x` to `π x`. -/
noncomputable def halfOf (π : X → X) : Matrix X X ℂ :=
  Matrix.of fun s x => (1 + I) / 2 * (if s = x then 1 else 0) + (1 - I) / 2 *
    (if s = π x then 1 else 0)

omit [Fintype X] in
theorem halfOf_id : halfOf (id : X → X) = 1 := by
  ext s x
  rw [halfOf, Matrix.of_apply, Matrix.one_apply, id_eq]
  split_ifs <;> ring

/-- If a trade `S` of places goes along with `π` on the columns of `J`, then so does half of it. -/
theorem goes_along {N n : ℕ} {σ : Fin n → Fin n} {S : Mat N n} {J : Matrix (Fin n → Fin N) X ℂ}
    {π : X → X} (hS : ∀ k x, (S * J) k x = J (fun m => k (σ m)) x)
    (h : ∀ k x, J (fun m => k (σ m)) x = J k (π x)) :
    (((1 + I) / 2) • (1 : Mat N n) + ((1 - I) / 2) • S) * J = J * halfOf π := by
  ext k x
  have h1 : (J * halfOf π) k x = (1 + I) / 2 * J k x + (1 - I) / 2 * J k (π x) := by
    rw [Matrix.mul_apply]
    simp only [halfOf, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single (π x)]
    · simp only [ite_true]
      ring
    · intro s _ hs
      rw [ite_eq_right hs, mul_zero, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
    · intro s _ hs
      rw [ite_eq_right hs, mul_zero, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  rw [h1, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, hS, h, smul_eq_mul, smul_eq_mul]

omit [Fintype X] [DecidableEq X] in
theorem swapAt_mul_any {N n : ℕ} (i j : Fin n) (J : Matrix (Fin n → Fin N) X ℂ)
    (k : Fin n → Fin N) (x : X) :
    ((swapAt i j : Mat N n) * J) k x = J (fun m => k (Equiv.swap i j m)) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun m => k (Equiv.swap i j m)]
  · simp [swapAt]
  · intro t _ ht
    have h : ¬k = fun m => t (Equiv.swap i j m) := by
      rintro rfl
      exact ht (by simp)
    simp [swapAt, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Few

/-! ## Rows with two levels only -/

section Marks

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-- The row in which the things with the mark are in the second level, and the others in the
first. -/
def rowOf (hN : 2 ≤ N) (f : Fin 4 → Bool) : Fin 4 → Fin N := fun s =>
  if f s then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem rowOf_injective (hN : 2 ≤ N) : Function.Injective (rowOf hN) := by
  intro f g h
  funext s
  have h1 := congrFun h s
  simp only [rowOf] at h1
  cases hf : f s <;> cases hg : g s <;> simp_all

/-- One column for each `x`, with a one at the rows whose marks are in `P x`. -/
noncomputable def columns (hN : 2 ≤ N) (P : X → Finset (Fin 4 → Bool)) :
    Matrix (Fin 4 → Fin N) X ℂ :=
  open scoped Classical in Matrix.of fun k x => if ∃ f ∈ P x, k = rowOf hN f then 1 else 0

omit [Fintype X] [DecidableEq X] in
/-- If a change of places that is its own way back takes the marks in `P x` to those in `P (π x)`,
then it goes along with `π` on the columns. -/
theorem columns_move (hN : 2 ≤ N) {P : X → Finset (Fin 4 → Bool)} {σ : Fin 4 → Fin 4} {π : X → X}
    (hσ : ∀ s, σ (σ s) = s) (h1 : ∀ x, ∀ f ∈ P x, (fun s => f (σ s)) ∈ P (π x))
    (h2 : ∀ x, ∀ f ∈ P (π x), (fun s => f (σ s)) ∈ P x) (k : Fin 4 → Fin N) (x : X) :
    columns hN P (fun m => k (σ m)) x = columns hN P k (π x) := by
  have h3 : (∃ f ∈ P x, (fun m => k (σ m)) = rowOf hN f) ↔ ∃ f ∈ P (π x), k = rowOf hN f := by
    constructor
    · rintro ⟨f, hf, h⟩
      refine ⟨_, h1 x f hf, funext fun s => ?_⟩
      have h4 := congrFun h (σ s)
      simp only [hσ] at h4
      exact h4
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, h2 x f hf, rfl⟩
  simp only [columns, Matrix.of_apply, h3]

/-- If each `x` has a mark of its own, the columns can be taken away on the left. -/
theorem columns_cancel (hN : 2 ≤ N) {P : X → Finset (Fin 4 → Bool)} (f : X → Fin 4 → Bool)
    (hf : ∀ x y, f x ∈ P y ↔ y = x) {M M' : Matrix X X ℂ}
    (h : columns hN P * M = columns hN P * M') : M = M' := by
  have key : ∀ (M : Matrix X X ℂ) x y, (columns hN P * M) (rowOf hN (f x)) y = M x y := by
    intro M x y
    have h1 : ∀ s, columns hN P (rowOf hN (f x)) s = if s = x then 1 else 0 := by
      intro s
      have h2 : (∃ g ∈ P s, rowOf hN (f x) = rowOf hN g) ↔ s = x := by
        rw [← hf]
        constructor
        · rintro ⟨g, hg, h3⟩
          rwa [rowOf_injective hN h3]
        · exact fun h3 => ⟨_, h3, rfl⟩
      simp only [columns, Matrix.of_apply, h2]
    rw [Matrix.mul_apply]
    simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext x y
  rw [← key M, h, key]

end Marks

/-! ## Determinants -/

section Det

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Half the trade of two of a few has the determinant `i`. -/
theorem det_halfOf_swap {i j : X} (hij : i ≠ j) : (halfOf (Equiv.swap i j)).det = I := by
  let u : X → ℂ := fun s => (if s = i then 1 else 0) - if s = j then 1 else 0
  have h1 : halfOf (Equiv.swap i j) =
      1 + replicateCol Unit (-((1 - I) / 2) • u) * replicateRow Unit u := by
    ext s x
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Matrix.one_apply, halfOf, Matrix.of_apply]
    simp only [Pi.smul_apply, smul_eq_mul, u]
    by_cases hx : x = i
    · subst hx
      rw [Equiv.swap_apply_left]
      by_cases hs : s = x
      · subst hs
        simp only [hij, ite_true, ite_false]
        ring
      · simp only [hs, hij, ite_true, ite_false]
        ring
    · by_cases hx' : x = j
      · subst hx'
        rw [Equiv.swap_apply_right]
        by_cases hs : s = x
        · subst hs
          simp only [hx, ite_true, ite_false]
          ring
        · simp only [hs, hx, ite_true, ite_false]
          ring
      · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
        simp only [hx, hx', ite_false]
        ring
  rw [h1, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul]
  have h2 : u ⬝ᵥ u = 2 := by
    have h3 : ∀ s, u s * u s = (if s = i then 1 else 0) + if s = j then 1 else 0 := by
      intro s
      simp only [u]
      by_cases hs : s = i
      · subst hs
        simp [hij]
      · by_cases hs' : s = j
        · simp [hs', hij.symm]
        · simp [hs, hs']
    simp only [dotProduct, h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    norm_num
  rw [h2, smul_eq_mul]
  ring

end Det

/-! ## One of four, and who is with whom -/

/-- The mark is on the one thing `t`. -/
def oneOfFour (t : Fin 4) : Finset (Fin 4 → Bool) := {fun s => decide (s = t)}

/-- The mark is on the first thing and on the thing `x + 1`, or on the two others. -/
def whoWithWhom (x : Fin 3) : Finset (Fin 4 → Bool) :=
  {fun s => decide (s = 0 ∨ s.val = x.val + 1), fun s => !decide (s = 0 ∨ s.val = x.val + 1)}

/-- What a trade of `i` and `j` makes of the three pairings: the one in which they are together
stays, and the two others change places. -/
def rePair (i j : Fin 4) : Equiv.Perm (Fin 3) :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
    Equiv.swap 1 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
    Equiv.swap 0 2
  else
    Equiv.swap 0 1

theorem rePair_there : ∀ i j : Fin 4, i ≠ j → ∀ x, ∀ f ∈ whoWithWhom x,
    (fun s => f (Equiv.swap i j s)) ∈ whoWithWhom (rePair i j x) := by decide

theorem rePair_back : ∀ i j : Fin 4, i ≠ j → ∀ x, ∀ f ∈ whoWithWhom (rePair i j x),
    (fun s => f (Equiv.swap i j s)) ∈ whoWithWhom x := by decide

theorem oneOfFour_there : ∀ i j : Fin 4, i ≠ j → ∀ x, ∀ f ∈ oneOfFour x,
    (fun s => f (Equiv.swap i j s)) ∈ oneOfFour (Equiv.swap i j x) := by decide

theorem oneOfFour_back : ∀ i j : Fin 4, i ≠ j → ∀ x, ∀ f ∈ oneOfFour (Equiv.swap i j x),
    (fun s => f (Equiv.swap i j s)) ∈ oneOfFour x := by decide

theorem det_rePair (i j : Fin 4) : (halfOf (rePair i j)).det = I := by
  rw [rePair]
  split_ifs
  · exact det_halfOf_swap (by decide)
  · exact det_halfOf_swap (by decide)
  · exact det_halfOf_swap (by decide)

/-! ## No product of half trades of two is half the trade of two pairs -/

/-- Half the trade of the first two of four things with the last two. -/
noncomputable def halfOfPairs (N : ℕ) : Mat N 4 :=
  ((1 + I) / 2) • (1 : Mat N 4) + ((1 - I) / 2) • (swapAt 0 2 * swapAt 1 3)

/-- One half trade of two of the four after the other, those at the end of the list first. -/
noncomputable def inRow (N : ℕ) (l : List (Fin 4 × Fin 4)) : Mat N 4 :=
  (l.map fun p => halfAt p.1 p.2).prod

section Product

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

theorem inRow_columns (hN : 2 ≤ N) {P : X → Finset (Fin 4 → Bool)} {π : Fin 4 → Fin 4 → X → X}
    (h1 : ∀ i j, i ≠ j → ∀ x, ∀ f ∈ P x, (fun s => f (Equiv.swap i j s)) ∈ P (π i j x))
    (h2 : ∀ i j, i ≠ j → ∀ x, ∀ f ∈ P (π i j x), (fun s => f (Equiv.swap i j s)) ∈ P x)
    (l : List (Fin 4 × Fin 4)) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    inRow N l * columns hN P = columns hN P * (l.map fun p => halfOf (π p.1 p.2)).prod := by
  induction l with
  | nil => rw [inRow, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Matrix.one_mul,
      Matrix.mul_one]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have h3 : (halfAt p.1 p.2 : Mat N 4) * columns hN P = columns hN P * halfOf (π p.1 p.2) :=
      goes_along (swapAt_mul_any p.1 p.2 _) (columns_move hN (Equiv.swap_apply_self p.1 p.2)
        (h1 _ _ hp) (h2 _ _ hp))
    have h4 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [inRow] at h4 ⊢
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_assoc, h4,
      ← Matrix.mul_assoc, h3, Matrix.mul_assoc]

theorem det_of_row {π : Fin 4 → Fin 4 → X → X} (hπ : ∀ i j, i ≠ j → (halfOf (π i j)).det = I)
    (l : List (Fin 4 × Fin 4)) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    ((l.map fun p => halfOf (π p.1 p.2)).prod).det = I ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.det_mul, hπ _ _ (hl p List.mem_cons_self),
      ih fun q hq => hl q (List.mem_cons_of_mem _ hq), List.length_cons, pow_succ, mul_comm]

/-- **No product of half trades of two is half the trade of two pairs.** There are four things with
two levels at least. Take any row of half trades, each of two different ones of the four, and do one
after the other. This is never half the trade of the first two with the last two. -/
theorem no_product (hN : 2 ≤ N) (l : List (Fin 4 × Fin 4)) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    inRow N l ≠ halfOfPairs N := by
  intro h
  have hS : ∀ {X : Type} [Fintype X] [DecidableEq X] (J : Matrix (Fin 4 → Fin N) X ℂ) k x,
      ((swapAt 0 2 * swapAt 1 3 : Mat N 4) * J) k x =
        J (fun m => k (Equiv.swap 0 2 (Equiv.swap 1 3 m))) x := by
    intro X _ _ J k x
    rw [Matrix.mul_assoc, swapAt_mul_any, swapAt_mul_any]
  have hσ : ∀ s : Fin 4,
      Equiv.swap 0 2 (Equiv.swap 1 3 (Equiv.swap 0 2 (Equiv.swap 1 3 s))) = s := by
    decide
  -- on the pairings half the trade of the two pairs does nothing
  have a1 : halfOfPairs N * columns hN whoWithWhom = columns hN whoWithWhom * halfOf id :=
    goes_along (hS _) (columns_move hN (σ := fun s => Equiv.swap 0 2 (Equiv.swap 1 3 s)) hσ
      (by decide) (by decide))
  have a2 := inRow_columns hN rePair_there rePair_back l hl
  rw [h, a1] at a2
  have a3 := columns_cancel hN (fun x s => decide (s = 0 ∨ s.val = x.val + 1)) (by decide) a2
  have a4 := congrArg Matrix.det a3
  rw [halfOf_id, Matrix.det_one, det_of_row (fun i j _ => det_rePair i j) l hl] at a4
  -- on the rows with one of the four it has the determinant minus one
  have b1 : halfOfPairs N * columns hN oneOfFour = columns hN oneOfFour *
      halfOf fun s : Fin 4 => Equiv.swap 0 2 (Equiv.swap 1 3 s) :=
    goes_along (hS _) (columns_move hN (σ := fun s => Equiv.swap 0 2 (Equiv.swap 1 3 s)) hσ
      (by decide) (by decide))
  have b2 := inRow_columns hN oneOfFour_there oneOfFour_back l hl
  rw [h, b1] at b2
  have b3 := columns_cancel hN (fun x s => decide (s = x)) (by decide) b2
  have b4 := congrArg Matrix.det b3
  have b5 : (halfOf fun s : Fin 4 => Equiv.swap 0 2 (Equiv.swap 1 3 s)) =
      halfOf (Equiv.swap 0 2) * halfOf (Equiv.swap 1 3) := by
    ext s x
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases s <;> fin_cases x <;>
      simp [halfOf, Equiv.swap_apply_def] <;> ring
  rw [b5, Matrix.det_mul, det_halfOf_swap (by decide), det_halfOf_swap (by decide),
    det_of_row (fun i j hij => det_halfOf_swap hij) l hl, ← a4, I_mul_I] at b4
  norm_num at b4

end Product

end Pairs

end HalfATrade
