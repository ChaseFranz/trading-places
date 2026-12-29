import TradingPlaces.Proof.ThingsEverySizeSettled
import TradingPlaces.Proof.ThreeDemandsGroupsTurns

/-!
# Three demands: what steps of single things keep, and the step of pairs does not (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This file is on matrices only. Four things make two pairs: the first two, and the last two.

What is proved here, in plain words:

* `keptBySteps`: what is kept by half trades of any two of the four. The matrix stretches nothing.
  It leaves alone the row in which all four are in the first level. And two numbers are the same:
  its determinant on the rows in which just one of the four is in the second level, and its
  determinant on the three ways of *who is with whom*.
* `inRow_kept`: each row of half trades of two of the four is of this kind. (Each half trade gives
  the factor `i` to both numbers.)
* `isCompact_kept`: the matrices of this kind are a closed and bounded set.
* `half_of_pairs_trade`: what a matrix that is half the trade of the two pairs looks like.

The two determinants are those of `Pairs.no_product`. New is that they are looked at for any matrix,
so that they can be used for limits and means as well. That a half trade of the two pairs is not of
this kind stands in `ThreeDemandsGroupsNoMean.lean`.
-/

namespace HalfATrade

open Matrix Complex AnyNumber Pairs

namespace Three

section Few

variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- The trade of the first two of four things with the last two. -/
def tradeOfPairs (N : ℕ) : Mat N 4 := swapAt 0 2 * swapAt 1 3

/-- What a matrix does on a few rows: `P x` holds the marks of the rows that belong to `x`, and the
mark `f x` belongs to `x` alone. -/
noncomputable def onFew (hN : 2 ≤ N) (P : X → Finset (Fin 4 → Bool)) (f : X → Fin 4 → Bool)
    (U : Mat N 4) : Matrix X X ℂ :=
  Matrix.of fun x y => (U * columns hN P) (rowOf hN (f x)) y

omit [Fintype X] in
theorem columns_at (hN : 2 ≤ N) {P : X → Finset (Fin 4 → Bool)} {f : X → Fin 4 → Bool}
    (hf : ∀ x y, f x ∈ P y ↔ y = x) (x s : X) :
    columns hN P (rowOf hN (f x)) s = if s = x then 1 else 0 := by
  have h2 : (∃ g ∈ P s, rowOf hN (f x) = rowOf hN g) ↔ s = x := by
    rw [← hf]
    constructor
    · rintro ⟨g, hg, h3⟩
      rwa [rowOf_injective hN h3]
    · exact fun h3 => ⟨_, h3, rfl⟩
  simp only [columns, Matrix.of_apply, h2]

/-- If `U` does on the few rows what `M` says, then `M` is what is read off. -/
theorem onFew_of (hN : 2 ≤ N) {P : X → Finset (Fin 4 → Bool)} {f : X → Fin 4 → Bool}
    (hf : ∀ x y, f x ∈ P y ↔ y = x) {U : Mat N 4} {M : Matrix X X ℂ}
    (h : U * columns hN P = columns hN P * M) : onFew hN P f U = M := by
  ext x y
  rw [onFew, Matrix.of_apply, h, Matrix.mul_apply]
  simp only [columns_at hN hf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

omit [Fintype X] [DecidableEq X] in
theorem continuous_onFew (hN : 2 ≤ N) (P : X → Finset (Fin 4 → Bool)) (f : X → Fin 4 → Bool) :
    Continuous (onFew hN P f) :=
  continuous_matrix fun _ _ => (continuous_id.matrix_mul continuous_const).matrix_elem _ _

end Few

/-! ## What is kept -/

section Kept

variable {N : ℕ}

/-- The mark is on `x` alone. -/
def oneMark (x : Fin 4) : Fin 4 → Bool := fun s => decide (s = x)

/-- The mark is on the first thing and on the thing `x + 1`. -/
def pairMark (x : Fin 3) : Fin 4 → Bool := fun s => decide (s = 0 ∨ s.val = x.val + 1)

theorem oneMark_own : ∀ x y, oneMark x ∈ oneOfFour y ↔ y = x := by decide

theorem pairMark_own : ∀ x y, pairMark x ∈ whoWithWhom y ↔ y = x := by decide

/-- The row in which all four things are in the first level. -/
def allFirst (hN : 2 ≤ N) : Fin 4 → Fin N := fun _ => ⟨0, by omega⟩

/-- **What steps of single things keep.** The matrix stretches nothing; it leaves alone the row in
which all four things are in the first level; and its determinant on the rows with just one of the
four in the second level is that on the three ways of who is with whom. -/
def keptBySteps (hN : 2 ≤ N) : Set (Mat N 4) :=
  {U | Uᴴ * U = 1 ∧ (∀ k, U k (allFirst hN) = (1 : Mat N 4) k (allFirst hN)) ∧
    (onFew hN oneOfFour oneMark U).det = (onFew hN whoWithWhom pairMark U).det}

/-- **Each row of half trades of two of the four is of this kind.** -/
theorem inRow_kept (hN : 2 ≤ N) (l : List (Fin 4 × Fin 4)) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    inRow N l ∈ keptBySteps hN := by
  refine ⟨?_, ?_, ?_⟩
  · induction l with
    | nil => simp [inRow]
    | cons p l ih =>
      have h1 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have h2 : inRow N (p :: l) = halfAt p.1 p.2 * inRow N l := by
        rw [inRow, List.map_cons, List.prod_cons, inRow]
      rw [h2, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (halfAt p.1 p.2),
        halfAt_unitary', Matrix.one_mul, h1]
  · clear hl
    induction l with
    | nil => exact fun k => rfl
    | cons p l ih =>
      intro k
      have h3 : (1 : Mat N 4) (fun m => k (Equiv.swap p.1 p.2 m)) (allFirst hN) =
          (1 : Mat N 4) k (allFirst hN) := by
        have h4 : ((fun m => k (Equiv.swap p.1 p.2 m)) = allFirst hN) ↔ k = allFirst hN := by
          constructor
          · intro h
            funext m
            simpa [allFirst] using congrFun h (Equiv.swap p.1 p.2 m)
          · rintro rfl
            rfl
        simp only [Matrix.one_apply, h4]
      rw [inRow, List.map_cons, List.prod_cons, halfAt, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        swapAt_mul]
      change _ • inRow N l k (allFirst hN) + _ • inRow N l _ (allFirst hN) = _
      rw [ih, ih, h3, smul_eq_mul, smul_eq_mul]
      ring
  · rw [onFew_of hN oneMark_own (inRow_columns hN oneOfFour_there oneOfFour_back l hl),
      onFew_of hN pairMark_own (inRow_columns hN rePair_there rePair_back l hl),
      det_of_row (fun i j hij => det_halfOf_swap hij) l hl,
      det_of_row (fun i j _ => det_rePair i j) l hl]

/-- **The matrices of this kind are a closed and bounded set.** -/
theorem isCompact_kept (hN : 2 ≤ N) : IsCompact (keptBySteps hN) := by
  have hb : IsCompact (Set.pi Set.univ fun _ : Fin 4 → Fin N => Set.pi Set.univ
      fun _ : Fin 4 → Fin N => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hb.of_isClosed_subset ?_ ?_
  · have h : keptBySteps hN = {U | Uᴴ * U = 1} ∩
        ((⋂ k, {U | U k (allFirst hN) = (1 : Mat N 4) k (allFirst hN)}) ∩
          {U | (onFew hN oneOfFour oneMark U).det = (onFew hN whoWithWhom pairMark U).det}) := by
      ext U
      simp [keptBySteps]
    rw [h]
    refine (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const).inter ((isClosed_iInter fun k => ?_).inter ?_)
    · exact isClosed_eq (continuous_id.matrix_elem _ _) continuous_const
    · exact isClosed_eq (continuous_onFew hN _ _).matrix_det (continuous_onFew hN _ _).matrix_det
  · intro U hU k _ l _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff'.mpr hU.1) k l

end Kept

/-! ## The step of two pairs does not keep it -/

section NoTurn

variable {N : ℕ}

/-- Where the trade of the two pairs takes the places. -/
def pairsPlaces (s : Fin 4) : Fin 4 := Equiv.swap 0 2 (Equiv.swap 1 3 s)

theorem pairsPlaces_twice : ∀ s, pairsPlaces (pairsPlaces s) = s := by decide

theorem trade_mul_any {X : Type*} (J : Matrix (Fin 4 → Fin N) X ℂ) (k : Fin 4 → Fin N) (x : X) :
    (tradeOfPairs N * J) k x = J (fun m => k (pairsPlaces m)) x := by
  rw [tradeOfPairs, Matrix.mul_assoc, swapAt_mul_any, swapAt_mul_any]
  rfl

theorem trade_apply (k l : Fin 4 → Fin N) :
    tradeOfPairs N k l = (1 : Mat N 4) (fun m => k (pairsPlaces m)) l := by
  rw [← trade_mul_any (1 : Mat N 4), Matrix.mul_one]

theorem trade_twice (N : ℕ) : tradeOfPairs N * tradeOfPairs N = 1 := by
  ext k l
  have h : (fun m => k (pairsPlaces (pairsPlaces m))) = k := funext fun m => by
    rw [pairsPlaces_twice]
  rw [trade_mul_any, trade_apply]
  change (1 : Mat N 4) (fun m => k (pairsPlaces (pairsPlaces m))) l = _
  rw [h]

theorem trade_conj (N : ℕ) : (tradeOfPairs N)ᴴ = tradeOfPairs N := by
  ext k l
  have h : (fun m => l (pairsPlaces m)) = k ↔ (fun m => k (pairsPlaces m)) = l := by
    constructor <;> (rintro rfl; simp only [pairsPlaces_twice])
  rw [Matrix.conjTranspose_apply, trade_apply, trade_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [h, apply_ite star, star_one, star_zero]

theorem trade_unitary (N : ℕ) : (tradeOfPairs N)ᴴ * tradeOfPairs N = 1 := by
  rw [trade_conj, trade_twice]

theorem trade_first (hN : 2 ≤ N) (k : Fin 4 → Fin N) :
    tradeOfPairs N k (allFirst hN) = (1 : Mat N 4) k (allFirst hN) := by
  have h : (fun m => k (pairsPlaces m)) = allFirst hN ↔ k = allFirst hN := by
    constructor
    · intro h
      funext m
      simpa [allFirst, pairsPlaces_twice] using congrFun h (pairsPlaces m)
    · rintro rfl
      rfl
  rw [trade_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [h]

/-- **A half of the trade of two pairs, in one of two ways.** Conditions: `A` done twice is the
trade of the two pairs; `A` takes the row in which all are in the first level to itself; and what
the trade leaves alone, a turn by `A` leaves alone, too. Then there is a number `w` with the square
`-1` such that `A` is the half of one and trade with this `w` in the place of `i`. -/
theorem half_of_pairs_trade (hN : 2 ≤ N) {A : Mat N 4} (h2 : A * A = tradeOfPairs N)
    (hz : ∀ k, A k (allFirst hN) = (1 : Mat N 4) k (allFirst hN))
    (h3 : ∀ X, tradeOfPairs N * X * tradeOfPairs N = X → A * X * Aᴴ = X) :
    ∃ w : ℂ, w * w = -1 ∧
      A = ((1 + w) / 2) • (1 : Mat N 4) + ((1 - w) / 2) • tradeOfPairs N := by
  set S := tradeOfPairs N with hS
  have hSS : S * S = 1 := trade_twice N
  have hSc : Sᴴ = S := trade_conj N
  -- what is even is left as it is
  have h4 : A * (1 + S) = 1 + S := by
    ext p k
    let Z : Mat N 4 := Matrix.single k (allFirst hN) 1
    have a1 : Z * S = Z := by
      have h := single_mul_kept (trade_first hN) k
      rwa [trade_conj] at h
    have a2 : S * ((1 + S) * Z) * S = (1 + S) * Z := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, a1, ← Matrix.mul_assoc, Matrix.mul_add, hSS,
        Matrix.mul_one, add_comm]
    have a3 := h3 _ a2
    rw [Matrix.mul_assoc, Matrix.mul_assoc, single_mul_kept hz, ← Matrix.mul_assoc] at a3
    have a4 := congrFun (congrFun a3 p) (allFirst hN)
    rwa [Matrix.mul_single_apply_same, Matrix.mul_single_apply_same, mul_one, mul_one] at a4
  -- what is odd is multiplied by one number
  let D : Mat N 4 := 1 - S
  have hDc : Dᴴ = D := by
    change (1 - S)ᴴ = 1 - S
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSc]
  have hSD : S * D = -D := by
    change S * (1 - S) = -(1 - S)
    rw [Matrix.mul_sub, hSS, Matrix.mul_one, neg_sub]
  have hDS : D * S = -D := by
    change (1 - S) * S = -(1 - S)
    rw [Matrix.sub_mul, hSS, Matrix.one_mul, neg_sub]
  have h5 : ∀ k p l q, (A * D) k p * star ((A * D) l q) = D k p * star (D l q) := by
    intro k p l q
    have a1 : S * (D * Matrix.single p q 1 * D) * S = D * Matrix.single p q 1 * D := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc _ D S, hDS, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hSD, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have a2 := h3 _ a1
    have a3 : A * (D * Matrix.single p q 1 * D) * Aᴴ =
        (A * D) * Matrix.single p q 1 * (A * D)ᴴ := by
      rw [Matrix.conjTranspose_mul, hDc]
      simp only [Matrix.mul_assoc]
    have a4 : D * Matrix.single p q 1 * D = D * Matrix.single p q 1 * Dᴴ := by rw [hDc]
    rw [a3, a4, EverySize.turn_single, EverySize.turn_single] at a2
    exact congrFun (congrFun a2 k) l
  let e : Fin 4 → Fin N := rowOf hN (oneMark 0)
  have hD1 : D e e = 1 := by
    have a1 : (fun m => e (pairsPlaces m)) ≠ e := by
      have a2 : (fun m => e (pairsPlaces m)) = rowOf hN fun s => oneMark 0 (pairsPlaces s) := rfl
      rw [a2]
      exact fun h => absurd (rowOf_injective hN h) (by decide)
    change (1 : Mat N 4) e e - S e e = 1
    rw [hS, trade_apply, Matrix.one_apply_eq, Matrix.one_apply_ne a1, sub_zero]
  let w : ℂ := (A * D) e e
  have hw1 : w * star w = 1 := by
    have a1 := h5 e e e e
    rwa [hD1, star_one, mul_one] at a1
  have h6 : A * D = w • D := by
    ext k p
    have a1 := h5 k p e e
    rw [hD1, star_one, mul_one] at a1
    rw [Matrix.smul_apply, smul_eq_mul, ← a1]
    change (A * D) k p = w * ((A * D) k p * star w)
    calc (A * D) k p = (A * D) k p * (w * star w) := by rw [hw1, mul_one]
      _ = _ := by ring
  have hw2 : w * w = -1 := by
    have a1 : (w * w) • D = -D := by
      rw [← hSD, ← h2, Matrix.mul_assoc, h6, Matrix.mul_smul, h6, smul_smul]
    have a2 := congrFun (congrFun a1 e) e
    rwa [Matrix.smul_apply, Matrix.neg_apply, hD1, smul_eq_mul, mul_one] at a2
  refine ⟨w, hw2, ?_⟩
  have h7 : (2 : ℂ) • A = (1 + S) + w • D := by
    rw [← h4, ← h6, ← Matrix.mul_add]
    change (2 : ℂ) • A = A * (1 + S + (1 - S))
    rw [show (1 : Mat N 4) + S + (1 - S) = (2 : ℂ) • 1 by module, Matrix.mul_smul, Matrix.mul_one]
  have h8 : A = (1 / 2 : ℂ) • ((2 : ℂ) • A) := by
    rw [smul_smul]
    norm_num
  rw [h8, h7]
  change (1 / 2 : ℂ) • (1 + S + w • (1 - S)) = _
  module

end NoTurn

end Three

end HalfATrade
