import TradingPlaces.Proof.AnyNumberAlgebraPlaces
import TradingPlaces.Proof.AnyNumberAlgebraKept

/-!
# Any number of things, the exact algebra: one hand and half the trade (part 4)

*What is proved here.* `Moves.all_rows`. Let `K` be a set of matrices of `n` things. If what is done
to one thing alone by adding a multiple of one row to another leads from `K` to `K`, at each place,
and if half the trade of any two does, then so does every matrix that adds a multiple of one row to
another among all the rows of answers of the `n` things. Nothing else is asked of `K`, and the
number of things is one and the same.

*The way.* Two places first. Let `b` and `b'` be one and the same matrix `E` with a single entry off
the diagonal, at the one place and at the other. Half the trade turns `b` into `Z = (b + b')/2 + i
(b - b') S/2`, and `b Z - Z b = - i b b'`. So `E` at both places at once is reached. The matrices
`B` for which `E` at the one place and `B` at the other is reached are a space that is kept by row
operations: so they are all matrices. Then one place after the other is brought in, in the same way:
`X Y - Y X` with `X` at the places so far and `Y` at two places.
-/

namespace HalfATrade.AnyNumber.Algebra

open Matrix Complex

variable {N n : ℕ}

/-- **What can be done to `n` things** as far as this part needs it: row operations by one hand at
each place, and half the trade of any two. -/
structure Moves (K : Set (Mat N n)) : Prop where
  hand : ∀ (i : Fin n) (a b : Fin N), a ≠ b → ∀ s : ℂ, Keeps K (atPlace i (transvection a b s))
  half : ∀ i j : Fin n, i ≠ j → Keeps K (halfAt i j)

/-! ## Half the trade -/

theorem halfAt_conj (i j : Fin n) : (halfAt i j : Mat N n)ᴴ =
    ((1 - I) / 2) • (1 : Mat N n) + ((1 + I) / 2) • swapAt i j := by
  have e1 : star ((1 + I) / 2 : ℂ) = (1 - I) / 2 := by
    simp [sub_eq_add_neg]
  have e2 : star ((1 - I) / 2 : ℂ) = (1 + I) / 2 := by
    simp
  rw [halfAt, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    swapAt_conj, e1, e2]

/-- Two half trades are the trade. -/
theorem halfAt_mul_halfAt (i j : Fin n) : (halfAt i j : Mat N n) * halfAt i j = swapAt i j := by
  simp only [halfAt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, swapAt_mul_swapAt]
  have h1 : (1 + I) / 2 * ((1 + I) / 2) + (1 - I) / 2 * ((1 - I) / 2) = (0 : ℂ) := by
    linear_combination (1 / 2 : ℂ) * I_mul_I
  have h2 : (1 + I) / 2 * ((1 - I) / 2) + (1 - I) / 2 * ((1 + I) / 2) = (1 : ℂ) := by
    linear_combination (-1 / 2 : ℂ) * I_mul_I
  trans ((1 + I) / 2 * ((1 + I) / 2) + (1 - I) / 2 * ((1 - I) / 2) : ℂ) • (1 : Mat N n) +
    ((1 + I) / 2 * ((1 - I) / 2) + (1 - I) / 2 * ((1 + I) / 2) : ℂ) • (swapAt i j : Mat N n)
  · module
  · rw [h1, h2, zero_smul, one_smul, zero_add]

theorem halfAt_conj_eq (i j : Fin n) :
    (halfAt i j : Mat N n)ᴴ = halfAt i j * halfAt i j * halfAt i j := by
  rw [halfAt_mul_halfAt, halfAt_conj, halfAt, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, swapAt_mul_swapAt, add_comm]

theorem halfAt_mul_conj (i j : Fin n) : (halfAt i j : Mat N n) * (halfAt i j)ᴴ = 1 := by
  rw [halfAt_conj_eq, halfAt_mul_halfAt, ← halfAt_mul_halfAt, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc, halfAt_mul_halfAt, swapAt_mul_swapAt]

theorem conj_mul_halfAt (i j : Fin n) : (halfAt i j : Mat N n)ᴴ * halfAt i j = 1 := by
  rw [halfAt_conj_eq, Matrix.mul_assoc, halfAt_mul_halfAt, swapAt_mul_swapAt]

theorem Moves.trade {K : Set (Mat N n)} (h : Moves K) {i j : Fin n} (hij : i ≠ j) :
    Keeps K (swapAt i j) := by
  rw [← halfAt_mul_halfAt]
  exact (h.half i j hij).mul (h.half i j hij)

theorem Moves.back {K : Set (Mat N n)} (h : Moves K) {i j : Fin n} (hij : i ≠ j) :
    Keeps K (halfAt i j)ᴴ := by
  rw [halfAt_conj_eq]
  exact ((h.half i j hij).mul (h.half i j hij)).mul (h.half i j hij)

/-! ## One hand -/

theorem hand_eq (i : Fin n) (a b : Fin N) (z : ℂ) :
    (atPlace i (transvection a b z) : Mat N n) = 1 + z • atPlace i (Matrix.single a b 1) := by
  have e : transvection a b z = 1 + z • Matrix.single a b (1 : ℂ) := by simp [transvection]
  rw [e, atPlace_add, atPlace_one, atPlace_smul]

theorem Moves.one {K : Set (Mat N n)} (h : Moves K) (i : Fin n) {a b : Fin N} (hab : a ≠ b) :
    AnyMuch K (atPlace i (Matrix.single a b 1)) := by
  intro z
  rw [← hand_eq]
  exact h.hand i a b hab z

/-- Two different places do not matter to one another. -/
theorem two_places {i j : Fin n} (hij : i ≠ j) (B C : Matrix (Fin N) (Fin N) ℂ) :
    (atPlace i B : Mat N n) * atPlace j C =
      each (Function.update (Function.update (fun _ => 1) j C) i B) := by
  rw [atPlace_eq, atPlace_eq, each_mul]
  congr 1
  funext m
  by_cases hi : m = i
  · subst hi; simp [hij]
  · by_cases hj : m = j
    · subst hj; simp [hi]
    · simp [hi, hj]

theorem two_places' {i j : Fin n} (hij : i ≠ j) (B C : Matrix (Fin N) (Fin N) ℂ) :
    (atPlace j C : Mat N n) * atPlace i B = atPlace i B * atPlace j C := by
  rw [two_places hij, two_places hij.symm, Function.update_comm hij]

/-- If only equal letters at `i` and `j` come up, the trade changes nothing. -/
theorem mul_swapAt_same {X : Mat N n} {i j : Fin n} (h : ∀ k l, X k l ≠ 0 → l i = l j) :
    X * swapAt i j = X := by
  ext k l
  rw [mul_swapAt_apply]
  by_cases hl : l i = l j
  · congr 1
    funext m
    by_cases hi : m = i
    · subst hi; rw [Equiv.swap_apply_left, hl]
    · by_cases hj : m = j
      · subst hj; rw [Equiv.swap_apply_right, hl]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  · have h1 : X k l = 0 := by
      by_contra h0; exact hl (h k l h0)
    have h2 : X k (fun m => l (Equiv.swap i j m)) = 0 := by
      by_contra h0
      have := h k _ h0
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
      exact hl this.symm
    rw [h1, h2]

/-! ## Two places -/

variable {K : Set (Mat N n)}

/-- What half the trade makes of `b` at the one place, met with `b` once more: on both sides a
multiple of `b` at both places. -/
theorem met_with_half {b b' S : Mat N n} (hb : b * b = 0) (hb' : b' * b' = 0) (hc : b' * b = b * b')
    (h1 : S * b = b' * S) (h2 : b * b' * S = b * b') :
    b * ((1 / 2 : ℂ) • (b + b') + (I / 2) • ((b - b') * S)) = ((1 - I) / 2) • (b * b') ∧
      ((1 / 2 : ℂ) • (b + b') + (I / 2) • ((b - b') * S)) * b = ((1 + I) / 2) • (b * b') := by
  constructor
  · have e : b * ((b - b') * S) = -(b * b') := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, hb, zero_sub, Matrix.neg_mul, h2]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, hb, zero_add, e]
    module
  · have e : (b - b') * S * b = b * b' := by
      rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.sub_mul, hb', sub_zero, h2]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, hb, zero_add, hc, e]
    module

/-- Half the trade turns what is done at one place. -/
theorem half_turns (i j : Fin n) (A : Matrix (Fin N) (Fin N) ℂ) :
    (halfAt i j : Mat N n) * atPlace i A * (halfAt i j)ᴴ =
      (1 / 2 : ℂ) • (atPlace i A + atPlace j A) + (I / 2) •
        ((atPlace i A - atPlace j A) * swapAt i j) := by
  have h1 := swapAt_mul_atPlace (N := N) i j A
  have h2 : (atPlace j A : Mat N n) * swapAt i j * swapAt i j = atPlace j A := by
    rw [Matrix.mul_assoc, swapAt_mul_swapAt, Matrix.mul_one]
  rw [halfAt_conj, halfAt]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, h1, h2, Matrix.sub_mul]
  have e1 : (1 + I) / 2 * ((1 - I) / 2) = (1 / 2 : ℂ) := by
    linear_combination (-1 / 4 : ℂ) * I_mul_I
  have e2 : (1 + I) / 2 * ((1 + I) / 2) = (I / 2 : ℂ) := by linear_combination (1 / 4 : ℂ) * I_mul_I
  have e3 : (1 - I) / 2 * ((1 - I) / 2) = (-(I / 2) : ℂ) := by
    linear_combination (1 / 4 : ℂ) * I_mul_I
  trans ((1 + I) / 2 * ((1 - I) / 2) : ℂ) • (atPlace i A : Mat N n) +
    ((1 + I) / 2 * ((1 - I) / 2) : ℂ) • (atPlace j A : Mat N n) +
    ((1 + I) / 2 * ((1 + I) / 2) : ℂ) • ((atPlace i A : Mat N n) * swapAt i j) +
    ((1 - I) / 2 * ((1 - I) / 2) : ℂ) • ((atPlace j A : Mat N n) * swapAt i j)
  · module
  · rw [e1, e2, e3]
    module

/-- What is done at a place with the matrix nought is nought. -/
theorem atPlace_zero (i : Fin n) : (atPlace i 0 : Mat N n) = 0 := by
  rw [atPlace_eq]
  exact each_zero i (by simp)

/-- A matrix with a single entry off the diagonal, at one place, has the square nought. -/
theorem one_square (i : Fin n) {a b : Fin N} (hab : a ≠ b) :
    (atPlace i (Matrix.single a b 1) : Mat N n) * atPlace i (Matrix.single a b 1) = 0 := by
  rw [atPlace_mul, single_mul_single_of_ne _ _ _ _ hab.symm _, atPlace_zero]

/-- What half the trade makes of one matrix with a single entry off the diagonal, at one place, met
with it once more: on both sides a multiple of the same at both places. -/
theorem met_two {i j : Fin n} (hij : i ≠ j) {a b : Fin N} (hab : a ≠ b) :
    (atPlace i (Matrix.single a b 1) : Mat N n) *
        (halfAt i j * atPlace i (Matrix.single a b 1) * (halfAt i j)ᴴ) =
      ((1 - I) / 2) • (atPlace i (Matrix.single a b 1) * atPlace j (Matrix.single a b 1)) ∧
    (halfAt i j * atPlace i (Matrix.single a b 1) * (halfAt i j)ᴴ : Mat N n) *
        atPlace i (Matrix.single a b 1) =
      ((1 + I) / 2) • (atPlace i (Matrix.single a b 1) * atPlace j (Matrix.single a b 1)) := by
  have hc := two_places' (n := n) hij (Matrix.single a b (1 : ℂ)) (Matrix.single a b 1)
  have hs : (atPlace i (Matrix.single a b 1) : Mat N n) * atPlace j (Matrix.single a b 1) *
      swapAt i j = atPlace i (Matrix.single a b 1) * atPlace j (Matrix.single a b 1) := by
    refine mul_swapAt_same fun k l hkl => ?_
    rw [two_places hij, each_apply] at hkl
    have hk := Finset.prod_ne_zero_iff.mp hkl
    have hi : b = l i := by
      have := hk i (Finset.mem_univ i)
      rw [Function.update_self] at this
      by_contra hne
      exact this (Matrix.single_apply_of_ne _ _ _ _ _ fun e => hne e.2)
    have hj : b = l j := by
      have := hk j (Finset.mem_univ j)
      rw [Function.update_of_ne hij.symm, Function.update_self] at this
      by_contra hne
      exact this (Matrix.single_apply_of_ne _ _ _ _ _ fun e => hne e.2)
    rw [← hi, ← hj]
  rw [half_turns]
  exact met_with_half (one_square i hab) (one_square j hab) hc (swapAt_mul_atPlace i j _) hs

/-- `i` times the difference of the two numbers in `met_two` is one. -/
theorem met_number : I * ((1 - I) / 2 - (1 + I) / 2) = (1 : ℂ) := by
  linear_combination (-1 : ℂ) * I_mul_I

/-- **Two at once.** One and the same matrix with a single entry off the diagonal, at both places.
-/
theorem Moves.two (h : Moves K) {i j : Fin n} (hij : i ≠ j) {a b : Fin N} (hab : a ≠ b) :
    AnyMuch K (atPlace i (Matrix.single a b 1) * atPlace j (Matrix.single a b 1)) := by
  have hb := one_square (n := n) i hab
  have hb' := one_square (n := n) j hab
  have hc := two_places' (n := n) hij (Matrix.single a b (1 : ℂ)) (Matrix.single a b 1)
  obtain ⟨m1, m2⟩ := met_two (n := n) hij hab
  have hZ := (h.one i hab).turn (h.half i j hij) (h.back hij) (halfAt_mul_conj i j)
  have hZZ : (halfAt i j * atPlace i (Matrix.single a b 1) * (halfAt i j)ᴴ : Mat N n) *
      (halfAt i j * atPlace i (Matrix.single a b 1) * (halfAt i j)ᴴ) = 0 := by
    have e : (halfAt i j * atPlace i (Matrix.single a b 1) * (halfAt i j)ᴴ : Mat N n) *
        (halfAt i j * atPlace i (Matrix.single a b 1) * (halfAt i j)ᴴ) =
        halfAt i j * (atPlace i (Matrix.single a b 1) * ((halfAt i j)ᴴ * halfAt i j) *
          atPlace i (Matrix.single a b 1)) * (halfAt i j)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e, conj_mul_halfAt, Matrix.mul_one, hb, Matrix.mul_zero, Matrix.zero_mul]
  have key := (h.one i hab).bracket hZ hb hZZ
    (by rw [m1, Matrix.smul_mul, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hb, Matrix.zero_mul,
      smul_zero])
    (by rw [m2, Matrix.smul_mul, ← hc, Matrix.mul_assoc, m1, Matrix.mul_smul, ← hc,
      ← Matrix.mul_assoc, hb', Matrix.zero_mul, smul_zero, smul_zero])
  rw [m1, m2] at key
  have k2 := key.smul I
  convert k2 using 1
  rw [← sub_smul, smul_smul, met_number, one_smul]

/-! ## One place after the other -/

/-- **The rest of a row left as it is.** Something with the square nought stands at the place `k`.
If the matrix one can stand at the place `i`, and one matrix with a single entry off the diagonal,
then every matrix can. -/
theorem Moves.any_there (h : Moves K) (A : Fin n → Matrix (Fin N) (Fin N) ℂ) {i k : Fin n}
    (hik : i ≠ k) (hk : A k * A k = 0) (h1 : AnyMuch K (each (Function.update A i 1))) {a b : Fin N}
    (hab : a ≠ b) (hE : AnyMuch K (each (Function.update A i (Matrix.single a b 1))))
    (B : Matrix (Fin N) (Fin N) ℂ) : AnyMuch K (each (Function.update A i B)) := by
  have hzero : ∀ B C, (each (Function.update A i B) * each (Function.update A i C) : Mat N n) =
      0 := by
    intro B C
    rw [each_mul]
    refine each_zero k ?_
    rw [Function.update_of_ne hik.symm, Function.update_of_ne hik.symm, hk]
  let S : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) :=
    { carrier := {B | AnyMuch K (each (Function.update A i B))}
      add_mem' := by
        intro B C hB hC
        rw [Set.mem_ofPred_eq, each_update_add]
        exact AnyMuch.add hB hC (hzero B C)
      zero_mem' := by
        rw [Set.mem_ofPred_eq, each_zero i (by simp)]
        exact AnyMuch.zero
      smul_mem' := by
        intro c B hB
        rw [Set.mem_ofPred_eq, each_update_smul]
        exact AnyMuch.smul hB c }
  refine all_in_space S h1 ?_ hab hE B
  intro C hC c d hcd w
  have ht : (atPlace i (transvection c d w) : Mat N n) * atPlace i (transvection c d (-w)) = 1 := by
    rw [atPlace_mul, transvection_mul_transvection_same _ _ hcd, add_neg_cancel, transvection_zero,
      atPlace_one]
  have := AnyMuch.turn hC (h.hand i c d hcd w) (h.hand i c d hcd (-w)) ht
  rw [atPlace_each_atPlace] at this
  exact this

/-- A matrix with a single entry off the diagonal at one place, and any matrix at another. -/
theorem Moves.one_and_any (h : Moves K) {i j : Fin n} (hij : i ≠ j) {a b : Fin N} (hab : a ≠ b)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    AnyMuch K (each (Function.update (Function.update (fun _ => 1) j C)
      i (Matrix.single a b 1))) := by
  rw [Function.update_comm hij.symm]
  refine h.any_there _ hij.symm (k := i) ?_ ?_ hab ?_ C
  · rw [Function.update_self]
    exact single_mul_single_of_ne _ _ _ _ hab.symm _
  · rw [Function.update_comm hij]
    have e : Function.update (fun _ : Fin n => (1 : Matrix (Fin N) (Fin N) ℂ)) j 1 =
        fun _ => 1 := by
      simp
    rw [e, ← atPlace_eq]
    exact h.one i hab
  · rw [← Function.update_comm hij.symm, ← two_places hij]
    exact h.two hij hab

/-- **A matrix with a single entry off the diagonal at one place, and any matrices at the others.**
-/
theorem Moves.one_and_others (h : Moves K) (j : Fin n) {a b : Fin N} (hab : a ≠ b)
    (S : Finset (Fin n)) :
    ∀ A : Fin n → Matrix (Fin N) (Fin N) ℂ, (∀ i, i ∉ S → i ≠ j → A i = 1) →
      A j = Matrix.single a b 1 → AnyMuch K (each A) := by
  have hE : Matrix.single a b (1 : ℂ) * Matrix.single a b 1 = 0 :=
    single_mul_single_of_ne _ _ _ _ hab.symm _
  induction S using Finset.induction_on with
  | empty =>
    intro A h1 hj
    have e : A = Function.update (fun _ => 1) j (Matrix.single a b 1) := by
      funext i
      by_cases hi : i = j
      · subst hi; rw [Function.update_self, hj]
      · rw [Function.update_of_ne hi, h1 i (by simp) hi]
    rw [e, ← atPlace_eq]
    exact h.one j hab
  | insert i S _ ih =>
    intro A h1 hj
    by_cases hij : i = j
    · subst hij
      exact ih A (fun k hk hki => h1 k (by simp [hk, hki]) hki) hj
    · -- the matrix one at the place `i`
      have k1 : AnyMuch K (each (Function.update A i 1)) := by
        refine ih _ (fun k hk hkj => ?_) (by rw [Function.update_of_ne (Ne.symm hij), hj])
        by_cases hki : k = i
        · subst hki; rw [Function.update_self]
        · rw [Function.update_of_ne hki]
          exact h1 k (by simp [hk, hki]) hkj
      -- one matrix with a single entry off the diagonal at the place `i`
      have k2 : AnyMuch K (each (Function.update A i (Matrix.single a b 1))) := by
        have hY := h.one_and_any hij hab (Matrix.single b b 1)
        have exy : (each (Function.update A i 1) : Mat N n) *
            each (Function.update (Function.update (fun _ => 1) j (Matrix.single b b 1)) i
              (Matrix.single a b 1)) = each (Function.update A i (Matrix.single a b 1)) := by
          rw [each_mul]
          congr 1
          funext m
          by_cases hm : m = i
          · subst hm; simp
          · by_cases hm' : m = j
            · subst hm'; simp [hm, hj]
            · simp [hm, hm']
        have eyx : (each (Function.update (Function.update (fun _ => 1) j (Matrix.single b b 1)) i
              (Matrix.single a b 1)) : Mat N n) * each (Function.update A i 1) = 0 := by
          rw [each_mul]
          refine each_zero j ?_
          rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hij),
            Function.update_self, hj]
          exact single_mul_single_of_ne _ _ _ _ hab.symm _
        have exx : (each (Function.update A i 1) : Mat N n) * each (Function.update A i 1) = 0 := by
          rw [each_mul]
          refine each_zero j ?_
          rw [Function.update_of_ne (Ne.symm hij), hj, hE]
        have eyy : (each (Function.update (Function.update (fun _ => 1) j (Matrix.single b b 1)) i
              (Matrix.single a b 1)) : Mat N n) *
            each (Function.update (Function.update (fun _ => 1) j (Matrix.single b b 1)) i
              (Matrix.single a b 1)) = 0 := by
          rw [each_mul]
          refine each_zero i ?_
          rw [Function.update_self, hE]
        have k3 := k1.bracket hY exx eyy (by rw [Matrix.mul_assoc, eyx, Matrix.mul_zero])
          (by rw [eyx, Matrix.zero_mul])
        rwa [eyx, sub_zero, exy] at k3
      have k4 := h.any_there A hij (by rw [hj, hE]) k1 hab k2 (A i)
      rwa [Function.update_eq_self] at k4

/-- **All row operations.** If row operations by one hand, at each place, and half the trade of any
two lead from `K` to `K`, then so does each matrix that adds a multiple of one row to another, among
all the rows of answers of the `n` things. -/
theorem Moves.all_rows (h : Moves K) {p q : Fin n → Fin N} (hpq : p ≠ q) :
    AnyMuch K (Matrix.single p q 1) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hpq
  rw [single_eq_each]
  exact h.one_and_others j hj Finset.univ _ (fun i hi => absurd (Finset.mem_univ i) hi) rfl

end HalfATrade.AnyNumber.Algebra
