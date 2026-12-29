import TradingPlaces.Proof.AnyNumberJoint

/-!
# Any number of things, the exact algebra: a matrix of its own at each place (part 4)

*What is proved here.* For a row `A` of matrices, one for each place, `each A` does `A i` to the
thing at `i`, for all `i` at once. Such matrices are multiplied place by place; `each A` is linear
in the matrix at each one place; what is done at one place only (`atPlace`) and the matrices with a
single entry are of this kind; and the trade of two places trades the two matrices.

*The way.* Entry by entry. A product of sums is a sum of products.
-/

namespace HalfATrade.AnyNumber.Algebra

open Matrix Complex

variable {N n : ℕ}

/-- **Each place has a matrix of its own:** `A i` is done to the thing at `i`, for all `i`. -/
def each (A : Fin n → Matrix (Fin N) (Fin N) ℂ) : Mat N n :=
  Matrix.of fun k l => ∏ i, A i (k i) (l i)

theorem each_apply (A : Fin n → Matrix (Fin N) (Fin N) ℂ) (k l : Fin n → Fin N) :
    each A k l = ∏ i, A i (k i) (l i) := rfl

/-- One after the other is place by place. -/
theorem each_mul (A B : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    each A * each B = each (fun i => A i * B i) := by
  ext k l
  rw [Matrix.mul_apply, each_apply]
  simp only [Matrix.mul_apply, each_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.prod_mul_distrib.symm

theorem each_one : each (fun _ : Fin n => (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
  ext k l
  rw [each_apply]
  by_cases h : k = l
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- If one of the matrices is nought, nothing is left. -/
theorem each_zero {A : Fin n → Matrix (Fin N) (Fin N) ℂ} (i : Fin n) (h : A i = 0) :
    each A = 0 := by
  ext k l
  rw [each_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; rfl)

theorem each_update_apply (A : Fin n → Matrix (Fin N) (Fin N) ℂ) (i : Fin n)
    (B : Matrix (Fin N) (Fin N) ℂ) (k l : Fin n → Fin N) :
    each (Function.update A i B) k l =
      B (k i) (l i) * ∏ j ∈ Finset.univ.erase i, A j (k j) (l j) := by
  rw [each_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem each_update_add (A : Fin n → Matrix (Fin N) (Fin N) ℂ) (i : Fin n)
    (B C : Matrix (Fin N) (Fin N) ℂ) :
    each (Function.update A i (B + C)) =
      each (Function.update A i B) + each (Function.update A i C) := by
  ext k l
  simp only [Matrix.add_apply, each_update_apply]
  ring

theorem each_update_smul (A : Fin n → Matrix (Fin N) (Fin N) ℂ) (i : Fin n) (c : ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) :
    each (Function.update A i (c • B)) = c • each (Function.update A i B) := by
  ext k l
  simp only [Matrix.smul_apply, each_update_apply, smul_eq_mul]
  ring

/-- What is done at one place only. -/
theorem atPlace_eq (i : Fin n) (A : Matrix (Fin N) (Fin N) ℂ) :
    atPlace i A = each (Function.update (fun _ => 1) i A) := by
  ext k l
  rw [each_update_apply]
  simp only [atPlace, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro j hj
    rw [h j (Finset.ne_of_mem_erase hj), Matrix.one_apply_eq]
  · push Not at h
    obtain ⟨j, hj, hkl⟩ := h
    have e : ∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin N) (Fin N) ℂ) (k j) (l j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (Matrix.one_apply_ne hkl)
    rw [e, mul_zero]

theorem atPlace_mul (i : Fin n) (A B : Matrix (Fin N) (Fin N) ℂ) :
    (atPlace i A : Mat N n) * atPlace i B = atPlace i (A * B) := by
  rw [atPlace_eq, atPlace_eq, atPlace_eq, each_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem atPlace_one (i : Fin n) : (atPlace i 1 : Mat N n) = 1 := by
  rw [atPlace_eq, ← each_one]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem atPlace_add (i : Fin n) (A B : Matrix (Fin N) (Fin N) ℂ) :
    (atPlace i (A + B) : Mat N n) = atPlace i A + atPlace i B := by
  rw [atPlace_eq, atPlace_eq, atPlace_eq, each_update_add]

theorem atPlace_smul (i : Fin n) (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (atPlace i (c • A) : Mat N n) = c • atPlace i A := by
  rw [atPlace_eq, atPlace_eq, each_update_smul]

/-- What is done at one place before and after goes to the matrix of that place. -/
theorem atPlace_each_atPlace (i : Fin n) (S T B : Matrix (Fin N) (Fin N) ℂ)
    (A : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    atPlace i S * each (Function.update A i B) * atPlace i T =
      each (Function.update A i (S * B * T)) := by
  rw [atPlace_eq, atPlace_eq, each_mul, each_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- A single entry of the great matrix is a single entry at each place. -/
theorem single_eq_each (p q : Fin n → Fin N) :
    (Matrix.single p q 1 : Mat N n) = each (fun i => Matrix.single (p i) (q i) 1) := by
  ext k l
  rw [each_apply]
  by_cases h : p = k ∧ q = l
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
    symm
    by_cases hk : p = k
    · have hl : q ≠ l := fun e => h ⟨hk, e⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Matrix.single_apply_of_ne _ _ _ _ _ fun e => hi e.2)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Matrix.single_apply_of_ne _ _ _ _ _ fun e => hi e.1)

/-! ## The trade of two places -/

theorem swapAt_mul_apply {κ : Type*} (i j : Fin n) (X : Matrix (Fin n → Fin N) κ ℂ)
    (k : Fin n → Fin N) (l : κ) :
    ((swapAt i j : Mat N n) * X) k l = X (fun m => k (Equiv.swap i j m)) l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun m => k (Equiv.swap i j m)]
  · simp [swapAt]
  · intro m _ hm
    have : ¬ k = fun r => m (Equiv.swap i j r) := by
      rintro rfl
      exact hm (funext fun r => by simp)
    simp [swapAt, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_swapAt_apply (i j : Fin n) (X : Mat N n) (k l : Fin n → Fin N) :
    (X * (swapAt i j : Mat N n)) k l = X k (fun m => l (Equiv.swap i j m)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun m => l (Equiv.swap i j m)]
  · simp [swapAt]
  · intro m _ hm
    simp [swapAt, hm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapAt_mul_swapAt (i j : Fin n) : (swapAt i j : Mat N n) * swapAt i j = 1 := by
  ext k l
  rw [swapAt_mul_apply]
  simp only [swapAt, Matrix.of_apply, Matrix.one_apply]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  funext m
  simpa using congrFun h (Equiv.swap i j m)

theorem swapAt_conj (i j : Fin n) : (swapAt i j : Mat N n)ᴴ = swapAt i j := by
  ext k l
  simp only [conjTranspose_apply, swapAt, Matrix.of_apply]
  have e : (l = fun m => k (Equiv.swap i j m)) ↔ (k = fun m => l (Equiv.swap i j m)) := by
    constructor
    · rintro rfl; funext m; simp
    · rintro rfl; funext m; simp
  by_cases h : k = fun m => l (Equiv.swap i j m)
  · rw [ite_eq_left (e.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right fun h' => h (e.mp h'), ite_eq_right h, star_zero]

/-- The trade carries what is done at `i` over to `j`. -/
theorem swapAt_mul_atPlace (i j : Fin n) (A : Matrix (Fin N) (Fin N) ℂ) :
    (swapAt i j : Mat N n) * atPlace i A = atPlace j A * swapAt i j := by
  ext k l
  rw [swapAt_mul_apply, mul_swapAt_apply]
  simp only [atPlace, Matrix.of_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  refine if_congr ⟨fun h m hm => ?_, fun h m hm => ?_⟩ rfl rfl
  · have := h (Equiv.swap i j m) fun e =>
      hm ((Equiv.swap_apply_eq_iff.mp e).trans (Equiv.swap_apply_left i j))
    simpa using this
  · have := h (Equiv.swap i j m) fun e =>
      hm ((Equiv.swap_apply_eq_iff.mp e).trans (Equiv.swap_apply_right i j))
    simpa using this

end HalfATrade.AnyNumber.Algebra
