import TradingPlaces.Proof.AnyNumberListPlaces
import TradingPlaces.Proof.AnyNumberListFlow

/-!
# One small turn with two helpers, to first order (part 4, the list alone, file 4 of 6)

What is proved: to `n` things two helpers come on their own, the first in the way `r`, the second
evenly mixed. The thing at `i` and the two helpers turn a little. Then the second helper is not
heeded, and the first gives the answer `A`. To first order in the angle this does to the ways of
the `n` things what a small phase on the matrix `r A` at the place `i` does (`first_order`).

The way in plain words: four sums, one for each product of trades that comes up (`leftTwo_first`,
`leftTwo_second`, `leftTwo_both`, `leftTwo_both'`). A trade moves the levels of the thing at `i`
to a helper, and what is then summed up is the matrix product `r A`. Because the second helper is
evenly mixed, the two products of two trades give the same, and drop out against each other.
-/

namespace HalfATrade.AnyNumber.FromList

open Matrix Complex Topology
open scoped ComplexOrder

variable {N n : ℕ}

/-- The levels of `n` things, of a first helper and of a second. -/
def more (k : Fin n → Fin N) (x z : Fin N) : Fin (n + 1 + 1) → Fin N :=
  Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) k x) z

/-- Where the thing at `i` is once two helpers are there. -/
abbrev there (i : Fin n) : Fin (n + 1 + 1) := i.castSucc.castSucc

/-- The place of the first helper. -/
abbrev firstHelper (n : ℕ) : Fin (n + 1 + 1) := (Fin.last n).castSucc

/-- The place of the second helper. -/
abbrev secondHelper (n : ℕ) : Fin (n + 1 + 1) := Fin.last (n + 1)

theorem there_ne_first (i : Fin n) : there i ≠ firstHelper n := by
  simp [there, firstHelper, Fin.ext_iff, i.2.ne]

theorem there_ne_second (i : Fin n) : there i ≠ secondHelper n := by
  simp [there, secondHelper, Fin.ext_iff]; omega

theorem first_ne_second : firstHelper n ≠ secondHelper n := by
  simp [firstHelper, secondHelper, Fin.ext_iff]

@[simp] theorem more_there (k : Fin n → Fin N) (x z : Fin N) (i : Fin n) :
    more k x z i.castSucc.castSucc = k i := by simp [more]

@[simp] theorem more_first (k : Fin n → Fin N) (x z : Fin N) :
    more k x z (Fin.last n).castSucc = x := by simp [more]

@[simp] theorem more_second (k : Fin n → Fin N) (x z : Fin N) :
    more k x z (Fin.last (n + 1)) = z := by simp [more]

theorem more_ext {f : Fin (n + 1 + 1) → Fin N} {k : Fin n → Fin N} {x z : Fin N}
    (h1 : ∀ i, f (there i) = k i) (h2 : f (firstHelper n) = x) (h3 : f (secondHelper n) = z) :
    f = more k x z := by
  funext m
  induction m using Fin.lastCases with
  | last => simpa using h3
  | cast m =>
    induction m using Fin.lastCases with
    | last => simpa using h2
    | cast m => simpa using h1 m

theorem more_trade_first (k : Fin n → Fin N) (x z : Fin N) (i : Fin n) :
    (fun m => more k x z (Equiv.swap (there i) (firstHelper n) m)) =
      more (Function.update k i x) (k i) z := by
  refine more_ext (fun j => ?_) ?_ ?_
  · by_cases h : j = i
    · subst h; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (by simpa [there] using h) (there_ne_first j)]
      simp [h]
  · simp
  · rw [Equiv.swap_apply_of_ne_of_ne (there_ne_second i).symm first_ne_second.symm]; simp

theorem more_trade_second (k : Fin n → Fin N) (x z : Fin N) (i : Fin n) :
    (fun m => more k x z (Equiv.swap (there i) (secondHelper n) m)) =
      more (Function.update k i z) x (k i) := by
  refine more_ext (fun j => ?_) ?_ ?_
  · by_cases h : j = i
    · subst h; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (by simpa [there] using h) (there_ne_second j)]
      simp [h]
  · rw [Equiv.swap_apply_of_ne_of_ne (there_ne_first i).symm first_ne_second]; simp
  · simp

/-- Two helpers on their own: the first in the way `r`, the second evenly mixed (but for the
size). -/
def helped (r : Matrix (Fin N) (Fin N) ℂ) : Mat N n →ₗ[ℂ] Mat N (n + 1 + 1) where
  toFun R := withOneMore (withOneMore R r) 1
  map_add' R S := by ext k l; simp [withOneMore, add_mul]
  map_smul' c R := by ext k l; simp [withOneMore, mul_assoc]

/-- What is left for the `n` things once the second helper is not heeded and the first has given
the answer with the matrix `A`. -/
def leftTwo (A : Matrix (Fin N) (Fin N) ℂ) : Mat N (n + 1 + 1) →ₗ[ℂ] Mat N n where
  toFun Y := leftOnce (Fin.last n) (leftOnce (Fin.last (n + 1)) Y 1) A
  map_add' R S := by
    ext k l; simp [leftOnce, add_mul, Finset.sum_add_distrib]
  map_smul' c R := by
    ext k l; simp [leftOnce, mul_assoc, Finset.mul_sum, Finset.sum_mul]

theorem helped_entry (r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (k l : Fin n → Fin N)
    (x y z t : Fin N) :
    helped r R (more k x z) (more l y t) = R k l * r x y * (1 : Matrix (Fin N) (Fin N) ℂ) z t := by
  simp [helped, withOneMore, Matrix.one_apply]

theorem leftTwo_entry (A : Matrix (Fin N) (Fin N) ℂ) (Y : Mat N (n + 1 + 1)) (k l : Fin n → Fin N) :
    leftTwo A Y k l = ∑ x, ∑ y, (∑ z, Y (more k x z) (more l y z)) * A y x := by
  simp [leftTwo, leftOnce, more, Matrix.one_apply]

/-- The trade of the thing at `i` with the first helper. -/
def withFirst (i : Fin n) : Mat N (n + 1 + 1) := swapAt (there i) (firstHelper n)

/-- The trade of the thing at `i` with the second helper. -/
def withSecond (i : Fin n) : Mat N (n + 1 + 1) := swapAt (there i) (secondHelper n)

/-- If nothing is done the ways are as they were, but for a size: `N` times the chance of `A` in
the way `r`. -/
theorem leftTwo_none (A r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) :
    leftTwo A (helped r R) = (N * (r * A).trace : ℂ) • R := by
  ext k l
  simp only [leftTwo_entry, helped_entry, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The sum for the trade of the thing at `i` with the first helper. -/
theorem leftTwo_first (A r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i : Fin n) :
    leftTwo A (withFirst i * helped r R) = (N : ℂ) • (atPlace i (r * A) * R) := by
  ext k l
  simp only [leftTwo_entry, withFirst, swap_mul_entry, more_trade_first, helped_entry,
    Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, atPlace_mul_entry]
  simp only [Matrix.mul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The sum for the trade of the thing at `i` with the second helper. -/
theorem leftTwo_second (A r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i : Fin n) :
    leftTwo A (withSecond i * helped r R) = (r * A).trace • R := by
  ext k l
  simp only [leftTwo_entry, withSecond, swap_mul_entry, more_trade_second, helped_entry,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.update_eq_self, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The sum for both trades, the one with the second helper done first. -/
theorem leftTwo_both (A r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i : Fin n) :
    leftTwo A (withFirst i * (withSecond i * helped r R)) = atPlace i (r * A) * R := by
  ext k l
  simp only [leftTwo_entry, withFirst, withSecond, swap_mul_entry, more_trade_first,
    more_trade_second, helped_entry, Function.update_idem, Function.update_self,
    atPlace_mul_entry, Matrix.one_apply]
  simp only [Matrix.mul_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The sum for both trades, the one with the first helper done first. It is the same. -/
theorem leftTwo_both' (A r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i : Fin n) :
    leftTwo A (withSecond i * (withFirst i * helped r R)) = atPlace i (r * A) * R := by
  ext k l
  simp only [leftTwo_entry, withFirst, withSecond, swap_mul_entry, more_trade_first,
    more_trade_second, helped_entry, Function.update_idem, Function.update_self,
    atPlace_mul_entry, Matrix.one_apply]
  simp only [Matrix.mul_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-! ### Turned round -/

theorem helped_conj (r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) :
    (helped r R)ᴴ = helped rᴴ Rᴴ := by
  ext k l
  simp [helped, withOneMore, Matrix.one_apply, eq_comm]
  split <;> simp

theorem leftTwo_conj (A : Matrix (Fin N) (Fin N) ℂ) (Y : Mat N (n + 1 + 1)) :
    (leftTwo A Y)ᴴ = leftTwo Aᴴ Yᴴ := by
  ext k l
  simp only [conjTranspose_apply, leftTwo_entry, star_sum, star_mul', Finset.sum_mul]
  rw [Finset.sum_comm]

theorem withFirst_conj (i : Fin n) : (withFirst i : Mat N (n + 1 + 1))ᴴ = withFirst i :=
  swap_conj _ _

theorem withSecond_conj (i : Fin n) : (withSecond i : Mat N (n + 1 + 1))ᴴ = withSecond i :=
  swap_conj _ _

/-- Which way the thing at `i` and the two helpers turn. -/
noncomputable def helpWay (i : Fin n) : Mat N (n + 1 + 1) := way (withFirst i) (withSecond i)

/-- Where the turn of the thing at `i` and the two helpers does something. -/
noncomputable def helpPart (i : Fin n) : Mat N (n + 1 + 1) := part (withFirst i) (withSecond i)

theorem helpWay_conj (i : Fin n) : (helpWay i : Mat N (n + 1 + 1))ᴴ = -helpWay i := by
  simp only [helpWay, way, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    withFirst_conj, withSecond_conj, Complex.star_def, conj_I, map_div₀, map_one, map_ofNat]
  module

theorem helpPart_conj (i : Fin n) : (helpPart i : Mat N (n + 1 + 1))ᴴ = helpPart i := by
  simp only [helpPart, part, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    withFirst_conj, withSecond_conj, Complex.star_def, map_div₀, map_one, map_ofNat,
    conjTranspose_one]
  module

theorem leftTwo_way (A r : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) (i : Fin n) :
    leftTwo A (helpWay i * helped r R) =
      -I • ((N : ℂ) • (atPlace i (r * A) * R) - (r * A).trace • R) := by
  simp only [helpWay, way, sub_mul, smul_mul_assoc, Matrix.mul_assoc, map_sub, map_smul,
    leftTwo_first, leftTwo_second, leftTwo_both, leftTwo_both']
  module

/-- **The first order of a small turn with two helpers.** `r` and `A` are Hermitian and the chance
of `A` in the way `r` is one. Then what the turn adds to the ways of the `n` things to first order
(`helpWay i` from the left, less `helpWay i` from the right, then the helpers heard) is `N` times
`-i M R + i R M*`, where `M` is `r A` at the place `i`. -/
theorem first_order {A r : Matrix (Fin N) (Fin N) ℂ} (hr : r.IsHermitian) (hA : A.IsHermitian)
    (h1 : (r * A).trace = 1) (R : Mat N n) (i : Fin n) :
    leftTwo A (helpWay i * helped r R) - leftTwo A (helped r R * helpWay i) =
      (N : ℂ) • (-I • (atPlace i (r * A) * R) + I • (R * (atPlace i (r * A))ᴴ)) := by
  have h2 : helped r R * helpWay i = -(helpWay i * helped r Rᴴ)ᴴ := by
    rw [conjTranspose_mul, helped_conj, conjTranspose_conjTranspose, hr.eq, helpWay_conj, mul_neg,
      neg_neg]
  have h3 : leftTwo A ((helpWay i * helped r Rᴴ)ᴴ) = (leftTwo A (helpWay i * helped r Rᴴ))ᴴ := by
    rw [leftTwo_conj, hA.eq]
  rw [h2, map_neg, h3, leftTwo_way, leftTwo_way, h1]
  simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    Complex.star_def, map_neg, conj_I, map_natCast, map_one]
  module

end HalfATrade.AnyNumber.FromList
