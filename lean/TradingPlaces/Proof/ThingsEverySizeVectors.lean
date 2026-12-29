import TradingPlaces.Proof.ThingsOfThingsWords

/-!
# Things of every size: a vector with itself (part 3, claim M, helper 2 of 5)

*A vector with itself* is the matrix with the entries `ψ i * star (ψ j)`. These are the density
matrices on the rim, up to size.

**What is proved here.**

* `EverySize.vector_to_vector`: a linear map of matrices that does not lead below nought, and that
  is undone by another such map, takes a vector with itself to a vector with itself.
* `EverySize.numbers`: what the entries of a two by two matrix have to be if it hangs on a number
  `z` in the way that is needed later, and its determinant is nought at each `z`.

**The way, in plain words.** What lies between nought and a vector with itself is a multiple of
it. And each matrix not below nought is a sum of vectors, each with itself. So, if a vector with
itself goes over into such a sum, each part of the sum comes from a multiple of the vector with
itself, and all the parts are multiples of one.
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

section Vectors

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ## A vector with itself -/

/-- A matrix that is not below nought is a sum of vectors, each with itself. -/
theorem sum_of_vectors {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    ∃ D : n → n → ℂ, R = ∑ s, vecMulVec (D s) (star (D s)) := by
  open scoped MatrixOrder in
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  refine ⟨fun s => star (C s), ?_⟩
  rw [hC, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.vecMulVec_apply]

omit [Fintype n] [DecidableEq n] in
theorem vector_zero {ψ : n → ℂ} (h : vecMulVec ψ (star ψ) = 0) : ψ = 0 := by
  funext i
  have h1 := congrFun (congrFun h i) i
  simpa [Matrix.vecMulVec_apply] using h1

/-- What lies between nought and a vector with itself is a multiple of the vector with itself. -/
theorem between {ψ : n → ℂ} {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (hA' : (vecMulVec ψ (star ψ) - A).PosSemidef) :
    ∃ c : ℂ, 0 ≤ c ∧ A = c • vecMulVec ψ (star ψ) := by
  by_cases h0 : ψ = 0
  · subst h0
    refine ⟨0, le_rfl, ?_⟩
    rw [Matrix.zero_vecMulVec, zero_sub] at hA'
    have h1 := hA'.trace_nonneg
    rw [Matrix.trace_neg] at h1
    rw [zero_smul]
    exact hA.trace_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp h1) hA.trace_nonneg)
  · have hs : star ψ ⬝ᵥ ψ ≠ 0 := fun h => h0 (dotProduct_star_self_eq_zero.mp h)
    let T : Matrix n (Fin 1) ℂ := Matrix.of fun i _ => ψ i
    let L : Matrix (Fin 1) n ℂ := Matrix.of fun _ i => (star ψ ⬝ᵥ ψ)⁻¹ * star (ψ i)
    have hL : L * T = 1 := by
      ext i j
      rw [Subsingleton.elim i j, Matrix.one_apply_eq, Matrix.mul_apply]
      simp only [L, T, Matrix.of_apply, mul_assoc]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hs
    have hT : T * Tᴴ = vecMulVec ψ (star ψ) := by
      ext i j
      simp [T, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have h1 := squeeze hL (c := 1) hA (by rwa [one_smul, hT])
    refine ⟨(L * A * Lᴴ) 0 0, (hA.mul_mul_conjTranspose_same L).diag_nonneg, ?_⟩
    conv_lhs => rw [h1]
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [T, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Fin.default_eq_zero]
    ring

/-- A linear map of matrices that does not lead below nought, and that is undone by another such
map, takes a vector with itself to a vector with itself. -/
theorem vector_to_vector (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΦ : ∀ R, R.PosSemidef → (Φ R).PosSemidef) (hΨ : ∀ R, R.PosSemidef → (Ψ R).PosSemidef)
    (h1 : ∀ R, Ψ (Φ R) = R) (h2 : ∀ R, Φ (Ψ R) = R) (ψ : n → ℂ) :
    ∃ u : m → ℂ, Φ (vecMulVec ψ (star ψ)) = vecMulVec u (star u) := by
  obtain ⟨D, hD⟩ := sum_of_vectors (hΦ _ (Matrix.posSemidef_vecMulVec_self_star ψ))
  have key : ∀ s, ∃ c : ℂ, 0 ≤ c ∧
      vecMulVec (D s) (star (D s)) = c • Φ (vecMulVec ψ (star ψ)) := by
    intro s
    have h3 : (Φ (vecMulVec ψ (star ψ)) - vecMulVec (D s) (star (D s))).PosSemidef := by
      rw [hD, ← Finset.sum_erase_eq_sub (Finset.mem_univ s)]
      exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _
    obtain ⟨c, hc, h4⟩ := between (hΨ _ (Matrix.posSemidef_vecMulVec_self_star (D s))) (by
      have h5 := hΨ _ h3
      rwa [map_sub, h1] at h5)
    refine ⟨c, hc, ?_⟩
    rw [← map_smul, ← h4, h2]
  by_cases h0 : ∀ s, D s = 0
  · refine ⟨0, ?_⟩
    rw [hD]
    simp [h0]
  · push Not at h0
    obtain ⟨s, hs⟩ := h0
    obtain ⟨c, hc, h⟩ := key s
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h
      exact hs (vector_zero h)
    have hc' := Complex.nonneg_iff.mp hc
    have hcr : ((c.re : ℝ) : ℂ) = c := Complex.ext (by simp) (by simp [hc'.2])
    refine ⟨((Real.sqrt (c.re)⁻¹ : ℝ) : ℂ) • D s, ?_⟩
    rw [star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, h, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr hc'.1), Complex.ofReal_inv, hcr, inv_mul_cancel₀ hc0,
      one_smul]

omit [Fintype m] [DecidableEq m] in
/-- A linear map of matrices that takes each vector with itself to a vector with itself goes along
with turning over and conjugating. -/
theorem goes_with_conj (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (h : ∀ ψ : n → ℂ, ∃ u : m → ℂ, Φ (vecMulVec ψ (star ψ)) = vecMulVec u (star u))
    (X : Matrix n n ℂ) : Φ Xᴴ = (Φ X)ᴴ := by
  let Φ' : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun X => (Φ Xᴴ)ᴴ
      map_add' := fun X Y => by
        rw [Matrix.conjTranspose_add, map_add, Matrix.conjTranspose_add]
      map_smul' := fun c X => by
        rw [Matrix.conjTranspose_smul, map_smul, Matrix.conjTranspose_smul, star_star]
        rfl }
  have h0 : Φ - Φ' = 0 := by
    refine eq_zero_of_vectors _ fun ψ => ?_
    obtain ⟨u, hu⟩ := h ψ
    rw [LinearMap.sub_apply, sub_eq_zero]
    change _ = (Φ (vecMulVec ψ (star ψ))ᴴ)ᴴ
    rw [Matrix.conjTranspose_vecMulVec, star_star, hu, Matrix.conjTranspose_vecMulVec, star_star]
  have h2 : Φ X = (Φ Xᴴ)ᴴ := sub_eq_zero.mp (LinearMap.congr_fun h0 X)
  rw [h2, Matrix.conjTranspose_conjTranspose]

end Vectors

section TwoVectors

variable {n m : Type*}

/-! ## Two vectors -/

/-- Two vectors as two columns. -/
def twoCols (u v : m → ℂ) : Matrix m (Fin 2) ℂ := Matrix.of fun i k => if k = 0 then u i else v i

theorem twoCols_made (u v : m → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    twoCols u v * C * (twoCols u v)ᴴ =
      C 0 0 • vecMulVec u (star u) + C 0 1 • vecMulVec u (star v) +
        C 1 0 • vecMulVec v (star u) + C 1 1 • vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, twoCols, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  simp only [ite_true, one_ne_zero, ite_false]
  ring

/-- If two vectors do not point the same way, the two columns can be told apart. -/
theorem twoCols_left_inverse [Fintype m] [DecidableEq m] {u v : m → ℂ} {i j : m}
    (h : u i * v j ≠ v i * u j) : ∃ L : Matrix (Fin 2) m ℂ, L * twoCols u v = 1 := by
  have hd : u i * v j - v i * u j ≠ 0 := sub_ne_zero.mpr h
  refine ⟨Matrix.of fun k l => if k = 0 then
      (u i * v j - v i * u j)⁻¹ * ((if l = i then v j else 0) - (if l = j then v i else 0)) else
      (u i * v j - v i * u j)⁻¹ * ((if l = j then u i else 0) - (if l = i then u j else 0)), ?_⟩
  ext k l
  rw [Matrix.mul_apply]
  fin_cases k <;> fin_cases l <;>
    simp [twoCols, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ite_mul]
  · field_simp
  · ring_nf
    simp
  · ring_nf
    simp
  · field_simp

/-- What the numbers have to be if a two by two matrix that hangs on `z` in this way has the
determinant nought at each `z`. -/
theorem numbers {a b c d : ℂ} (h : ∀ z : ℂ, (1 + star z * a + z * star a) *
    (z * star z + star z * d + z * star d) =
      (star z * b + z * star c) * (star z * c + z * star b)) :
    a = 0 ∧ d = 0 ∧ ((c = 0 ∧ b * star b = 1) ∨ (b = 0 ∧ c * star c = 1)) := by
  simp only [Complex.star_def] at h ⊢
  -- along each direction the odd terms fall out
  have key : ∀ w w' : ℂ, (starRingEnd ℂ) w = w' → w * w' = 1 →
      w' * a + w * (starRingEnd ℂ) a = 0 ∧ w' * d + w * (starRingEnd ℂ) d = 0 := by
    rintro w _ rfl hw
    have h1 := h w
    have h2 := h (-w)
    have h3 := h (2 * w)
    have h4 := h (-(2 * w))
    simp only [map_neg, map_mul, Complex.conj_ofNat] at h1 h2 h3 h4
    constructor
    · linear_combination ((h3 - h4) / 4 - (h1 - h2) / 2) / 3 -
        ((starRingEnd ℂ) w * a + w * (starRingEnd ℂ) a) * hw
    · linear_combination (4 * (h1 - h2) / 2 - (h3 - h4) / 4) / 3
  have hI : Complex.I * -Complex.I = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have half : ∀ x : ℂ, 1 * x + 1 * (starRingEnd ℂ) x = 0 →
      -Complex.I * x + Complex.I * (starRingEnd ℂ) x = 0 → x = 0 := by
    intro x h1 h2
    linear_combination h1 / 2 + Complex.I * h2 / 2 +
      (x - (starRingEnd ℂ) x) / 2 * Complex.I_mul_I
  have ha : a = 0 := half a (key 1 1 (map_one _) (one_mul 1)).1 (key _ _ Complex.conj_I hI).1
  have hd : d = 0 := half d (key 1 1 (map_one _) (one_mul 1)).2 (key _ _ Complex.conj_I hI).2
  subst ha hd
  have h1 := h 1
  have h2 := h Complex.I
  have h3 := h (1 + Complex.I)
  simp only [map_add, map_zero, map_one, mul_zero, add_zero, one_mul, Complex.conj_I] at h1 h2 h3
  have e1 : b * (starRingEnd ℂ) b + c * (starRingEnd ℂ) c = 1 := by
    linear_combination -(h1 + h2) / 2 - (b * c - b * (starRingEnd ℂ) b - c * (starRingEnd ℂ) c +
      (starRingEnd ℂ) b * (starRingEnd ℂ) c + 1) / 2 * Complex.I_mul_I
  have e2 : b * c = 0 := by
    linear_combination (-e1 - h1 - Complex.I / 2 * h3 - Complex.I * e1) / 2 +
      ((b * c - (starRingEnd ℂ) b * (starRingEnd ℂ) c) / 2 - Complex.I * (1 -
        (b * (starRingEnd ℂ) b + c * (starRingEnd ℂ) c) + b * c +
          (starRingEnd ℂ) b * (starRingEnd ℂ) c) / 4) * Complex.I_mul_I
  refine ⟨rfl, rfl, ?_⟩
  rcases mul_eq_zero.mp e2 with rfl | rfl
  · right
    simpa using e1
  · left
    simpa using e1

end TwoVectors

end EverySize
end HalfATrade
