import TradingPlaces.Proof.ThingsEverySizeVectors

/-!
# Things of every size: plain or turned (part 3, claim M, helper 3 of 5)

**What is proved here.** Take a linear map of matrices that takes different matrices to different
ones, takes each vector with itself to a vector with itself, and keeps the trace.

* `EverySize.at_one_vector`: at each vector the map goes along with taking the vector with itself
  apart into two factors, in the one order (*plain*) or in the other order (*turned*).
* `EverySize.plain_or_turned`: it is the same order for all vectors, and so for all matrices.

**The way, in plain words.** Take two vectors that do not point the same way, and what the map
makes of all vectors on the line from the one to the other. All this is made of two columns, so it
comes down to two by two matrices, and each of them is a vector with itself. So its determinant is
nought at each place of the line, and this leaves just two forms: plain or turned. If at each vector
with itself the one of two linear maps is nought or the other is, then one of the two is nought for
all matrices (`Levels.either_or`). So the form is the same for all vectors.
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- If what two vectors go over into points the same way, the two vectors do. -/
theorem same_way (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hinj : ∀ X, Φ X = 0 → X = 0)
    {ψ e : n → ℂ} {u v : m → ℂ} (hu : Φ (vecMulVec ψ (star ψ)) = vecMulVec u (star u))
    (hv : Φ (vecMulVec e (star e)) = vecMulVec v (star v)) (hv1 : star v ⬝ᵥ v = 1)
    (hd : ∀ i j, u i * v j = v i * u j) : ∃ c : ℂ, ψ = c • e := by
  obtain ⟨k, hk⟩ : ∃ k : ℂ, u = k • v := by
    refine ⟨star v ⬝ᵥ u, funext fun i => ?_⟩
    calc u i = (star v ⬝ᵥ v) * u i := by rw [hv1, one_mul]
      _ = ((star v ⬝ᵥ u) • v) i := by
        rw [Pi.smul_apply, smul_eq_mul, dotProduct, dotProduct, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination -(star v j) * hd j i
  have h1 : vecMulVec ψ (star ψ) = (k * star k) • vecMulVec e (star e) := by
    refine sub_eq_zero.mp (hinj _ ?_)
    rw [map_sub, map_smul, hu, hv, hk, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      smul_smul, sub_self]
  by_cases h0 : ψ = 0
  · exact ⟨0, by rw [h0, zero_smul]⟩
  have hs : star ψ ⬝ᵥ ψ ≠ 0 := fun h => h0 (dotProduct_star_self_eq_zero.mp h)
  refine ⟨(star ψ ⬝ᵥ ψ)⁻¹ * (k * star k * (star e ⬝ᵥ ψ)), funext fun i => ?_⟩
  have h2 : ψ i * (star ψ ⬝ᵥ ψ) = k * star k * (star e ⬝ᵥ ψ) * e i := by
    rw [dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := congrFun (congrFun h1 i) j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at h3
    linear_combination ψ j * h3
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← h2]
  field_simp

/-- **Plain or turned, for one vector.** Let a linear map of matrices take different matrices to
different ones and each vector with itself to a vector with itself, and `e` with itself to `v`
with itself, with `v` of size one. Then for each vector the map goes along with taking it apart at
`e`, in the one order or in the other. -/
theorem at_one_vector (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hinj : ∀ X, Φ X = 0 → X = 0)
    (hvec : ∀ ψ : n → ℂ, ∃ u : m → ℂ, Φ (vecMulVec ψ (star ψ)) = vecMulVec u (star u))
    (e : n → ℂ) {v : m → ℂ} (hv : Φ (vecMulVec e (star e)) = vecMulVec v (star v))
    (hv1 : star v ⬝ᵥ v = 1) (ψ : n → ℂ) :
    Φ (vecMulVec ψ (star ψ)) = Φ (vecMulVec ψ (star e)) * Φ (vecMulVec e (star ψ)) ∨
      Φ (vecMulVec ψ (star ψ)) = Φ (vecMulVec e (star ψ)) * Φ (vecMulVec ψ (star e)) := by
  obtain ⟨u, hu⟩ := hvec ψ
  have hG' : Φ (vecMulVec e (star ψ)) = (Φ (vecMulVec ψ (star e)))ᴴ := by
    rw [← goes_with_conj Φ hvec, Matrix.conjTranspose_vecMulVec, star_star]
  by_cases hd : ∀ i j, u i * v j = v i * u j
  · -- the two point the same way
    left
    obtain ⟨c, rfl⟩ := same_way Φ hinj hu hv hv1 hd
    rw [star_smul, Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, map_smul,
      map_smul, map_smul, hv, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hv1,
      one_smul, smul_comm]
  · push Not at hd
    obtain ⟨i, j, hij⟩ := hd
    obtain ⟨L, hL⟩ := twoCols_left_inverse hij
    rw [hG', hu]
    obtain ⟨G, hG⟩ : ∃ G, G = Φ (vecMulVec ψ (star e)) := ⟨_, rfl⟩
    rw [← hG] at hG' ⊢
    -- along the line from the one vector to the other
    have hM : ∀ z : ℂ, Φ (vecMulVec (ψ + z • e) (star (ψ + z • e))) =
        vecMulVec u (star u) + star z • G + z • Gᴴ + (z * star z) • vecMulVec v (star v) := by
      intro z
      rw [star_add, Matrix.vecMulVec_add, Matrix.add_vecMulVec, Matrix.add_vecMulVec, star_smul,
        Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec,
        map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hu, hv, hG', ← hG]
      module
    have hpos : ∀ z : ℂ, (Φ (vecMulVec (ψ + z • e) (star (ψ + z • e)))).PosSemidef := by
      intro z
      obtain ⟨w, hw⟩ := hvec (ψ + z • e)
      rw [hw]
      exact Matrix.posSemidef_vecMulVec_self_star w
    obtain ⟨T, hT⟩ : ∃ T, T = twoCols u v := ⟨_, rfl⟩
    rw [← hT] at hL
    have hTC : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, T * C * Tᴴ =
        C 0 0 • vecMulVec u (star u) + C 0 1 • vecMulVec u (star v) +
          C 1 0 • vecMulVec v (star u) + C 1 1 • vecMulVec v (star v) := by
      rw [hT]
      exact twoCols_made u v
    have hL' : Tᴴ * Lᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
    have back : ∀ C, L * (T * C * Tᴴ) * Lᴴ = C := by
      intro C
      calc L * (T * C * Tᴴ) * Lᴴ = (L * T) * C * (Tᴴ * Lᴴ) := by simp only [Matrix.mul_assoc]
        _ = C := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one]
    have hTT : T * Tᴴ = vecMulVec u (star u) + vecMulVec v (star v) := by
      have h := hTC 1
      rw [Matrix.mul_one] at h
      rw [h]
      simp
    have hin : ∀ z : ℂ, z * star z = 1 → Φ (vecMulVec (ψ + z • e) (star (ψ + z • e))) =
        T * (L * Φ (vecMulVec (ψ + z • e) (star (ψ + z • e))) * Lᴴ) * Tᴴ := by
      intro z hz
      refine squeeze hL (c := 2) (hpos z) ?_
      have h2 : (2 : ℝ) • (T * Tᴴ) - Φ (vecMulVec (ψ + z • e) (star (ψ + z • e))) =
          Φ (vecMulVec (ψ + (-z) • e) (star (ψ + (-z) • e))) := by
        rw [hTT, hM, hM, star_neg, neg_mul_neg, hz, two_smul]
        module
      rw [h2]
      exact hpos _
    -- so it is made of the two columns
    obtain ⟨C, hC⟩ : ∃ C, C = L * G * Lᴴ := ⟨_, rfl⟩
    have hGC : G = T * C * Tᴴ := by
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = Φ (vecMulVec (ψ + (1 : ℂ) • e) (star (ψ + (1 : ℂ) • e))) :=
        ⟨_, rfl⟩
      obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = Φ (vecMulVec (ψ + Complex.I • e) (star (ψ + Complex.I • e))) :=
        ⟨_, rfl⟩
      have h1 := hin 1 (by simp)
      have h2 := hin Complex.I (by simp)
      have h3 : T * Tᴴ = T * (L * (T * Tᴴ) * Lᴴ) * Tᴴ := by
        have h := back 1
        rw [Matrix.mul_one] at h
        rw [h, Matrix.mul_one]
      have h4 := hM 1
      have h5 := hM Complex.I
      rw [← hM₁] at h1 h4
      rw [← hM₂] at h2 h5
      have h6 : G = (1 / 2 : ℂ) • (M₁ + Complex.I • M₂ - (1 + Complex.I) • (T * Tᴴ)) := by
        rw [h4, h5, hTT, star_one, Complex.star_def, Complex.conj_I]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination ((G i j - Gᴴ i j + Complex.I * vecMulVec v (star v) i j) / 2) *
          Complex.I_mul_I
      calc G = (1 / 2 : ℂ) • (M₁ + Complex.I • M₂ - (1 + Complex.I) • (T * Tᴴ)) := h6
        _ = (1 / 2 : ℂ) • (T * (L * M₁ * Lᴴ) * Tᴴ + Complex.I • (T * (L * M₂ * Lᴴ) * Tᴴ) -
              (1 + Complex.I) • (T * (L * (T * Tᴴ) * Lᴴ) * Tᴴ)) := by rw [← h1, ← h2, ← h3]
        _ = T * (L * ((1 / 2 : ℂ) • (M₁ + Complex.I • M₂ - (1 + Complex.I) • (T * Tᴴ))) * Lᴴ) *
              Tᴴ := by
            simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
              Matrix.mul_smul, Matrix.smul_mul]
        _ = T * C * Tᴴ := by rw [← h6, hC]
    -- and the numbers are as they have to be
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A = !![1, 0; 0, 0] := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B = !![0, 0; 0, 1] := ⟨_, rfl⟩
    have hu' : vecMulVec u (star u) = T * A * Tᴴ := by rw [hTC, hA]; simp
    have hv' : vecMulVec v (star v) = T * B * Tᴴ := by rw [hTC, hB]; simp
    have hGH : Gᴴ = T * Cᴴ * Tᴴ := by
      rw [hGC]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hnum : ∀ z : ℂ, (1 + star z * C 0 0 + z * star (C 0 0)) *
        (z * star z + star z * C 1 1 + z * star (C 1 1)) =
          (star z * C 0 1 + z * star (C 1 0)) * (star z * C 1 0 + z * star (C 0 1)) := by
      intro z
      obtain ⟨w, hw⟩ := hvec (ψ + z • e)
      have h1 : vecMulVec (L *ᵥ w) (star (L *ᵥ w)) = A + star z • C + z • Cᴴ +
          (z * star z) • B := by
        have h2 : T * (A + star z • C + z • Cᴴ + (z * star z) • B) * Tᴴ =
            vecMulVec w (star w) := by
          rw [← hw, hM, hu', hv', hGH]
          conv_rhs => rw [hGC]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [← back (A + star z • C + z • Cᴴ + (z * star z) • B), h2,
          Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
      have e00 := congrFun (congrFun h1 0) 0
      have e01 := congrFun (congrFun h1 0) 1
      have e10 := congrFun (congrFun h1 1) 0
      have e11 := congrFun (congrFun h1 1) 1
      simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.conjTranspose_apply, hA, hB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, add_zero, zero_add]
        at e00 e01 e10 e11
      have e11' : z * star z + star z * C 1 1 + z * star (C 1 1) =
          (L *ᵥ w) 1 * star (L *ᵥ w) 1 := by
        rw [e11]
        ring
      rw [← e00, ← e01, ← e10, e11']
      ring
    obtain ⟨ha, hd, h | h⟩ := numbers hnum
    · left
      have e1 : G = C 0 1 • vecMulVec u (star v) := by
        rw [hGC, hTC, ha, hd, h.1]
        simp
      rw [e1, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec, star_star,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hv1, one_smul, smul_smul,
        h.2, one_smul]
    · right
      have e1 : G = C 1 0 • vecMulVec v (star u) := by
        rw [hGC, hTC, ha, hd, h.1]
        simp
      rw [e1, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec, star_star,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hv1, one_smul, smul_smul,
        mul_comm, h.2, one_smul]

/-- **Plain or turned, for all.** Let a linear map of matrices take different matrices to
different ones and each vector with itself to a vector with itself, and let it keep the trace.
Then it goes along with taking a matrix apart, in the one order for all matrices or in the other
order for all. -/
theorem plain_or_turned (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hinj : ∀ X, Φ X = 0 → X = 0)
    (hvec : ∀ ψ : n → ℂ, ∃ u : m → ℂ, Φ (vecMulVec ψ (star ψ)) = vecMulVec u (star u))
    (htr : ∀ X, (Φ X).trace = X.trace) (o : n) :
    (∀ i k, Φ (Matrix.single i k 1) =
        Φ (Matrix.single i o 1) * (Φ (Matrix.single k o 1))ᴴ) ∨
      ∀ i k, Φ (Matrix.single i k 1) =
        (Φ (Matrix.single k o 1))ᴴ * Φ (Matrix.single i o 1) := by
  have hstar : star (Pi.single o 1 : n → ℂ) = Pi.single o 1 := by
    rw [← Pi.single_star, star_one]
  obtain ⟨v, hv⟩ := hvec (Pi.single o 1)
  have hv1 : star v ⬝ᵥ v = 1 := by
    have h := congrArg Matrix.trace hv
    rw [htr, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, hstar, dotProduct_comm v] at h
    rw [← h]
    simp
  -- a vector, taken apart
  have e1 : ∀ ψ : n → ℂ, vecMulVec ψ (star (Pi.single o 1 : n → ℂ)) =
      ∑ i, ψ i • Matrix.single i o (1 : ℂ) := by
    intro ψ
    rw [hstar]
    ext a b
    simp [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.single_apply, Pi.single_apply, ite_and,
      eq_comm]
  have e2 : ∀ (ψ : n → ℂ) (i : n), Matrix.single o i (1 : ℂ) * vecMulVec ψ (star ψ) =
      ψ i • vecMulVec (Pi.single o 1 : n → ℂ) (star ψ) := by
    intro ψ i
    rw [Matrix.mul_vecMulVec, ← Matrix.smul_vecMulVec]
    congr 1
    funext a
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, ite_and, eq_comm]
  let K₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ := ∑ i,
    (LinearMap.mulLeft ℂ (Φ (Matrix.single i o 1))).comp
      (Φ.comp (LinearMap.mulLeft ℂ (Matrix.single o i 1)))
  let K₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ := ∑ i,
    (LinearMap.mulRight ℂ (Φ (Matrix.single i o 1))).comp
      (Φ.comp (LinearMap.mulLeft ℂ (Matrix.single o i 1)))
  have hK₁ : ∀ X, K₁ X = ∑ i, Φ (Matrix.single i o 1) * Φ (Matrix.single o i 1 * X) := by
    intro X
    simp [K₁, LinearMap.sum_apply]
  have hK₂ : ∀ X, K₂ X = ∑ i, Φ (Matrix.single o i 1 * X) * Φ (Matrix.single i o 1) := by
    intro X
    simp [K₂, LinearMap.sum_apply]
  have hconj : ∀ k, Φ (Matrix.single o k 1) = (Φ (Matrix.single k o 1))ᴴ := by
    intro k
    rw [← goes_with_conj Φ hvec, Matrix.conjTranspose_single, star_one]
  have h1 : Φ - K₁ = 0 ∨ Φ - K₂ = 0 := by
    refine either_or _ _ fun ψ => ?_
    rcases at_one_vector Φ hinj hvec (Pi.single o 1) hv hv1 ψ with h | h
    · left
      rw [LinearMap.sub_apply, sub_eq_zero, h, hK₁, e1, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e2, map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
    · right
      rw [LinearMap.sub_apply, sub_eq_zero, h, hK₂, e1, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e2, map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  rcases h1 with h1 | h1
  · left
    intro i k
    have h2 : Φ (Matrix.single i k 1) = K₁ (Matrix.single i k 1) :=
      sub_eq_zero.mp (LinearMap.congr_fun h1 _)
    rw [h2, hK₁, Finset.sum_eq_single i, Matrix.single_mul_single_same, mul_one, hconj]
    · intro j _ hj
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hj, map_zero, Matrix.mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  · right
    intro i k
    have h2 : Φ (Matrix.single i k 1) = K₂ (Matrix.single i k 1) :=
      sub_eq_zero.mp (LinearMap.congr_fun h1 _)
    rw [h2, hK₂, Finset.sum_eq_single i, Matrix.single_mul_single_same, mul_one, hconj]
    · intro j _ hj
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hj, map_zero, Matrix.zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h

end EverySize
end HalfATrade
