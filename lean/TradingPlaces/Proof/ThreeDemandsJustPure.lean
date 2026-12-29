import TradingPlaces.Proof.ThreeDemandsJustCarried
import TradingPlaces.Proof.JustQuantumOneStep

/-!
# Three demands: two sharp opposites stay two sharp opposites (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

A part of the question *can anything else be let in?* This file speaks of matrices only.

What is proved here, in plain words:

* `exists_top`: each Hermitian matrix has a greatest number `μ` that belongs to a vector.
* `sharp_opposites`: let `r` and `s` be two density matrices that are not the same, and let there be
  a matrix `F` with `(r - s) F - F (r - s) = 2 F` and `F Fᴴ - Fᴴ F = r - s`. Then `r` is the
  density matrix of a single vector, and `s r = 0`.

The way: take the vector `u` with the greatest number `μ` of `r - s`. By the first rule `F u` would
have the number `μ + 2`, so it is nought. And `Fᴴ u` has the number `μ - 2`, and by the second rule
it is not nought. No number of `r - s` is above `1` or below `-1`. So `μ` is `1`, and this can only
be if `r` is all on `u`, and `s` not at all.
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

namespace Three

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ## Vectors -/

/-- The size of a vector that is not nought is a positive real number. -/
theorem size_pos {u : m → ℂ} (hu : u ≠ 0) :
    0 < (star u ⬝ᵥ u).re ∧ (((star u ⬝ᵥ u).re : ℝ) : ℂ) = star u ⬝ᵥ u := by
  have h : 0 < star u ⬝ᵥ u := by
    simpa using (Matrix.PosDef.one (n := m) (R := ℂ)).dotProduct_mulVec_pos hu
  have h' := Complex.pos_iff.mp h
  exact ⟨h'.1, Complex.ext (by simp) (by simp [h'.2])⟩

omit [DecidableEq m] in
/-- A matrix that is not below nought gives a real number from nought on to each vector. -/
theorem form_nonneg {A : Matrix m m ℂ} (hA : A.PosSemidef) (u : m → ℂ) :
    0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg u)).1

/-- **The greatest number.** For a Hermitian matrix there are a real number `μ` and a vector that is
not nought that belongs to it, and `μ` times the matrix one is above the matrix. (There is one row
at least.) -/
theorem exists_top [Nonempty m] {h : Matrix m m ℂ} (hh : h.IsHermitian) :
    ∃ (μ : ℝ) (u : m → ℂ), u ≠ 0 ∧ h *ᵥ u = (μ : ℂ) • u ∧ ((μ : ℂ) • 1 - h).PosSemidef := by
  obtain ⟨j, hj⟩ := Finite.exists_max hh.eigenvalues
  refine ⟨hh.eigenvalues j, (hh.eigenvectorBasis j).ofLp,
    (WithLp.ofLp_eq_zero 2).ne.2 (hh.eigenvectorBasis.orthonormal.ne_zero j), ?_, ?_⟩
  · have h1 := hh.mulVec_eigenvectorBasis j
    rw [h1]
    funext k
    simp
  · open scoped MatrixOrder in
    have h1 : h ≤ algebraMap ℝ (Matrix m m ℂ) (hh.eigenvalues j) := by
      refine le_algebraMap_of_spectrum_le ?_ hh.isSelfAdjoint
      rw [hh.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      exact hj i
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h1
    rwa [Complex.coe_smul]

/-- A number that belongs to a vector is not above the greatest one. -/
theorem le_top {h : Matrix m m ℂ} {μ : ℝ} (hμ : ((μ : ℂ) • 1 - h).PosSemidef) {w : m → ℂ}
    (hw : w ≠ 0) {l : ℝ} (h1 : h *ᵥ w = (l : ℂ) • w) : l ≤ μ := by
  have h2 := form_nonneg hμ w
  obtain ⟨h3, h4⟩ := size_pos hw
  rw [Matrix.sub_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, dotProduct_smul,
    smul_eq_mul, ← Complex.ofReal_sub, Complex.re_ofReal_mul] at h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h2 h3)

/-! ## Two sharp opposites -/

/-- The density matrix of a single vector. -/
theorem sharp_of_form {r : Matrix m m ℂ} (hr : Density r) {u : m → ℂ} (hu : star u ⬝ᵥ u = 1)
    (h : r *ᵥ u = u) : r = vecMulVec u (star u) := by
  obtain ⟨P, hP⟩ : ∃ P, P = vecMulVec u (star u) := ⟨_, rfl⟩
  have h1 : r * P = P := by rw [hP, Matrix.mul_vecMulVec, h]
  have h2 : Pᴴ = P := by
    rw [hP, Matrix.conjTranspose_vecMulVec, star_star]
  have h3 : P * r = P := by
    have h4 := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, h2, hr.not_below.isHermitian.eq] at h4
  have h5 : P * P = P := by
    rw [hP, Matrix.vecMulVec_mul_vecMulVec, hu, one_smul]
  have h6 : (1 - P)ᴴ * r * (1 - P) = r - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h2, Matrix.sub_mul, Matrix.one_mul, h3,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h1, h5, sub_self, sub_zero]
  have h7 : (r - P).PosSemidef := by
    rw [← h6]
    exact hr.not_below.conjTranspose_mul_mul_same _
  have h8 : (r - P).trace = 0 := by
    rw [Matrix.trace_sub, hr.trace_one, hP, Matrix.trace_vecMulVec, dotProduct_comm, hu, sub_self]
  rw [← hP]
  exact sub_eq_zero.mp (h7.trace_eq_zero_iff.mp h8)

/-- **Two sharp opposites.** Conditions: `r` and `s` are density matrices and not the same, and
there is a matrix `F` with `(r - s) F - F (r - s) = 2 F` and `F Fᴴ - Fᴴ F = r - s`. Then `r` is the
density matrix of a single vector of size one, and the product of `s` and `r` is nought. -/
theorem sharp_opposites {r s F : Matrix m m ℂ} (hr : Density r) (hs : Density s) (hne : r ≠ s)
    (h1 : (r - s) * F - F * (r - s) = (2 : ℂ) • F) (h2 : F * Fᴴ - Fᴴ * F = r - s) :
    ∃ u : m → ℂ, star u ⬝ᵥ u = 1 ∧ r = vecMulVec u (star u) ∧ s * r = 0 := by
  have hnonempty : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (Subsingleton.elim _ _)
  obtain ⟨h, hh⟩ : ∃ h, h = r - s := ⟨_, rfl⟩
  have hherm : h.IsHermitian := by
    rw [hh]
    exact hr.not_below.isHermitian.sub hs.not_below.isHermitian
  rw [← hh] at h1 h2
  obtain ⟨μ, u, hu, hμ, htop⟩ := exists_top hherm
  obtain ⟨hu1, hu2⟩ := size_pos hu
  -- the greatest number is above nought
  have hpos : 0 < μ := by
    by_contra hle
    have h3 : (-h).PosSemidef := by
      have h4 := htop.add (Matrix.PosSemidef.one.smul (a := (-μ : ℝ)) (by linarith))
      convert h4 using 1
      rw [← Complex.coe_smul (-μ)]
      push_cast
      module
    have h4 : (-h).trace = 0 := by
      rw [Matrix.trace_neg, hh, Matrix.trace_sub, hr.trace_one, hs.trace_one, sub_self, neg_zero]
    have h5 := neg_eq_zero.mp (h3.trace_eq_zero_iff.mp h4)
    rw [hh] at h5
    exact hne (sub_eq_zero.mp h5)
  -- one step up there is nothing
  have hup : F *ᵥ u = 0 := by
    by_contra h3
    have h4 : h *ᵥ (F *ᵥ u) = ((μ + 2 : ℝ) : ℂ) • (F *ᵥ u) := by
      have h5 : h * F = F * h + (2 : ℂ) • F := by rw [← h1]; abel
      rw [Matrix.mulVec_mulVec, h5, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hμ,
        Matrix.mulVec_smul, Matrix.smul_mulVec]
      push_cast
      module
    have h5 := le_top htop h3 h4
    linarith
  -- one step down there is something
  have hdown : h *ᵥ (Fᴴ *ᵥ u) = ((μ - 2 : ℝ) : ℂ) • (Fᴴ *ᵥ u) := by
    have h3 : Fᴴ * h - h * Fᴴ = (2 : ℂ) • Fᴴ := by
      have h4 := congrArg Matrix.conjTranspose h1
      rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hherm.eq,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofNat] at h4
    have h5 : h * Fᴴ = Fᴴ * h - (2 : ℂ) • Fᴴ := by rw [← h3]; abel
    rw [Matrix.mulVec_mulVec, h5, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hμ,
      Matrix.mulVec_smul, Matrix.smul_mulVec]
    push_cast
    module
  obtain ⟨v, hv⟩ : ∃ v, v = Fᴴ *ᵥ u := ⟨_, rfl⟩
  rw [← hv] at hdown
  have hvsize : star v ⬝ᵥ v = (μ : ℂ) * (star u ⬝ᵥ u) := by
    have h3 : star v = star u ᵥ* F := by
      rw [hv, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have h4 : F * Fᴴ = h + Fᴴ * F := by rw [← h2]; abel
    rw [h3, hv, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, h4,
      Matrix.add_mulVec, hμ, ← Matrix.mulVec_mulVec, hup, Matrix.mulVec_zero, add_zero,
      dotProduct_smul, smul_eq_mul]
  have hvre : (star v ⬝ᵥ v).re = μ * (star u ⬝ᵥ u).re := by
    rw [hvsize, Complex.re_ofReal_mul]
  have hvpos : 0 < (star v ⬝ᵥ v).re := by
    rw [hvre]
    exact mul_pos hpos hu1
  -- what a vector gives with the two matrices
  have hform : ∀ w : m → ℂ, (star w ⬝ᵥ (h *ᵥ w)).re =
      (star w ⬝ᵥ (r *ᵥ w)).re - (star w ⬝ᵥ (s *ᵥ w)).re := by
    intro w
    rw [hh, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hle : ∀ {q : Matrix m m ℂ}, Density q → ∀ w : m → ℂ,
      (star w ⬝ᵥ (q *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
    intro q hq w
    have h3 := form_nonneg hq.one_sub w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at h3
    linarith
  have hone : 1 ≤ μ := by
    have h3 := hform v
    rw [hdown, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h3
    have h4 := hle hs v
    have h5 := form_nonneg hr.not_below v
    nlinarith
  have h3 := hform u
  rw [hμ, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h3
  have h4 := hle hr u
  have h5 := form_nonneg hs.not_below u
  have h6 : (star u ⬝ᵥ (s *ᵥ u)).re = 0 := by nlinarith
  have h7 : (star u ⬝ᵥ (r *ᵥ u)).re = (star u ⬝ᵥ u).re := by nlinarith
  -- so the one is all on the vector, and the other not at all
  have hzero : ∀ {A : Matrix m m ℂ}, A.PosSemidef → (star u ⬝ᵥ (A *ᵥ u)).re = 0 → A *ᵥ u = 0 := by
    intro A hA h8
    refine hA.dotProduct_mulVec_zero_iff.mp (Complex.ext h8 ?_)
    exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg u)).2.symm
  have hsu : s *ᵥ u = 0 := hzero hs.not_below h6
  have hru : r *ᵥ u = u := by
    have h8 := hzero hr.one_sub (by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, h7, sub_self])
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h8
    exact h8.symm
  -- the vector, scaled to the size one
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.sqrt (star u ⬝ᵥ u).re)⁻¹ := ⟨_, rfl⟩
  have hc2 : c * c * (star u ⬝ᵥ u).re = 1 := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hu1.le, inv_mul_cancel₀ hu1.ne']
  have hw1 : star ((c : ℂ) • u) ⬝ᵥ ((c : ℂ) • u) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_ofReal, ← hu2,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact_mod_cast hc2
  have hw2 : r = vecMulVec ((c : ℂ) • u) (star ((c : ℂ) • u)) :=
    sharp_of_form hr hw1 (by rw [Matrix.mulVec_smul, hru])
  refine ⟨_, hw1, hw2, ?_⟩
  rw [hw2, Matrix.mul_vecMulVec, Matrix.mulVec_smul, hsu, smul_zero, Matrix.zero_vecMulVec]

end Three

end HalfATrade
