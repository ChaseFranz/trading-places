import TradingPlaces.Proof.ThreeDemandsLessData

/-!
# Three demands, asked of each alone: the even part, facts on matrices (part 5)

Helper facts on matrices for the even part of the step. `X p` is the way with the matrix
`conj(p) p^T`, and `E x` the rule `y ↦ x* Φ(y) x`.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace TensorProduct Kronecker ComplexOrder
open Matrix

namespace JustQuantum.Weak

open JustQuantum.Lists

/-- A positive matrix that is nought on all vectors with `p · x = 0` is a multiple of `conj(p) p^T`. -/
theorem psd_line {n : Type*} [Fintype n] [DecidableEq n] {p : n → ℂ} {A : Matrix n n ℂ} (hA : A.PosSemidef) {o : n}
    (hp : p o ≠ 0) (h0 : ∀ x : n → ℂ, p ⬝ᵥ x = 0 → star x ⬝ᵥ (A *ᵥ x) = 0) (j l : n) :
    A j l = (((A o o).re / Complex.normSq (p o) : ℝ) : ℂ) * (star (p j) * p l) := by
  have k : ∀ j l, p o * A j l = p l * A j o := by
    intro j l
    have h1 : p ⬝ᵥ (p o • Pi.single l (1 : ℂ) - p l • Pi.single o (1 : ℂ)) = 0 := by
      simp [dotProduct_sub, dotProduct_smul, mul_comm]
    have h2 := hA.dotProduct_mulVec_zero_iff.1 (h0 _ h1)
    have h3 := congrFun h2 j
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, mulVec_single_one, Matrix.col_apply, smul_eq_mul,
      Pi.zero_apply] at h3
    linear_combination h3
  have herm : ∀ i j, star (A i j) = A j i := fun i j => hA.1.apply j i
  have k1 : star (p o) * A j o = star (p j) * A o o := by
    have := congrArg star (k o j)
    rw [star_mul', star_mul', herm, herm] at this
    exact this
  have real : A o o = ((A o o).re : ℂ) := by
    have := herm o o
    exact (Complex.conj_eq_iff_re.1 this).symm
  have hn : (Complex.normSq (p o) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.2 hp).ne'
  have hs : (Complex.normSq (p o) : ℂ) = star (p o) * p o := Complex.normSq_eq_conj_mul_self
  push_cast
  rw [← real, div_mul_eq_mul_div, eq_div_iff hn, hs]
  linear_combination star (p o) * k j l + p l * k1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {N : ℕ}
variable (Φ : V ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))

/-- the way with the matrix `conj(p) p^T` -/
noncomputable def X (p : Fin N → ℂ) : V := Φ.symm (R p)

theorem X_entry (p : Fin N → ℂ) (i j) : (Φ (X Φ p) : Matrix (Fin N) (Fin N) ℂ) i j = star (p i) * p j := by
  rw [X, LinearEquiv.apply_symm_apply, R_apply]

theorem X_smul (a : ℂ) (p : Fin N → ℂ) : X Φ (a • p) = Complex.normSq a • X Φ p := by
  rw [X, R_smul, map_smul]; rfl

theorem X_zero : X Φ 0 = 0 := by
  have := X_smul Φ 0 0; simpa using this

/-- a way on a line of vectors -/
theorem X_line (p q : Fin N → ℂ) (t : ℝ) :
    X Φ (p + (t : ℂ) • q) = X Φ p + t • (X Φ (p + q) - X Φ p - X Φ q) + t ^ 2 • X Φ q := by
  apply Φ.injective
  apply Subtype.ext
  ext i j
  simp only [map_add, map_smul, map_sub, AddSubgroup.coe_add, AddSubgroup.coe_sub, selfAdjoint.val_smul, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, X_entry, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', Complex.real_smul,
    RCLike.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- the rule `y ↦ x* Φ(y) x` -/
noncomputable def E (x : Fin N → ℂ) : V →ₗ[ℝ] ℝ where
  toFun y := (star x ⬝ᵥ ((Φ y : Matrix (Fin N) (Fin N) ℂ) *ᵥ x)).re
  map_add' a b := by simp only [map_add, AddSubgroup.coe_add, add_mulVec, dotProduct_add, Complex.add_re]
  map_smul' c a := by
    simp only [map_smul, selfAdjoint.val_smul, smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_eq_mul]

theorem E_eq (x : Fin N → ℂ) (y : V) : ((E Φ x y : ℝ) : ℂ) = star x ⬝ᵥ ((Φ y : Matrix (Fin N) (Fin N) ℂ) *ᵥ x) := by
  have h : (Φ y : Matrix (Fin N) (Fin N) ℂ).IsHermitian := (Φ y).2
  have := h.im_star_dotProduct_mulVec_self x
  exact Complex.ext rfl (by simpa using this.symm)

theorem E_sum (x : Fin N → ℂ) (y : V) :
    ((E Φ x y : ℝ) : ℂ) = ∑ i, ∑ k, star (x i) * (Φ y : Matrix (Fin N) (Fin N) ℂ) i k * x k := by
  rw [E_eq]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- a rule on a line of vectors -/
theorem E_line (x x' : Fin N → ℂ) (t : ℝ) :
    E Φ (x + (t : ℂ) • x') = E Φ x + t • (E Φ (x + x') - E Φ x - E Φ x') + t ^ 2 • E Φ x' := by
  ext y
  have : ((E Φ (x + (t : ℂ) • x') y : ℝ) : ℂ)
      = ((E Φ x y + t * (E Φ (x + x') y - E Φ x y - E Φ x' y) + t ^ 2 * E Φ x' y : ℝ) : ℂ) := by
    push_cast
    simp only [E_eq, star_add, star_smul, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
    ring
  exact_mod_cast this

/-- what is left of the second when the first has been met with the rule `e` -/
noncomputable def sl (e : V →ₗ[ℝ] ℝ) : V ⊗[ℝ] V →ₗ[ℝ] V := (TensorProduct.lid ℝ V).toLinearMap ∘ₗ LinearMap.rTensor V e

theorem sl_tmul (e : V →ₗ[ℝ] ℝ) (y z : V) : sl e (y ⊗ₜ z) = e y • z := by simp [sl]

theorem sl_pairing (e f : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V) : f (sl e w) = pairing e f w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => rw [sl_tmul, map_smul, pairing_tmul, smul_eq_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem slice_entry (x : Fin N → ℂ) (w : V ⊗[ℝ] V) (j l : Fin N) :
    (Φ (sl (E Φ x) w) : Matrix (Fin N) (Fin N) ℂ) j l = ∑ i, ∑ k, star (x i) * mat Φ w (i, j) (k, l) * x k := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    rw [sl_tmul, map_smul, selfAdjoint.val_smul, Matrix.smul_apply, Complex.real_smul, E_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mat_tmul]; ring
  | add a b ha hb =>
    simp only [map_add, AddSubgroup.coe_add, Matrix.add_apply, ha, hb, mul_add, add_mul, Finset.sum_add_distrib]

/-- **The slice of half a trade.** -/
theorem slice_half {T' : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} (hT : ∀ w, mat Φ (T' w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ)
    (x p r : Fin N → ℂ) : sl (E Φ x) (T' (X Φ p ⊗ₜ X Φ r))
      = (2⁻¹ : ℝ) • X Φ ((p ⬝ᵥ x) • r + (Complex.I * (r ⬝ᵥ x)) • p) := by
  have dbl : ∀ (a b : Fin N → ℂ) (c : ℂ), ∑ i, ∑ k, star (x i) * (star (a i) * b k * c) * x k
      = star (a ⬝ᵥ x) * (b ⬝ᵥ x) * c := by
    intro a b c
    simp only [dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  apply Φ.injective
  apply Subtype.ext
  ext j l
  rw [slice_entry, map_smul, selfAdjoint.val_smul, Matrix.smul_apply, X_entry, Complex.real_smul]
  have e1 : ∀ i k, star (x i) * mat Φ (T' (X Φ p ⊗ₜ X Φ r)) (i, j) (k, l) * x k
      = 2⁻¹ * (star (x i) * (star (p i) * p k * (star (r j) * r l)) * x k + star (x i) * (star (r i) * r k * (star (p j) * p l)) * x k
        + star (x i) * (star (p i) * r k * (Complex.I * star (r j) * p l)) * x k
        + star (x i) * (star (r i) * p k * (-Complex.I * star (p j) * r l)) * x k) := by
    intro i k
    rw [hT, conj_entry]
    simp only [mat_tmul, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk, X_entry]
    ring
  simp only [e1, ← Finset.mul_sum, Finset.sum_add_distrib, dbl]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', RCLike.star_def, Complex.conj_I]
  push_cast
  linear_combination (2⁻¹ * (starRingEnd ℂ (r ⬝ᵥ x)) * (r ⬝ᵥ x) * (starRingEnd ℂ (p j)) * p l) * Complex.I_sq

end JustQuantum.Weak
