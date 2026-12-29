import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Order

/-!
# Just the quantum things, second joint, part 10: Hermitian matrices (part 2)

Plain linear algebra. Let there be points `X z` of a cone and rules `Y c` of its dual, for `z`,
`c` in `ℂ^k`, both spanning, with `Y c (X z) = |1 + Σ z_j c_j|^2`. Then there is a linear
bijection onto the Hermitian matrices with `k + 1` rows that takes the cone onto the positive
semidefinite ones (`psd_of_frame`). -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace ComplexOrder MatrixOrder
open Matrix

namespace JustQuantum.Lists

section herm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the matrix `conj(u) u^T` of rank one -/
def R (u : n → ℂ) : selfAdjoint (Matrix n n ℂ) :=
  ⟨vecMulVec (star u) u, by
    rw [selfAdjoint.mem_iff]
    ext i j
    simp [vecMulVec_apply, star_apply, mul_comm]⟩

theorem R_apply (u : n → ℂ) (i j : n) : (R u : Matrix n n ℂ) i j = star (u i) * u j := rfl

theorem R_smul (a : ℂ) (u : n → ℂ) : R (a • u) = (Complex.normSq a) • R u := by
  ext i j
  have : ((Complex.normSq a • R u : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) i j
      = (Complex.normSq a : ℂ) * (star (u i) * u j) := by
    simp [R_apply]
  rw [this, R_apply, Complex.normSq_eq_conj_mul_self]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
  ring

theorem R_para (u v : n → ℂ) : R (u + v) + R (u - v) = (2 : ℝ) • R u + (2 : ℝ) • R v := by
  ext i j
  simp only [AddSubgroup.coe_add, Matrix.add_apply, selfAdjoint.val_smul, Matrix.smul_apply,
    R_apply,
    Pi.add_apply, Pi.sub_apply, star_add, star_sub, Complex.real_smul]
  push_cast
  ring

/-- `B* B` is a sum of matrices of rank one -/
theorem star_mul_eq_sum (B : Matrix n n ℂ) :
    star B * B = ((∑ i, R (B i) : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) := by
  ext i j
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [R_apply, Matrix.star_apply]

theorem R_top (S : Submodule ℝ (selfAdjoint (Matrix n n ℂ))) (hS : ∀ u, R u ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have hM : star (M : Matrix n n ℂ) = M := M.2
  have e1 : (4 : ℝ) • M = ∑ i, R (((M : Matrix n n ℂ) + 1) i) - ∑ i,
      R (((M : Matrix n n ℂ) - 1) i) := by
    apply Subtype.ext
    rw [AddSubgroup.coe_sub, ← star_mul_eq_sum, ← star_mul_eq_sum, selfAdjoint.val_smul,
      star_add, star_sub, hM, star_one]
    have : (4 : ℝ) • (M : Matrix n n ℂ) = (4 : ℕ) • (M : Matrix n n ℂ) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
    rw [this]
    noncomm_ring
  have e2 : M = (4 : ℝ)⁻¹ • ((4 : ℝ) • M) := by rw [smul_smul]; norm_num
  rw [e2, e1]
  exact S.smul_mem _ (S.sub_mem (S.sum_mem fun i _ => hS _) (S.sum_mem fun i _ => hS _))

/-- the trace form -/
noncomputable def trf (M : selfAdjoint (Matrix n n ℂ)) : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ where
  toFun P := (trace ((M : Matrix n n ℂ) * (P : Matrix n n ℂ))).re
  map_add' P Q := by simp [mul_add, trace_add]
  map_smul' a P := by simp [trace_smul]

theorem trf_comm (M P : selfAdjoint (Matrix n n ℂ)) : trf M P = trf P M := by
  simp only [trf, LinearMap.coe_mk, AddHom.coe_mk]; rw [trace_mul_comm]

theorem trf_R (M : selfAdjoint (Matrix n n ℂ)) (u : n → ℂ) :
    trf M (R u) = (star (star u) ⬝ᵥ ((M : Matrix n n ℂ) *ᵥ star u)).re := by
  simp only [trf, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, dotProduct, mulVec, R_apply, Finset.mul_sum,
    star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply]
  ring

theorem trf_R_R (a b : n → ℂ) : trf (R a) (R b) = Complex.normSq (∑ i, star (a i) * b i) := by
  have : (trace ((R a : Matrix n n ℂ) * (R b : Matrix n n ℂ)))
      = (Complex.normSq (∑ i, star (a i) * b i) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [trace, diag_apply, Matrix.mul_apply, R_apply, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, RCLike.star_def, Complex.conj_conj]
    ring
  simp only [trf, LinearMap.coe_mk, AddHom.coe_mk]
  rw [this, Complex.ofReal_re]

theorem trf_self (M : selfAdjoint (Matrix n n ℂ)) (h0 : trf M M = 0) : M = 0 := by
  have hM : star (M : Matrix n n ℂ) = M := M.2
  have e1 : trf M M = ∑ i, ∑ j, Complex.normSq ((M : Matrix n n ℂ) i j) := by
    simp only [trf, LinearMap.coe_mk, AddHom.coe_mk, trace, diag_apply, Matrix.mul_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (M : Matrix n n ℂ) j i = star ((M : Matrix n n ℂ) i j) := by
      conv_lhs => rw [← hM, star_apply]
    rw [this, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [e1] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).1 h0
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  simpa using Complex.normSq_eq_zero.1 h2

end herm

section cons

variable {k : ℕ}

abbrev Hk (k : ℕ) := selfAdjoint (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

theorem cons_form (u : Fin (k + 1) → ℂ) (h0 : u 0 ≠ 0) :
    u = u 0 • (Fin.cons 1 (fun j => u j.succ / u 0) : Fin (k + 1) → ℂ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    field_simp

theorem pos_R (L : Hk k →ₗ[ℝ] ℝ) (hL : ∀ z : Fin k → ℂ, 0 ≤ L (R (Fin.cons 1 z)))
    (u : Fin (k + 1) → ℂ) :
    0 ≤ L (R u) := by
  have step : ∀ v : Fin (k + 1) → ℂ, v 0 ≠ 0 → 0 ≤ L (R v) := by
    intro v hv
    rw [cons_form v hv, R_smul, map_smul, smul_eq_mul]
    exact mul_nonneg (Complex.normSq_nonneg _) (hL _)
  by_cases h0 : u 0 = 0
  · set e0 : Fin (k + 1) → ℂ := Fin.cons 1 0 with he0
    have b0 : 0 ≤ L (R e0) := hL 0
    by_contra hneg
    push Not at hneg
    set a := L (R u) with ha
    set b := L (R e0) with hb
    set ε : ℝ := Real.sqrt (-a / (2 * (b + 1))) with hε
    have hp : 0 < -a / (2 * (b + 1)) := div_pos (by linarith) (by linarith)
    have he : 0 < ε := Real.sqrt_pos.2 hp
    have he2 : ε ^ 2 = -a / (2 * (b + 1)) := Real.sq_sqrt hp.le
    have p1 := step (u + (ε : ℂ) • e0) (by simp [h0, he0, he.ne'])
    have p2 := step (u - (ε : ℂ) • e0) (by simp [h0, he0, he.ne'])
    have p3 := congrArg L (R_para u ((ε : ℂ) • e0))
    rw [R_smul, map_add, map_add, map_smul, map_smul, map_smul, Complex.normSq_ofReal] at p3
    simp only [smul_eq_mul, ← ha, ← hb] at p3
    have p4 : 0 ≤ a + ε ^ 2 * b := by nlinarith
    rw [he2] at p4
    have p5 : a + -a / (2 * (b + 1)) * b = a * ((b + 2) / (2 * (b + 1))) := by
      have : b + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [p5] at p4
    have p6 : 0 < (b + 2) / (2 * (b + 1)) := div_pos (by linarith) (by linarith)
    have p7 : a * ((b + 2) / (2 * (b + 1))) < 0 := mul_neg_of_neg_of_pos hneg p6
    linarith
  · exact step u h0

theorem pos_psd (L : Hk k →ₗ[ℝ] ℝ) (M : Hk k)
    (hM : (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).PosSemidef) (pos : ∀ u, 0 ≤ L (R u)) :
      0 ≤ L M := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have h1 : M = ∑ i, R (B i) := Subtype.ext (by rw [hB, star_mul_eq_sum])
  rw [h1, map_sum]
  exact Finset.sum_nonneg fun i _ => pos _

theorem psd_of_pos (M : Hk k) (pos : ∀ u, 0 ≤ trf M (R u)) :
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have herm : (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).IsHermitian := M.2
  refine ⟨herm, fun w => ?_⟩
  have h1 := pos (star w)
  rw [trf_R] at h1
  simp only [star_star] at h1
  have h2 := herm.im_star_dotProduct_mulVec_self w
  rw [RCLike.im_to_complex] at h2
  rw [Complex.nonneg_iff]
  exact ⟨h1, h2.symm⟩

theorem R_cons_top (S : Submodule ℝ (Hk k)) (hS : ∀ z : Fin k → ℂ, R (Fin.cons 1 z) ∈ S) :
    S = ⊤ := by
  have step : ∀ v : Fin (k + 1) → ℂ, v 0 ≠ 0 → R v ∈ S := by
    intro v hv
    rw [cons_form v hv, R_smul]
    exact S.smul_mem _ (hS _)
  refine R_top S fun u => ?_
  by_cases h0 : u 0 = 0
  · set e0 : Fin (k + 1) → ℂ := Fin.cons 1 0 with he0
    have p1 := step (u + e0) (by simp [h0, he0])
    have p2 := step (u - e0) (by simp [h0, he0])
    have p3 := R_para u e0
    have p4 : R u = (2 : ℝ)⁻¹ • (R (u + e0) + R (u - e0)) - R e0 := by
      rw [p3, smul_add, smul_smul, smul_smul]; norm_num
    rw [p4]
    exact S.sub_mem (S.smul_mem _ (S.add_mem p1 p2)) (hS 0)
  · exact step u h0

end cons

/-- **A frame gives the cone of positive matrices.** Let `C` be the set of all points at which no
rule of `C'` is below nought. Let there be points `X z` of `C` and rules `Y c` of `C'`, for all
`z` and `c` in `ℂ^k`, such that `Y c` gives at `X z` the number `|1 + Σ z_j c_j|^2`, that only
nought is orthogonal to all `X z`, and only nought to all `Y c`. Then there is a linear bijection
of the space onto the Hermitian matrices with `k + 1` rows which takes each `X z` to the matrix
`conj(u) u^T` with `u = (1, z)`, and `C` onto the positive semidefinite ones. -/
theorem psd_of_frame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {k : ℕ} {C C' : Set V} (dual : ∀ y, y ∈ C ↔ ∀ e ∈ C', 0 ≤ ⟪e, y⟫)
    (X Y : (Fin k → ℂ) → V) (hX : ∀ z, X z ∈ C) (hY : ∀ c, Y c ∈ C')
    (hXY : ∀ c z, ⟪Y c, X z⟫ = Complex.normSq (1 + ∑ j, z j * c j))
    (sX : ∀ g, (∀ z, ⟪g, X z⟫ = 0) → g = 0) (sY : ∀ y, (∀ c, ⟪Y c, y⟫ = 0) → y = 0) :
    ∃ Φ : V ≃ₗ[ℝ] Hk k, (∀ z, Φ (X z) = R (Fin.cons 1 z)) ∧
      ∀ y, y ∈ C ↔ (Φ y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).PosSemidef := by
  -- the values on the rules `Y c`
  let Θ : V →ₗ[ℝ] ((Fin k → ℂ) → ℝ) := LinearMap.pi fun c => (innerSL ℝ (Y c)).toLinearMap
  let Θ' : Hk k →ₗ[ℝ] ((Fin k → ℂ) → ℝ) := LinearMap.pi fun c => trf (R (Fin.cons 1 (star c)))
  have hΘ : ∀ y c, Θ y c = ⟪Y c, y⟫ := fun y c => rfl
  have hΘ' : ∀ M c, Θ' M c = trf (R (Fin.cons 1 (star c))) M := fun M c => rfl
  have match1 : ∀ z, Θ (X z) = Θ' (R (Fin.cons 1 z)) := by
    intro z; ext c
    rw [hΘ, hΘ', hXY, trf_R_R]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, star_one, one_mul, Fin.cons_succ, Pi.star_apply, star_star]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have inj' : LinearMap.ker Θ' = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro M hM
    have h1 : LinearMap.ker (trf M) = ⊤ := by
      refine R_cons_top _ fun z => ?_
      rw [LinearMap.mem_ker, trf_comm]
      have := congrFun hM (star z)
      rwa [hΘ', star_star] at this
    apply trf_self
    have : M ∈ LinearMap.ker (trf M) := by rw [h1]; trivial
    exact this
  obtain ⟨Λ, hΛ⟩ := Θ'.exists_leftInverse_of_injective inj'
  have hΛ' : ∀ M, Λ (Θ' M) = M := fun M => by
    have := congrArg (fun f : Hk k →ₗ[ℝ] Hk k => f M) hΛ
    simpa using this
  let Φ0 : V →ₗ[ℝ] Hk k := Λ ∘ₗ Θ
  have hΦX : ∀ z, Φ0 (X z) = R (Fin.cons 1 z) := fun z => by
    show Λ (Θ (X z)) = _
    rw [match1, hΛ']
  have spX : Submodule.span ℝ (Set.range X) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro g hg
    refine sX g fun z => ?_
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨z, rfl⟩)
  have key : ∀ y c, trf (R (Fin.cons 1 (star c))) (Φ0 y) = ⟪Y c, y⟫ := by
    intro y c
    have : (trf (R (Fin.cons 1 (star c)))) ∘ₗ Φ0 = (innerSL ℝ (Y c)).toLinearMap := by
      refine LinearMap.ext_on spX ?_
      rintro _ ⟨z, rfl⟩
      show trf _ (Φ0 (X z)) = ⟪Y c, X z⟫
      rw [hΦX]
      have := congrFun (match1 z) c
      rw [hΘ, hΘ'] at this
      exact this.symm
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f y) this
  have bij : Function.Bijective Φ0 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      refine sY y fun c => ?_
      rw [← key, hy, map_zero]
    · rw [← LinearMap.range_eq_top]
      exact R_cons_top _ fun z => ⟨X z, hΦX z⟩
  let Φ : V ≃ₗ[ℝ] Hk k := LinearEquiv.ofBijective Φ0 bij
  have hΦ : ∀ y, Φ y = Φ0 y := fun y => rfl
  refine ⟨Φ, fun z => hΦX z, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have pos : ∀ u, 0 ≤ trf (Φ y) (R u) := by
      refine pos_R _ fun z => ?_
      rw [trf_comm]
      have := key y (star z)
      rw [star_star] at this
      rw [hΦ, this]
      exact (dual y).1 hy _ (hY _)
    exact psd_of_pos _ pos
  · rw [dual]
    intro e he
    let L : Hk k →ₗ[ℝ] ℝ := (innerSL ℝ e).toLinearMap ∘ₗ Φ.symm.toLinearMap
    have hL : ∀ M, L M = ⟪e, Φ.symm M⟫ := fun M => rfl
    have pos : ∀ u, 0 ≤ L (R u) := by
      refine pos_R _ fun z => ?_
      have : Φ.symm (R (Fin.cons 1 z)) = X z := by
        rw [LinearEquiv.symm_apply_eq]; exact (hΦX z).symm
      rw [hL, this]
      exact (dual _).1 (hX z) e he
    have h1 := pos_psd L (Φ y) hy pos
    have h2 : L (Φ y) = ⟪e, y⟫ := by rw [hL, LinearEquiv.symm_apply_apply]
    rwa [h2] at h1

end JustQuantum.Lists
