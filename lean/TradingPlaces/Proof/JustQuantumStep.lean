import TradingPlaces.Proof.JustQuantumFrame
import TradingPlaces.Proof.JustQuantumTensor
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Just the quantum things, second joint, part 15: the last step (part 2)

What is proved: the claim of the second joint for a space with a scalar product
(`half_trade_is_quantum`), if the first joint holds. The frame gives the bijection onto the
Hermitian matrices, and the form of `J` on the points of the frame is compared, entry by entry,
with conjugation by `(1 - i S)/√2`. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace TensorProduct Kronecker ComplexOrder
open Matrix

namespace JustQuantum.Lists

section swaps

variable {n : Type*} [Fintype n] [DecidableEq n]
theorem Sw_mul (M : Matrix (n × n) (n × n) ℂ) (p q : n × n) : (Sw n * M) p q = M p.swap q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.swap]
  · simp [Sw]
  · intro r _ hr
    simp [Sw, hr.symm]
  · simp

theorem mul_Sw (M : Matrix (n × n) (n × n) ℂ) (p q : n × n) : (M * Sw n) p q = M p q.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q.swap]
  · simp [Sw]
  · intro r _ hr
    have : r.swap ≠ q := by rintro rfl; exact hr (by simp)
    simp [Sw, this]
  · simp

omit [Fintype n] in
theorem Sw_H : (Sw n)ᴴ = Sw n := by
  ext p q
  have : q.swap = p ↔ p.swap = q := by
    constructor <;> rintro rfl <;> simp
  simp only [Matrix.conjTranspose_apply, Sw, this]
  split_ifs <;> simp

omit [Fintype n] in
theorem Uh_H :
    (Uh n)ᴴ = ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : Matrix (n × n) (n × n) ℂ) + Complex.I • Sw n) := by
  rw [Uh, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Sw_H]
  simp only [star_inv₀, RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul,
    sub_neg_eq_add]

/-- the entries of `U M U*` -/
theorem conj_entry (M : Matrix (n × n) (n × n) ℂ) (p q : n × n) :
    (Uh n * M * (Uh n)ᴴ) p q
      = 2⁻¹ * (M p q + M p.swap q.swap + Complex.I * (M p q.swap - M p.swap q)) := by
  have e1 : Uh n * M * (Uh n)ᴴ = (2⁻¹ : ℂ) • (M + Sw n * M * Sw n
      + Complex.I • (M * Sw n - Sw n * M)) := by
    have hs : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Uh_H, Uh, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hs]
    congr 1
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.I_mul_I, smul_sub, neg_smul, one_smul]
    abel
  rw [e1]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, mul_Sw, Sw_mul]

end swaps

theorem mat_tmul {W : Type*} [AddCommGroup W] [Module ℝ W] {N : ℕ}
    (Φ : W ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) (y y' : W) (p q : Fin N × Fin N) :
    mat Φ (y ⊗ₜ y') p q
      = (Φ y : Matrix (Fin N) (Fin N) ℂ) p.1 q.1 * (Φ y' : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 := by
  simp [mat, Matrix.kroneckerMap_apply]
/-- the identity behind the last step -/
theorem last_step (vi vj vk vl di dj dk dl wi wj ei ej : ℂ) (hwi : wi = star vi)
    (hwj : wj = star vj)
    (hei : ei = star di) (hej : ej = star dj) :
    2⁻¹ * ((star vi * vk) * (star (vj + dj) * (vl + dl)) + (star (vi + di) * (vk + dk)) *
      (star vj * vl)
      + (star vi * vk) * (2⁻¹ * (star (vj - Complex.I * dj) * (vl - Complex.I * dl)
          - star (vj + Complex.I * dj) * (vl + Complex.I * dl)))
      - (2⁻¹ * (star (vi - Complex.I * di) * (vk - Complex.I * dk)
          - star (vi + Complex.I * di) * (vk + Complex.I * dk))) * (star vj * vl)
      + 2⁻¹ * ((2⁻¹ * (star (vi + di) * (vk + dk) - star (vi - di) * (vk - dk)))
          * (2⁻¹ * (star (vj - Complex.I * dj) * (vl - Complex.I * dl)
            - star (vj + Complex.I * dj) * (vl + Complex.I * dl)))
        - (2⁻¹ * (star (vi - Complex.I * di) * (vk - Complex.I * dk)
            - star (vi + Complex.I * di) * (vk + Complex.I * dk)))
          * (2⁻¹ * (star (vj + dj) * (vl + dl) - star (vj - dj) * (vl - dl)))))
    = 2⁻¹ * ((star vi * vk) * (star (vj + dj) * (vl + dl))
      + (star vj * vl) * (star (vi + di) * (vk + dk))
      + Complex.I * ((star vi * vl) * (star (vj + dj) * (vk + dk))
        - (star vj * vk) * (star (vi + di) * (vl + dl)))) := by
  simp only [star_add, star_sub, star_mul', RCLike.star_def, Complex.conj_I]
  simp only [RCLike.star_def] at hwi hwj hei hej
  rw [← hwi, ← hwj, ← hei, ← hej]
  ring

/-- **The claim, in a space with a scalar product.** Let the first joint hold, for good rules at
least. Let `C` be a proper cone in a real space `V` with a scalar product, of finite dimension two
or more, `F` a set of rules that tells all, and `T` a half trade with this list. Then for some
`N ≥ 2` there is a linear bijection of `V` onto the Hermitian `N` by `N` matrices which takes `C`
onto the positive semidefinite ones and `T` to conjugation by `(1 - i S)/√2`. -/
theorem half_trade_is_quantum (one_zero : OneZeroGood) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V} (hC : IsProperCone C)
    (h2 : 2 ≤ Module.finrank ℝ V) {F : Set (V →ₗ[ℝ] ℝ)} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V}
    (hT : HalfTradeWithList C F T) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ Φ : V ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ),
      (∀ y, y ∈ C ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef) ∧
      ∀ w, mat Φ (T w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ := by
  have nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨J, J', hJ, hform⟩ := list_of_half_trade hC hT
  obtain ⟨k, Φ, X, hΦ, hX, hJX⟩ := (data_of_list one_zero hJ h2).frame
  refine ⟨k + 1, two_le Φ h2, Φ, hΦ, ?_⟩
  have spX : Submodule.span ℝ (Set.range X) = ⊤ := by
    have h1 : (Submodule.span ℝ (Set.range X)).map Φ.toLinearMap = ⊤ :=
      R_cons_top _ fun z => ⟨X z, Submodule.subset_span ⟨z, rfl⟩, hX z⟩
    have h3 := congrArg (Submodule.comap Φ.toLinearMap) h1
    rwa [Submodule.comap_map_eq_of_injective Φ.injective, Submodule.comap_top] at h3
  let A : V ⊗[ℝ] V →ₗ[ℝ] Matrix (Fin (k + 1) × Fin (k + 1)) (Fin (k + 1) × Fin (k + 1)) ℂ :=
    mat Φ ∘ₗ T
  let B : V ⊗[ℝ] V →ₗ[ℝ] Matrix (Fin (k + 1) × Fin (k + 1)) (Fin (k + 1) × Fin (k + 1)) ℂ :=
    { toFun := fun w => Uh (Fin (k + 1)) * mat Φ w * (Uh (Fin (k + 1)))ᴴ
      map_add' := fun a b => by rw [map_add, mul_add, add_mul]
      map_smul' := fun r a => by
        rw [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have AB : A = B := by
    refine TensorProduct.ext ?_
    refine LinearMap.ext_on spX ?_
    rintro _ ⟨z, rfl⟩
    refine LinearMap.ext_on spX ?_
    rintro _ ⟨z', rfl⟩
    show mat Φ (T (X z ⊗ₜ X z')) = Uh (Fin (k + 1)) * mat Φ (X z ⊗ₜ X z') * (Uh (Fin (k + 1)))ᴴ
    obtain ⟨d, rfl⟩ : ∃ d, z' = z + d := ⟨z' - z, by abel⟩
    obtain ⟨a, ha⟩ : ∃ a, a = (2⁻¹ : ℝ) • (X (z + d) - X (z - d)) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (2⁻¹ : ℝ) • (X (z - Complex.I • d) - X (z + Complex.I • d)) :=
      ⟨_, rfl⟩
    have e1 : T (X z ⊗ₜ X (z + d)) = (2⁻¹ : ℝ) • (X z ⊗ₜ X (z + d) + X (z + d) ⊗ₜ X z
        + X z ⊗ₜ b - b ⊗ₜ X z + (2⁻¹ : ℝ) • (a ⊗ₜ b - b ⊗ₜ a)) := by
      refine tens_ext fun g l => ?_
      have h4 := hJX z d g l a b ha hb
      have h5 := hform (X z) (X (z + d)) g l
      simp only [map_smul, map_add, map_sub, pairing_tmul, ip_apply, smul_eq_mul]
      linarith
    rw [e1]
    ext p q
    rw [conj_entry]
    simp only [map_smul, map_add, map_sub, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      mat_tmul, Prod.fst_swap, Prod.snd_swap]
    -- the points of the frame
    set v : Fin (k + 1) → ℂ := Fin.cons 1 z with hv
    set δ : Fin (k + 1) → ℂ := Fin.cons 0 d with hδ
    have c0 : ∀ i j, (Φ (X z) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j = star (v i) * v j :=
      fun i j => by rw [hX, R_apply]
    have cp : ∀ (c : ℂ) i, (Fin.cons 1 (z + c • d) : Fin (k + 1) → ℂ) i = v i + c * δ i := by
      intro c i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hv, hδ]
    have cm : ∀ (c : ℂ) i, (Fin.cons 1 (z - c • d) : Fin (k + 1) → ℂ) i = v i - c * δ i := by
      intro c i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hv, hδ]
    have c1 : ∀ i j, (Φ (X (z + d)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j
        = star (v i + δ i) * (v j + δ j) := fun i j => by
      have := cp 1
      simp only [one_smul, one_mul] at this
      rw [hX, R_apply, this, this]
    have c2 : ∀ i j, (Φ (X (z - d)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j
        = star (v i - δ i) * (v j - δ j) := fun i j => by
      have := cm 1
      simp only [one_smul, one_mul] at this
      rw [hX, R_apply, this, this]
    have c3 : ∀ i j, (Φ (X (z - Complex.I • d)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j
        = star (v i - Complex.I * δ i) * (v j - Complex.I * δ j) := fun i j => by
      rw [hX, R_apply, cm, cm]
    have c4 : ∀ i j, (Φ (X (z + Complex.I • d)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j
        = star (v i + Complex.I * δ i) * (v j + Complex.I * δ j) := fun i j => by
      rw [hX, R_apply, cp, cp]
    have ea : ∀ i j, (Φ a : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j
        = 2⁻¹ * (star (v i + δ i) * (v j + δ j) - star (v i - δ i) * (v j - δ j)) := fun i j => by
      rw [ha, map_smul, map_sub, selfAdjoint.val_smul, AddSubgroup.coe_sub, Matrix.smul_apply,
        Matrix.sub_apply, c1, c2, Complex.real_smul]
      push_cast; ring
    have eb : ∀ i j, (Φ b : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j
        = 2⁻¹ * (star (v i - Complex.I * δ i) * (v j - Complex.I * δ j)
          - star (v i + Complex.I * δ i) * (v j + Complex.I * δ j)) := fun i j => by
      rw [hb, map_smul, map_sub, selfAdjoint.val_smul, AddSubgroup.coe_sub, Matrix.smul_apply,
        Matrix.sub_apply, c3, c4, Complex.real_smul]
      push_cast; ring
    simp only [c0, c1, ea, eb, Complex.real_smul]
    have := last_step (v p.1) (v p.2) (v q.1) (v q.2) (δ p.1) (δ p.2) (δ q.1) (δ q.2) _ _ _ _
      rfl rfl rfl rfl
    push_cast
    rw [← this]
  intro w
  exact congrArg (fun L : V ⊗[ℝ] V →ₗ[ℝ] Matrix (Fin (k + 1) × Fin (k + 1))
    (Fin (k + 1) × Fin (k + 1)) ℂ
    => L w) AB

end JustQuantum.Lists
