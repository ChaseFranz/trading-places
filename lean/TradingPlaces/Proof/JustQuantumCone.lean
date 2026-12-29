import TradingPlaces.Proof.JustQuantumPairs
import TradingPlaces.Proof.JustQuantumMatrices
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Just the quantum things, second joint, part 11: the cone (part 2)

What is proved: a cone with `Data` is the cone of positive semidefinite Hermitian matrices
(`Data.psd`). The quarter turn makes the tangent directions at a good ray a complex space `ℂ^k`,
and the points and rules of `JustQuantumPairs.lean` are a frame as `psd_of_frame` wants it. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace ComplexOrder
open NormedSpace (exp)

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V} {J J' : Four V}

/-- the part of `T` on which `e` vanishes -/
noncomputable def Ed (J : Four V) (x e : V) : Submodule ℝ V :=
    T J x ⊓ LinearMap.ker (innerSL ℝ e).toLinearMap

theorem mem_Ed {x e t : V} : t ∈ Ed J x e ↔ t ∈ T J x ∧ ⟪e, t⟫ = 0 := by
  simp [Ed, Submodule.mem_inf, LinearMap.mem_ker]

/-- a real space with a quarter turn is `ℂ^k` -/
theorem complex_frame {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] (K : E →ₗ[ℝ] E)
    (hK : ∀ t, K (K t) = -t) :
    ∃ (k : ℕ) (b : (Fin k → ℂ) ≃ₗ[ℝ] E), ∀ z, b (Complex.I • z) = K (b z) := by
  have hK' : (K : Module.End ℝ E) * K = -1 := by ext t; simpa using hK t
  let f : ℂ →ₐ[ℝ] Module.End ℝ E := Complex.liftAux K hK'
  let : Module ℂ E := Module.compHom E f.toRingHom
  have sm : ∀ (z : ℂ) (t : E), z • t = f z t := fun _ _ => rfl
  have : IsScalarTower ℝ ℂ E := IsScalarTower.of_algebraMap_smul fun r t => by
    rw [sm, AlgHom.commutes]; rfl
  have : Module.Finite ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let b : (Fin (Module.finrank ℂ E) → ℂ) ≃ₗ[ℂ] E := (Module.finBasis ℂ E).equivFun.symm
  refine ⟨_, b.restrictScalars ℝ, fun z => ?_⟩
  have e1 : b (Complex.I • z) = Complex.I • b z := map_smul _ _ _
  have e2 : f Complex.I = K := Complex.liftAux_apply_I K hK'
  show b (Complex.I • z) = K (b z)
  rw [e1, sm, e2]

namespace Data

variable (h : Data C C' J J') {x e : V} (p : Pair C C' x e)
include h p

theorem K_Ed {t : V} (ht : t ∈ Ed J x e) : D J x e t ∈ Ed J x e :=
  mem_Ed.2 ⟨h.K_mem p (mem_Ed.1 ht).1, h.eK t⟩

theorem KK_Ed {t : V} (ht : t ∈ Ed J x e) : D J x e (D J x e t) = - t := by
  rw [h.KK p (mem_Ed.1 ht).1, (mem_Ed.1 ht).2, zero_smul, add_zero]

/-- every functional on `E` is given by a rule in `E'` -/
theorem exists_rule (φ : Ed J x e →ₗ[ℝ] ℝ) :
    ∃ η ∈ Ed J' e x, ∀ t : Ed J x e, ⟪η, (t : V)⟫ = φ t := by
  let KE : Ed J x e →ₗ[ℝ] Ed J x e := (D J x e).toLinearMap.restrict fun t ht => h.K_Ed p ht
  have hKE : ∀ t : Ed J x e, ((KE t : Ed J x e) : V) = D J x e t := fun t => rfl
  have hKK : ∀ t : Ed J x e, KE (KE t) = -t := fun t => Subtype.ext (by
    rw [hKE, hKE, h.KK_Ed p t.2]; rfl)
  let k : Ed J x e := (InnerProductSpace.toDual ℝ (Ed J x e)).symm
    (LinearMap.toContinuousLinearMap (φ ∘ₗ KE))
  have hk : ∀ s : Ed J x e, ⟪(k : V), (s : V)⟫ = φ (KE s) := by
    intro s
    rw [← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨D J' k x e, mem_Ed.2 ⟨h.swap.D_mem p.swap _ _, ?_⟩, fun t => ?_⟩
  · rw [h.inner_D', h.self]
  · rw [real_inner_comm, h.inner_D', h.skew, h.form p (mem_Ed.1 t.2).1, p.one, h.eK, ← hKE, hk, hKK,
      map_neg]
    ring

/-- a rule in `E'` which vanishes on `E` is zero -/
theorem rule_zero {η : V} (hη : η ∈ Ed J' e x) (h0 : ∀ t ∈ Ed J x e, ⟪η, t⟫ = 0) : η = 0 := by
  have h1 : D J' e x η = 0 := by
    refine inner_ext' fun k => ?_
    have m : D J k e x ∈ Ed J x e := mem_Ed.2 ⟨h.D_mem p k e, by rw [inner_D, h.self']⟩
    have h2 := h0 _ m
    rw [inner_D, ← h.tr, h.swap.skew, h.swap.form p.swap (mem_Ed.1 hη).1, h.swap.eK,
      p.swap.one] at h2
    rw [inner_zero_right]
    linarith
  have h2 := h.swap.KK_Ed p.swap hη
  rw [h1, map_zero] at h2
  exact neg_eq_zero.1 h2.symm

/-- the points `x_t`, `t ∈ E`, span -/
theorem points_span {g : V} (hg : ∀ t ∈ Ed J x e, ⟪g, exp (D J t e) x⟫ = 0) : g = 0 := by
  have P : ∀ t ∈ Ed J x e,
      ⟪g, x⟫ - ⟪g, D J x e t⟫ + 2⁻¹ * ⟪g, D J t e (D J t e x)⟫ = 0 := by
    intro t ht
    have := hg t ht
    rwa [h.point_eq p (mem_Ed.1 ht).2, inner_add_right, inner_sub_right, inner_smul_right] at this
  have dn : ∀ t : V, D J (-t) e = - D J t e := by
    intro t
    ext v
    refine inner_ext' fun g => ?_
    rw [inner_D]
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right, inner_D, map_neg]
  have d0 : D J 0 e = 0 := by
    ext v
    refine inner_ext' fun g => ?_
    rw [inner_D]; simp
  have g0 : ⟪g, x⟫ = 0 := by
    have := P 0 (Submodule.zero_mem _)
    simpa [d0] using this
  have Q : ∀ t ∈ Ed J x e, ⟪g, D J x e t⟫ = 0 ∧ ⟪g, D J t e (D J t e x)⟫ = 0 := by
    intro t ht
    have a := P t ht
    have b := P (-t) (Submodule.neg_mem _ ht)
    rw [dn] at b
    simp only [ContinuousLinearMap.neg_apply, map_neg, inner_neg_right, neg_neg] at b
    constructor <;> linarith
  refine h.span p g0 (fun t ht t0 => ?_) (fun t ht t0 => (Q t (mem_Ed.2 ⟨ht, t0⟩)).2)
  have m := mem_Ed.2 ⟨ht, t0⟩
  have := (Q _ (h.K_Ed p m)).1
  rw [h.KK_Ed p m, inner_neg_right] at this
  linarith

omit p in
/-- **The cone.** If a cone in a space with more than one point has `Data`, then for some `k`
there is a linear bijection of the space onto the Hermitian matrices with `k + 1` rows which takes
the cone onto the positive semidefinite ones. -/
theorem psd [Nontrivial V] : ∃ (k : ℕ) (Φ : V ≃ₗ[ℝ] Hk k),
    ∀ y, y ∈ C ↔ (Φ y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).PosSemidef := by
  obtain ⟨x, e, p⟩ := h.exists_pair
  let KE : Ed J x e →ₗ[ℝ] Ed J x e := (D J x e).toLinearMap.restrict fun t ht => h.K_Ed p ht
  have hKE : ∀ t : Ed J x e, ((KE t : Ed J x e) : V) = D J x e t := fun t => rfl
  have hKK : ∀ t : Ed J x e, KE (KE t) = -t := fun t => Subtype.ext (by
    rw [hKE, hKE, h.KK_Ed p t.2]; rfl)
  obtain ⟨k, b, hb⟩ := complex_frame KE hKK
  -- the functional that belongs to `c`
  let φ : (Fin k → ℂ) → (Ed J x e →ₗ[ℝ] ℝ) := fun c =>
    { toFun := fun t => -2 * (∑ j, b.symm t j * c j).re
      map_add' := by
        intro s t
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]
        ring
      map_smul' := by
        intro r t
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul,
          mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul]
        ring }
  have hφ : ∀ c z, φ c (b z) = -2 * (∑ j, z j * c j).re := by
    intro c z
    show -2 * (∑ j, b.symm (b z) j * c j).re = _
    rw [LinearEquiv.symm_apply_apply]
  have hφK : ∀ c z, φ c (KE (b z)) = 2 * (∑ j, z j * c j).im := by
    intro c z
    rw [← hb, hφ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Complex.I_mul_re]
    ring
  choose η hη hηt using fun c => h.exists_rule p (φ c)
  -- every rule in `E'` belongs to some `c`
  have onto : ∀ η0 ∈ Ed J' e x, ∃ c, η c = η0 := by
    intro η0 h0
    let ψ : (Fin k → ℂ) →ₗ[ℝ] ℝ :=
      (innerSL ℝ η0).toLinearMap ∘ₗ (Ed J x e).subtype ∘ₗ b.toLinearMap
    have hψ : ∀ z, ψ z = ⟪η0, ((b z : Ed J x e) : V)⟫ := fun z => rfl
    let c : Fin k → ℂ := fun j => ⟨-(1/2) * ψ (Pi.single j 1), (1/2) * ψ (Pi.single j Complex.I)⟩
    refine ⟨c, ?_⟩
    have e1 : ∀ z, ψ z = φ c (b z) := by
      intro z
      have e2 : z = ∑ j, ((z j).re • (Pi.single j (1 : ℂ) : Fin k → ℂ)
          + (z j).im • (Pi.single j Complex.I : Fin k → ℂ)) := by
        conv_lhs => rw [← Finset.univ_sum_single z]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
        congr 1
        simp only [Complex.real_smul, mul_one]
        exact (Complex.re_add_im (z j)).symm
      rw [hφ]
      conv_lhs => rw [e2]
      rw [map_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_smul, map_smul, Complex.mul_re]
      simp only [smul_eq_mul, c]
      ring
    refine sub_eq_zero.1 (h.rule_zero p (Submodule.sub_mem _ (hη c) h0) fun t ht => ?_)
    rw [inner_sub_left, hηt c ⟨t, ht⟩]
    have e3 := e1 (b.symm ⟨t, ht⟩)
    rw [LinearEquiv.apply_symm_apply, hψ, LinearEquiv.apply_symm_apply] at e3
    rw [← e3, sub_self]
  obtain ⟨Φ, -, hΦ⟩ := psd_of_frame (k := k) h.dual
    (fun z => exp (D J (b z : V) e) x) (fun c => exp (D J' (η c) x) e)
    (fun z => h.point_mem p.mem _) (fun c => h.swap.point_mem p.mem' _)
    (fun c z => by
      have m1 := mem_Ed.1 (b z).2
      have m2 := mem_Ed.1 (hη c)
      rw [h.pairing p m1.1 m1.2 m2.1 m2.2, hηt, ← hKE, hηt, hφ, hφK, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      ring)
    (fun g hg => h.points_span p fun t ht => by
      have := hg (b.symm ⟨t, ht⟩)
      simpa only [LinearEquiv.apply_symm_apply] using this)
    (fun y hy => h.swap.points_span p.swap fun η0 h0 => by
      obtain ⟨c, rfl⟩ := onto η0 h0
      rw [real_inner_comm]; exact hy c)
  exact ⟨k, Φ, hΦ⟩

end Data

/-- one by one Hermitian matrices are the reals -/
theorem two_le {k : ℕ} (Φ : V ≃ₗ[ℝ] Hk k) (h2 : 2 ≤ Module.finrank ℝ V) : 2 ≤ k + 1 := by
  by_contra hk
  obtain rfl : k = 0 := by omega
  let L : Hk 0 →ₗ[ℝ] ℝ :=
    { toFun := fun M => ((M : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re
      map_add' := by intro a b; simp
      map_smul' := by intro r a; simp }
  have hL : Function.Injective (L ∘ₗ Φ.toLinearMap) := by
    rw [LinearMap.coe_comp]
    refine Function.Injective.comp ?_ Φ.injective
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M hM
    have hs : star (M : Matrix (Fin 1) (Fin 1) ℂ) = M := M.2
    have h1 : star ((M : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = (M : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      conv_rhs => rw [← hs]
      rfl
    have h3 : ((M : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := by
      have := congrArg Complex.im h1
      simp only [RCLike.star_def, Complex.conj_im] at this
      linarith
    ext i j
    fin_cases i; fin_cases j
    exact Complex.ext hM h3
  have := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_self] at this
  omega

end JustQuantum.Lists
