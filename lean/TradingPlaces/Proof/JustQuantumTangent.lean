import TradingPlaces.Proof.JustQuantumDual
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Matrix.PosDef

/-!
# Just the quantum things, second joint, part 4: tangent maps (part 2)

A linear map `A` is *tangent* to the cone `C` if each rule that is nought at a way `x` is nought
at `A x`; by the flow lemma this is the same as: the motions of `A` keep the cone. Tangent maps
form a linear space that is closed under brackets. At a good ray `x`, with the rule `e1` that
belongs to it, the number `e1(A(B x))` is the same if `A` and `B` are traded; `e1(A(A x))` is not
below nought; and it is nought only if `A x` lies along `x`. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace Topology
open NormedSpace (exp)
open Filter

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V}

attribute [local instance] ratAlg

/-- The tangent maps of a cone. -/
def Tan (C C' : Set V) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {A | ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → ⟪e, A x⟫ = 0}
  add_mem' := by
    intro A B hA hB x hx e he h0
    rw [ContinuousLinearMap.add_apply, inner_add_right, hA x hx e he h0, hB x hx e he h0, add_zero]
  zero_mem' := by intro x _ e _ _; simp
  smul_mem' := by
    intro c A hA x hx e he h0
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, hA x hx e he h0, mul_zero]

theorem mem_Tan {A : V →L[ℝ] V} :
    A ∈ Tan C C' ↔ ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → ⟪e, A x⟫ = 0 := Iff.rfl

/-- The second derivative: if `L` is nought at `x` and at `A x`, then `L(exp(s A) x) / s^2` tends
to half of `L(A A x)`. -/
theorem lin_second (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V) (x : V) (h0 : L x = 0) (h1 : L (A x) = 0) :
    Tendsto (fun s : ℝ => L (exp (s • A) x) / s ^ 2) (𝓝[>] 0) (𝓝 (L (A (A x)) / 2)) := by
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => L (exp (s • A) x)) (L (exp (s • A) (A x))) s :=
    fun s => L.hasFDerivAt.comp_hasDerivAt s (flow_deriv A x s)
  have d2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := fun s => by
    simpa using hasDerivAt_pow 2 s
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall d1)
    (Eventually.of_forall d2) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_ne_zero two_ne_zero (ne_of_gt hs)
  · simpa [h0] using lin_lim L A x
  · have : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ))
    exact this.mono_left nhdsWithin_le_nhds
  · refine ((lin_slope L A (A x) h1).div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 0 := ne_of_gt hs
    field_simp

namespace TwoCones

variable (h : TwoCones C C')
include h

/-- A map is tangent if and only if its motions keep the cone. -/
theorem tan_iff {A : V →L[ℝ] V} : A ∈ Tan C C' ↔ Keeps C A :=
  ⟨fun hA => h.flow_zero hA, fun hA _ hx _ he h0 => h.zeroFlow hA hx he h0⟩

/-- Tangent maps are closed under brackets. -/
theorem tan_bracket {A B : V →L[ℝ] V} (hA : A ∈ Tan C C') (hB : B ∈ Tan C C') :
    A * B - B * A ∈ Tan C C' := by
  intro x hx e he h0
  have hd1 : HasDerivAt (fun s : ℝ => exp ((-s) • A) x) (-(A x)) 0 := by
    have h3 := (flow_deriv A x (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def, NormedSpace.exp_zero] using h3
  have hd2 := (B.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd1)
  have hd3 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0).clm_apply hd2
  have hd4 := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd3
  have hz : ((innerSL ℝ e) ∘ fun s : ℝ => (exp (s • A)) ((B ∘ fun s : ℝ => exp ((-s) • A) x) s))
      = fun _ => 0 := by
    funext s
    exact h.zeroFlow (keeps_conj (h.tan_iff.1 hA) (h.tan_iff.1 hB) s) hx he h0
  rw [hz] at hd4
  have h5 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hd4
  have h6 : (innerSL ℝ e) (A (B x) - B (A x)) = 0 := by
    rw [h5]
    simp [NormedSpace.exp_zero, sub_eq_add_neg]
  simpa using h6

/-- `e(A(B x)) = e(B(A x))` for tangent maps and a rule that is nought at `x`. -/
theorem tan_symm {A B : V →L[ℝ] V} (hA : A ∈ Tan C C') (hB : B ∈ Tan C C') {x e : V} (hx : x ∈ C)
    (he : e ∈ C') (h0 : ⟪e, x⟫ = 0) : ⟪e, A (B x)⟫ = ⟪e, B (A x)⟫ := by
  have := h.tan_bracket hA hB x hx e he h0
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, inner_sub_right] at this
  linarith

/-- `e(A(A x))` is not below nought, for a tangent map `A` and a rule `e` that is nought at the
way `x`. -/
theorem tan_nonneg {A : V →L[ℝ] V} (hA : A ∈ Tan C C') {x e : V} (hx : x ∈ C) (he : e ∈ C')
    (h0 : ⟪e, x⟫ = 0) : 0 ≤ ⟪e, A (A x)⟫ := by
  have l := lin_second (innerSL ℝ e) A x (by simpa using h0) (by simpa using hA x hx e he h0)
  have := ge_of_tendsto l (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_nonneg (by simpa using h.nn (h.tan_iff.1 hA s x hx) he) (by positivity))
  simp only [innerSL_apply_apply] at this
  linarith

/-- **The rule that belongs to a good ray sees each true tangent direction.** Let `x` be a good
ray, `f0` and `e1` the rules that belong to it, and `A` tangent. If `e1(A(A x)) = 0`, then `A x`
lies along `x`: each `k` that is nought at `x` is nought at `A x`. -/
theorem tan_only {A : V →L[ℝ] V} (hA : A ∈ Tan C C') {x f0 e1 : V} (hx : x ∈ C) (he : ⟪e1, x⟫ = 0)
    (hm : e1 ∈ C') (hk : ∀ k, ⟪k, x⟫ = 0 → ∃ M : ℝ, ∀ σ : ℝ, f0 + σ • k + (M * σ ^ 2) • e1 ∈ C')
    (h0 : ⟪e1, A (A x)⟫ = 0) {k : V} (hk0 : ⟪k, x⟫ = 0) : ⟪k, A x⟫ = 0 := by
  obtain ⟨M, hM⟩ := hk k hk0
  have key : ∀ τ : ℝ, 0 ≤ ⟪f0, x⟫ + τ * ⟪k, A x⟫ := by
    intro τ
    have l1 := lin_lim (innerSL ℝ f0) A x
    have l2 := (lin_slope (innerSL ℝ k) A x (by simpa using hk0)).const_mul τ
    have l3 := (lin_second (innerSL ℝ e1) A x (by simpa using he)
      (by simpa using hA x hx e1 hm he)).const_mul (M * τ ^ 2)
    have l := (l1.add l2).add l3
    simp only [innerSL_apply_apply, h0, zero_div, mul_zero, add_zero] at l
    refine ge_of_tendsto l ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := ne_of_gt hs
    have := h.nn (h.tan_iff.1 hA s x hx) (hM (τ / s))
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left] at this
    simp only [RCLike.conj_to_real] at this
    refine le_of_le_of_eq this ?_
    field_simp
  by_contra hne
  have := key (-(⟪f0, x⟫ + 1) / ⟪k, A x⟫)
  rw [div_mul_cancel₀ _ hne] at this
  linarith

end TwoCones
end JustQuantum.Lists
