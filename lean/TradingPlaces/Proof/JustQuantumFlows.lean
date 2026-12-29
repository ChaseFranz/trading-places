import TradingPlaces.Proof.JustQuantumAlgebra
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Just the quantum things, second joint, part 2: motions and good rays (part 2)

First, simple facts on the one-parameter group `exp(s A)` of a linear map `A`. Then *good* rays: a
ray `x` of `C` is good if there are a rule `f0` that is not nought at `x` and a rule `e1` that is
nought at `x` such that the rules `f0 + s k + M s^2 e1` stay rules for all `s`, for each `k` that
is nought at `x` and some `M`. Good rays go to good rays under the motions that keep `C`. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace Topology
open NormedSpace (exp)
open Filter

namespace JustQuantum.Lists


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- the rational scalars, needed by the library's laws for `exp` -/
noncomputable local instance ratAlg : NormedAlgebra ℚ (V →L[ℝ] V) :=
  NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)

section flows

theorem flow_deriv (A : V →L[ℝ] V) (x : V) (s : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) x) (exp (s • A) (A x)) s := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A s
  have := h.clm_apply (hasDerivAt_const s x)
  simpa using this

theorem flow_zero (A : V →L[ℝ] V) (x : V) : exp ((0 : ℝ) • A) x = x := by
  simp [NormedSpace.exp_zero]

theorem flow_deriv0 (A : V →L[ℝ] V) (x : V) :
    HasDerivAt (fun s : ℝ => exp (s • A) x) (A x) 0 := by
  have := flow_deriv A x 0
  rwa [flow_zero] at this

theorem flow_mul (A : V →L[ℝ] V) (a b : ℝ) : exp (a • A) * exp (b • A) = exp ((a + b) • A) := by
  rw [add_smul, NormedSpace.exp_add_of_commute]
  exact ((Commute.refl A).smul_left a).smul_right b

theorem flow_inv (A : V →L[ℝ] V) (s : ℝ) : exp (s • A) * exp ((-s) • A) = 1 := by
  rw [flow_mul]; simp [NormedSpace.exp_zero]

theorem flow_inv' (A : V →L[ℝ] V) (s : ℝ) : exp ((-s) • A) * exp (s • A) = 1 := by
  rw [flow_mul]; simp [NormedSpace.exp_zero]

theorem flow_inv_apply (A : V →L[ℝ] V) (s : ℝ) (x : V) : exp ((-s) • A) (exp (s • A) x) = x := by
  have := congrArg (fun B : V →L[ℝ] V => B x) (flow_inv' A s)
  simpa using this

theorem flow_inv_apply' (A : V →L[ℝ] V) (s : ℝ) (x : V) : exp (s • A) (exp ((-s) • A) x) = x := by
  have := congrArg (fun B : V →L[ℝ] V => B x) (flow_inv A s)
  simpa using this

/-- the flow of a conjugate -/
theorem keeps_conj {C : Set V} {A B : V →L[ℝ] V} (hA : Keeps C A) (hB : Keeps C B) (s : ℝ) :
    Keeps C (exp (s • A) * B * exp ((-s) • A)) := by
  intro r z hz
  let u : (V →L[ℝ] V)ˣ := ⟨exp (s • A), exp ((-s) • A), flow_inv A s, flow_inv' A s⟩
  have e1 : r • (exp (s • A) * B * exp ((-s) • A)) = (u : V →L[ℝ] V) * (r • B) * ↑u⁻¹ := by
    simp [u]
  rw [e1, NormedSpace.exp_units_conj]
  exact hA s _ (hB r _ (hA (-s) z hz))

theorem lin_lim (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V) (x : V) :
    Tendsto (fun s : ℝ => L (exp (s • A) x)) (𝓝[>] 0) (𝓝 (L x)) := by
  have h1 := (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (flow_deriv0 A x)).continuousAt.tendsto
  have h2 : (L ∘ fun s : ℝ => exp (s • A) x) 0 = L x := by simp [NormedSpace.exp_zero]
  rw [h2] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem lin_slope (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V) (x : V) (h0 : L x = 0) :
    Tendsto (fun s : ℝ => s⁻¹ * L (exp (s • A) x)) (𝓝[>] 0) (𝓝 (L (A x))) := by
  have h1 := (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (flow_deriv0 A x)).tendsto_slope_zero_right
  refine h1.congr fun s => ?_
  simp [NormedSpace.exp_zero, h0]

end flows

/-- Good rays. -/
def Good (C' : Set V) (x : V) : Prop :=
  ∃ f0 e1 : V, 0 < ⟪f0, x⟫ ∧ ⟪e1, x⟫ = 0 ∧ e1 ∈ C' ∧
    ∀ k, ⟪k, x⟫ = 0 → ∃ M : ℝ, ∀ σ : ℝ, f0 + σ • k + (M * σ ^ 2) • e1 ∈ C'

theorem good_smul {C' : Set V} {x : V} (hg : Good C' x) {c : ℝ} (hc : 0 < c) : Good C' (c • x) := by
  obtain ⟨f0, e1, a, b, m, k⟩ := hg
  refine ⟨f0, e1, ?_, ?_, m, ?_⟩
  · rw [inner_smul_right]; positivity
  · rw [inner_smul_right, b, mul_zero]
  · intro g hg
    rw [inner_smul_right] at hg
    exact k g ((mul_eq_zero.1 hg).resolve_left hc.ne')

namespace TwoCones

variable {C C' : Set V} (h : TwoCones C C')
include h

/-- If the motions of `A` keep the cone, then a rule that is nought at `x` is nought at `A x`. -/
theorem zeroFlow {A : V →L[ℝ] V} (hA : Keeps C A) {x e : V} (hx : x ∈ C) (he : e ∈ C')
    (h0 : ⟪e, x⟫ = 0) : ⟪e, A x⟫ = 0 := by
  have hd := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (flow_deriv0 A x)
  have hm : IsLocalMin ((innerSL ℝ e) ∘ fun s : ℝ => exp (s • A) x) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    simp only [Function.comp, JustQuantum.Lists.flow_zero, innerSL_apply_apply, h0]
    exact (h.dual _).1 (hA s x hx) e he
  simpa using hm.hasDerivAt_eq_zero hd

/-- The transposed motion keeps the dual cone. -/
theorem adj_mem {A : V →L[ℝ] V} (hA : Keeps C A) (s : ℝ) {e : V} (he : e ∈ C') :
    (ContinuousLinearMap.adjoint (exp (s • A))) e ∈ C' := by
  rw [h.dual']
  intro y hy
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  exact (h.dual _).1 (hA s y hy) e he

theorem good_flow {A : V →L[ℝ] V} (hA : Keeps C A) {x : V} (hg : Good C' x) (s : ℝ) :
    Good C' (exp (s • A) x) := by
  obtain ⟨f0, e1, hf, he, hm, hk⟩ := hg
  set g' := ContinuousLinearMap.adjoint (exp ((-s) • A)) with hg'
  have move : ∀ e : V, ⟪g' e, exp (s • A) x⟫ = ⟪e, x⟫ := by
    intro e
    rw [hg', ContinuousLinearMap.adjoint_inner_left, flow_inv_apply]
  refine ⟨g' f0, g' e1, by rwa [move], by rwa [move], h.adj_mem hA (-s) hm, ?_⟩
  intro k hk0
  obtain ⟨M, hM⟩ := hk (ContinuousLinearMap.adjoint (exp (s • A)) k)
    (by rw [ContinuousLinearMap.adjoint_inner_left]; exact hk0)
  refine ⟨M, fun σ => ?_⟩
  have := h.adj_mem hA (-s) (hM σ)
  have back : g' (ContinuousLinearMap.adjoint (exp (s • A)) k) = k := by
    refine inner_ext' fun z => ?_
    rw [hg', ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      flow_inv_apply']
  rw [← hg'] at this
  simpa only [map_add, map_smul, back] using this

end TwoCones
end JustQuantum.Lists
