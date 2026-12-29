import TradingPlaces.Proof.JustQuantumStep
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Just the quantum things, second joint, last part: the claim for cones and pairs (part 2)

What is proved: `core_of_lists`, that is `OneZero` gives `CoreOfLists` (both as worded in
`JustQuantumJoint.lean`). The way: a real space of finite dimension is carried over to a space
with a scalar product, with its cone, its list of rules and its half trade, and there
`half_trade_is_quantum` is used. The scalar product plays no part in the claim. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped TensorProduct Kronecker ComplexOrder
open Matrix

namespace JustQuantum

open Lists

/-- The second joint, from the first joint for good rules only. -/
theorem core_of_good (one_zero : OneZeroGood) : CoreOfLists := by
  intro W _ _ _ _ _ _ _ C F T hC h2 hT
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let L : W ≃L[ℝ] E := toEuclidean
  let l : W ≃ₗ[ℝ] E := L.toLinearEquiv
  have hl : ∀ x, l x = L x := fun x => rfl
  let LL : W ⊗[ℝ] W ≃ₗ[ℝ] E ⊗[ℝ] E := TensorProduct.congr l l
  have LLt : ∀ x y, LL (x ⊗ₜ y) = l x ⊗ₜ l y := fun x y => TensorProduct.congr_tmul _ _ _ _
  let C1 : Set E := {x | l.symm x ∈ C}
  let F1 : Set (E →ₗ[ℝ] ℝ) := {f | f ∘ₗ l.toLinearMap ∈ F}
  let T1 : E ⊗[ℝ] E →ₗ[ℝ] E ⊗[ℝ] E := LL.toLinearMap ∘ₗ T ∘ₗ LL.symm.toLinearMap
  have hT1 : ∀ w, T1 w = LL (T (LL.symm w)) := fun w => rfl
  have LLs : ∀ x y, LL.symm (x ⊗ₜ y) = l.symm x ⊗ₜ l.symm y := fun x y => by
    rw [LinearEquiv.symm_apply_eq, LLt, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have cm : ∀ w, TensorProduct.comm ℝ E E (LL w) = LL (TensorProduct.comm ℝ W W w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [LLt, TensorProduct.comm_tmul, TensorProduct.comm_tmul, LLt]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  have back : ∀ z ∈ C, l z ∈ C1 := fun z hz => by
    show l.symm (l z) ∈ C
    rwa [LinearEquiv.symm_apply_apply]
  have hC1 : IsProperCone C1 := by
    have pre : C1 = L.symm ⁻¹' C := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [pre]; exact hC.closed.preimage L.symm.continuous
    · intro x hx y hy
      show l.symm (x + y) ∈ C
      rw [map_add]; exact hC.add _ hx _ hy
    · intro c hc x hx
      show l.symm (c • x) ∈ C
      rw [map_smul]; exact hC.smul c hc _ hx
    · intro x hx hx'
      have h1 : l.symm (-x) ∈ C := hx'
      rw [map_neg] at h1
      have := hC.pointed _ hx h1
      exact (LinearEquiv.map_eq_zero_iff l.symm).1 this
    · obtain ⟨u, hu⟩ := hC.inner
      refine ⟨L u, ?_⟩
      rw [pre, mem_interior]
      refine ⟨L.symm ⁻¹' interior C, Set.preimage_mono interior_subset,
        isOpen_interior.preimage L.symm.continuous, ?_⟩
      show L.symm (L u) ∈ interior C
      rwa [ContinuousLinearEquiv.symm_apply_apply]
  -- the rules of the list, carried over, tell all
  have tell : Submodule.span ℝ F1 = ⊤ := by
    let D : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →ₗ[ℝ] ℝ) := l.symm.dualMap
    have hD : ∀ f x, D f x = f (l.symm x) := fun f x => rfl
    have e1 : F1 = D '' F := by
      ext f
      constructor
      · intro hf
        exact ⟨_, hf, by ext x; rw [hD]; simp⟩
      · rintro ⟨g, hg, rfl⟩
        have : D g ∘ₗ l.toLinearMap = g := by ext x; simp [hD]
        show D g ∘ₗ l.toLinearMap ∈ F
        rwa [this]
    have e2 := Submodule.span_image (s := F) D.toLinearMap
    rw [hT.tells_all, Submodule.map_top, LinearEquiv.range] at e2
    rw [e1]
    exact e2
  have hT1' : HalfTradeWithList C1 F1 T1 := by
    refine ⟨fun f hf z hz => ?_, tell, fun w => ?_, fun z hz => ?_, fun x hx y hy e he f hf => ?_⟩
    · have := hT.rules _ hf _ hz
      rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    · rw [hT1, hT1, LinearEquiv.symm_apply_apply, hT.twice, ← cm, LinearEquiv.apply_symm_apply]
    · rw [hT1, LLs, hT.alike _ hz, LLt, LinearEquiv.apply_symm_apply]
    · have ev1 : ∀ w, pairing e f (LL w) = pairing (e ∘ₗ l.toLinearMap) (f ∘ₗ l.toLinearMap) w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => rw [LLt, pairing_tmul, pairing_tmul]; rfl
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      rw [hT1, LLs, ev1]
      exact hT.still _ hx _ hy _ (fun z hz => he (l z) (back z hz)) _ hf
  have h2' : 2 ≤ Module.finrank ℝ E := by
    rw [← l.finrank_eq]; exact h2
  obtain ⟨N, hN, Φ, hΦ, hU⟩ := half_trade_is_quantum one_zero hC1 h2' hT1'
  refine ⟨N, hN, l.trans Φ, fun y => ?_, fun w => ?_⟩
  · have := hΦ (l y)
    rw [LinearEquiv.trans_apply, ← this]
    show y ∈ C ↔ l.symm (l y) ∈ C
    rw [LinearEquiv.symm_apply_apply]
  · have mk : ∀ w, mat (l.trans Φ) w = mat Φ (LL w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        ext p q
        rw [mat_tmul, LLt, mat_tmul]; rfl
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    have := hU (LL w)
    rw [hT1, LinearEquiv.symm_apply_apply, ← mk, ← mk] at this
    exact this

/-- **The second joint.** Let the first joint `OneZero` hold. Let `C` be a proper cone in a real
vector space `W` of finite dimension two or more, `F` a set of rules that are not below nought on
`C` and that tell all, and `T` a linear map of `W ⊗ W` which done twice is the trade, leaves
`z ⊗ z` as it is for each `z` in `C`, and after which two that were each on their own have no
chance below nought, if the one is met with any rule that is not below nought on `C` and the other
with a rule of `F`. Then for some `N ≥ 2` there is a linear bijection of `W` onto the Hermitian
`N` by `N` matrices which takes `C` onto the positive semidefinite ones and `T` to conjugation by
`(1 - i S)/√2`. -/
theorem core_of_lists (one_zero : OneZero) : CoreOfLists :=
  core_of_good (good_of_one_zero one_zero)

end JustQuantum
