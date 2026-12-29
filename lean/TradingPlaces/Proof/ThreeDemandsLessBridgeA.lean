import TradingPlaces.Proof.ThreeDemandsLessEvenB
import TradingPlaces.Proof.JustQuantumCore

/-!
# Three demands, asked of each alone: for a proper cone in any space (part 5)

The weaker demands give the full ones, for a proper cone in any real space of finite dimension.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped TensorProduct

namespace JustQuantum.Weak

open JustQuantum.Lists

/-- `WeakHalf` for any real space. -/
structure WeakHalfG {W : Type*} [AddCommGroup W] [Module ℝ W] (C : Set W) (F : Set (W →ₗ[ℝ] ℝ)) (u : W →ₗ[ℝ] ℝ)
    (T : W ⊗[ℝ] W →ₗ[ℝ] W ⊗[ℝ] W) : Prop where
  tells_all : Submodule.span ℝ F = ⊤
  sum_pos : ∀ z ∈ C, z ≠ 0 → 0 < u z
  still : ∀ x ∈ C, ∀ y ∈ C, ∀ e : W →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ e z) → ∀ f ∈ F,
    0 ≤ pairing e f (T (x ⊗ₜ y)) ∧ pairing e f (T (x ⊗ₜ y)) ≤ pairing e u (T (x ⊗ₜ y))
  still_two : ∀ x ∈ C, ∀ y ∈ C, ∀ e : W →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ e z) → ∀ f ∈ F,
    0 ≤ pairing e f (T (T (x ⊗ₜ y))) ∧ pairing e f (T (T (x ⊗ₜ y))) ≤ pairing e u (T (T (x ⊗ₜ y)))
  two_first : ∀ x ∈ C, ∀ y ∈ C, ∀ e, pairing e u (T (T (x ⊗ₜ y))) = e y * u x
  two_second : ∀ x ∈ C, ∀ y ∈ C, ∀ e, pairing u e (T (T (x ⊗ₜ y))) = u y * e x
  alike_first : ∀ z ∈ C, ∀ e, pairing e u (T (z ⊗ₜ z)) = e z * u z

theorem full_of_weak_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V}
    {F : Set (V →ₗ[ℝ] ℝ)} {u : V →ₗ[ℝ] ℝ} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} (hC : IsProperCone C)
    (hd : 2 ≤ Module.finrank ℝ V) (h : WeakHalf C F u T) :
    (∀ w, T (T w) = TensorProduct.comm ℝ V V w) ∧ ∀ z : V, T (z ⊗ₜ z) = z ⊗ₜ[ℝ] z := by
  obtain ⟨N, hN, Φ, hΦ, hT⟩ := cone_and_odd_part hC hd h
  have e : T = Od T := sub_eq_zero.1 (Dd_zero Φ hΦ hC h hT)
  refine ⟨twice hC h, fun z => ?_⟩
  rw [e, Od_apply, TensorProduct.comm_tmul, add_sub_cancel_right, ← two_smul ℝ, smul_smul]
  norm_num

/-- **The weaker demands give the full ones**, for a proper cone in any real space of finite dimension two or more. -/
theorem full_of_weak {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W] {C : Set W} {F : Set (W →ₗ[ℝ] ℝ)} {u : W →ₗ[ℝ] ℝ}
    {T : W ⊗[ℝ] W →ₗ[ℝ] W ⊗[ℝ] W} (hC : IsProperCone C) (h2 : 2 ≤ Module.finrank ℝ W) (hT : WeakHalfG C F u T) :
    (∀ w, T (T w) = TensorProduct.comm ℝ W W w) ∧ ∀ z : W, T (z ⊗ₜ z) = z ⊗ₜ[ℝ] z := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let L : W ≃L[ℝ] E := toEuclidean
  let l : W ≃ₗ[ℝ] E := L.toLinearEquiv
  let LL : W ⊗[ℝ] W ≃ₗ[ℝ] E ⊗[ℝ] E := TensorProduct.congr l l
  have LLt : ∀ x y, LL (x ⊗ₜ y) = l x ⊗ₜ l y := fun x y => TensorProduct.congr_tmul _ _ _ _
  let C1 : Set E := {x | l.symm x ∈ C}
  let F1 : Set (E →ₗ[ℝ] ℝ) := {f | f ∘ₗ l.toLinearMap ∈ F}
  let u1 : E →ₗ[ℝ] ℝ := u ∘ₗ l.symm.toLinearMap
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
      exact (LinearEquiv.map_eq_zero_iff l.symm).1 (hC.pointed _ hx h1)
    · obtain ⟨v, hv⟩ := hC.inner
      refine ⟨L v, ?_⟩
      rw [pre, mem_interior]
      refine ⟨L.symm ⁻¹' interior C, Set.preimage_mono interior_subset, isOpen_interior.preimage L.symm.continuous, ?_⟩
      show L.symm (L v) ∈ interior C
      rwa [ContinuousLinearEquiv.symm_apply_apply]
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
  have ev1 : ∀ (e f : E →ₗ[ℝ] ℝ) (w : W ⊗[ℝ] W), pairing e f (LL w) = pairing (e ∘ₗ l.toLinearMap) (f ∘ₗ l.toLinearMap) w := by
    intro e f w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [LLt, pairing_tmul, pairing_tmul]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have eu : u1 ∘ₗ l.toLinearMap = u := by ext x; simp [u1]
  have one : ∀ x y, T1 (x ⊗ₜ y) = LL (T (l.symm x ⊗ₜ l.symm y)) := fun x y => by rw [hT1, LLs]
  have two : ∀ x y, T1 (T1 (x ⊗ₜ y)) = LL (T (T (l.symm x ⊗ₜ l.symm y))) := fun x y => by
    rw [one, hT1, LinearEquiv.symm_apply_apply]
  have up : ∀ (e : E →ₗ[ℝ] ℝ), (∀ z ∈ C1, 0 ≤ e z) → ∀ z ∈ C, 0 ≤ (e ∘ₗ l.toLinearMap) z := fun e he z hz => he (l z) (back z hz)
  have ap : ∀ (e : E →ₗ[ℝ] ℝ) x, (e ∘ₗ l.toLinearMap) (l.symm x) = e x := fun e x => by simp
  have hw : WeakHalf C1 F1 u1 T1 := by
    refine ⟨tell, fun z hz h0 => ?_, fun x hx y hy e he f hf => ?_, fun x hx y hy e he f hf => ?_, fun x hx y hy e => ?_,
      fun x hx y hy e => ?_, fun z hz e => ?_⟩
    · exact hT.sum_pos _ hz fun h1 => h0 ((LinearEquiv.map_eq_zero_iff l.symm).1 h1)
    · rw [one, ev1, ev1, eu]; exact hT.still _ hx _ hy _ (up e he) _ hf
    · rw [two, ev1, ev1, eu]; exact hT.still_two _ hx _ hy _ (up e he) _ hf
    · rw [two, ev1, eu, hT.two_first _ hx _ hy, ap]; rfl
    · rw [two, ev1, eu, hT.two_second _ hx _ hy, ap]; rfl
    · rw [one, ev1, eu, hT.alike_first _ hz, ap]; rfl
  obtain ⟨r1, r2⟩ := full_of_weak_inner hC1 (by rw [← l.finrank_eq]; exact h2) hw
  refine ⟨fun w => LL.injective ?_, fun z => LL.injective ?_⟩
  · have := r1 (LL w)
    rwa [hT1, hT1, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, cm] at this
  · have := r2 (l z)
    rwa [one, LinearEquiv.symm_apply_apply, ← LLt] at this

end JustQuantum.Weak
