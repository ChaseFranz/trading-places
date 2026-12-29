import TradingPlaces.Proof.ThreeDemandsLessFirst
import TradingPlaces.Proof.JustQuantumTensor

/-!
# Three demands, asked of each alone: two steps are the trade (part 5)

The weaker demands, in the terms of the cone, and the first step: if after two steps the first alone
shows what the second showed, and the second alone what the first showed, then two steps are the
trade.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace TensorProduct

namespace JustQuantum.Weak

open JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The weaker demands.** `u` is the sum rule. After one step and after two, the one is still in the cone when
the other has been met with a rule of the list, or with what is left of the sum rule (the answer "no").
After two steps the first *alone* shows what the second showed, and the second alone what the first showed.
After a step of two that are alike the first *alone* shows what it showed. -/
structure WeakHalf (C : Set V) (F : Set (V →ₗ[ℝ] ℝ)) (u : V →ₗ[ℝ] ℝ) (T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V) :
    Prop where
  tells_all : Submodule.span ℝ F = ⊤
  sum_pos : ∀ z ∈ C, z ≠ 0 → 0 < u z
  still : ∀ x ∈ C, ∀ y ∈ C, ∀ e : V →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ e z) → ∀ f ∈ F,
    0 ≤ pairing e f (T (x ⊗ₜ y)) ∧ pairing e f (T (x ⊗ₜ y)) ≤ pairing e u (T (x ⊗ₜ y))
  still_two : ∀ x ∈ C, ∀ y ∈ C, ∀ e : V →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ e z) → ∀ f ∈ F,
    0 ≤ pairing e f (T (T (x ⊗ₜ y))) ∧ pairing e f (T (T (x ⊗ₜ y))) ≤ pairing e u (T (T (x ⊗ₜ y)))
  two_first : ∀ x ∈ C, ∀ y ∈ C, ∀ e, pairing e u (T (T (x ⊗ₜ y))) = e y * u x
  two_second : ∀ x ∈ C, ∀ y ∈ C, ∀ e, pairing u e (T (T (x ⊗ₜ y))) = u y * e x
  alike_first : ∀ z ∈ C, ∀ e, pairing e u (T (z ⊗ₜ z)) = e z * u z

variable {C : Set V} {F : Set (V →ₗ[ℝ] ℝ)} {u : V →ₗ[ℝ] ℝ} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V}

/-- pairing, linear in the first rule -/
theorem pairing_add_left (e e' f : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V) :
    pairing (e + e') f w = pairing e f w + pairing e' f w := by
  simp only [pairing, TensorProduct.map_add_left, LinearMap.comp_apply, LinearMap.add_apply, map_add]

theorem pairing_smul_left (c : ℝ) (e f : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V) :
    pairing (c • e) f w = c * pairing e f w := by
  simp only [pairing, TensorProduct.map_smul_left, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]

theorem pairing_add_right (e f f' : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V) :
    pairing e (f + f') w = pairing e f w + pairing e f' w := by
  simp only [pairing, TensorProduct.map_add_right, LinearMap.comp_apply, LinearMap.add_apply, map_add]

theorem pairing_smul_right (c : ℝ) (e f : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V) :
    pairing e (c • f) w = c * pairing e f w := by
  simp only [pairing, TensorProduct.map_smul_right, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]

theorem pairing_zero_right (e : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V) : pairing e 0 w = 0 := by
  have := pairing_smul_right 0 e 0 w; simpa using this

theorem ip_add (e e' : V) : ip (e + e') = ip e + ip e' := by ext z; simp [ip, inner_add_left]
theorem ip_smul (c : ℝ) (e : V) : ip (c • e) = c • ip e := by ext z; simp [ip, inner_smul_left]

/-- the vector that is left of the first when the second has been met with `f` -/
theorem exists_slice (f : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V) : ∃ z : V, ∀ e : V, ⟪z, e⟫ = pairing (ip e) f w := by
  obtain ⟨z, hz⟩ := exists_ip (V := V)
    { toFun := fun e => pairing (ip e) f w
      map_add' := fun a b => by rw [ip_add, pairing_add_left]
      map_smul' := fun c a => by rw [ip_smul, pairing_smul_left]; rfl }
  exact ⟨z, fun e => by rw [← ip_apply, hz]; rfl⟩

/-- a linear function that is nought on the rays of a proper cone is nought -/
theorem nought_of_rays (hC : IsProperCone C) (L : V →ₗ[ℝ] ℝ) (hL : ∀ y, Ray C y → L y = 0) (y : V) : L y = 0 := by
  have hc := cones_of_proper hC
  have z0 : (0 : V) ∈ dualC C := fun z _ => by simp
  let M : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
  have h1 : ∀ y ∈ C, M y = 0 := fun y hy => le_antisymm
    (OneZero.face_le hc.toCones z0 M (fun y hy _ => (hL y hy).le) y hy (by simp))
    (by
      have := OneZero.face_le hc.toCones z0 (-M) (fun y hy _ => by
        have := hL y hy
        change -(L y) ≤ 0
        rw [this, neg_zero]) y hy (by simp)
      have h2 : -(M y) ≤ 0 := this
      linarith)
  exact hc.spans M h1 y

/-- **Two steps are the trade**, first for two rays. -/
theorem twice_rays (hC : IsProperCone C) (h : WeakHalf C F u T) {x y : V} (hx : Ray C x) (hy : Ray C y) :
    T (T (x ⊗ₜ y)) = y ⊗ₜ[ℝ] x := by
  have hc := cones_of_proper hC
  set s := T (T (x ⊗ₜ[ℝ] y)) with hs
  have key : ∀ f ∈ Submodule.span ℝ F, ∃ r : ℝ, ∀ e : V, pairing (ip e) f s = r * ⟪e, y⟫ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, ha⟩ := exists_slice f s
      obtain ⟨b, hb⟩ := exists_slice u s
      have rule : ∀ e ∈ dualC C, ∀ z ∈ C, 0 ≤ ip e z := fun e he z hz => by
        rw [ip_apply, real_inner_comm]; exact he z hz
      have ma : a ∈ C := (hc.dual a).2 fun e he => by
        rw [real_inner_comm, ha]; exact (h.still_two x hx.1 y hy.1 (ip e) (rule e he) f hf).1
      have mb : b - a ∈ C := (hc.dual _).2 fun e he => by
        rw [real_inner_comm, inner_sub_left, ha, hb]
        linarith [(h.still_two x hx.1 y hy.1 (ip e) (rule e he) f hf).2]
      have sum : a + (b - a) = u x • y := by
        rw [add_sub_cancel]
        refine ext_inner_right ℝ fun e => ?_
        rw [hb, h.two_first x hx.1 y hy.1, ip_apply, inner_smul_left, real_inner_comm e y]
        simp [mul_comm]
      obtain ⟨r, hr⟩ := hy.2.2 a ma _ mb _ sum
      refine ⟨r, fun e => ?_⟩
      rw [← ha, hr, inner_smul_left, real_inner_comm e y]; simp
    | zero => exact ⟨0, fun e => by rw [pairing_zero_right, zero_mul]⟩
    | add f g _ _ h1 h2 =>
      obtain ⟨r, hr⟩ := h1; obtain ⟨r', hr'⟩ := h2
      exact ⟨r + r', fun e => by rw [pairing_add_right, hr, hr', add_mul]⟩
    | smul c f _ h1 =>
      obtain ⟨r, hr⟩ := h1
      exact ⟨c * r, fun e => by rw [pairing_smul_right, hr, mul_assoc]⟩
  obtain ⟨v, hv⟩ := exists_ip u
  have huy := h.sum_pos y hy.1 hy.2.1
  refine tens_ext fun e f => ?_
  obtain ⟨r, hr⟩ := key (ip f) (by rw [h.tells_all]; trivial)
  have h1 := h.two_second x hx.1 y hy.1 (ip f)
  rw [← hs, ← hv, hr v, ← ip_apply v y, hv, mul_comm] at h1
  have h2 := mul_left_cancel₀ huy.ne' h1
  rw [hr e, pairing_tmul, h2, ip_apply, ip_apply, mul_comm]

/-- **Two steps are the trade.** -/
theorem twice (hC : IsProperCone C) (h : WeakHalf C F u T) (w : V ⊗[ℝ] V) :
    T (T w) = TensorProduct.comm ℝ V V w := by
  have a1 : ∀ y, Ray C y → ∀ x, T (T (x ⊗ₜ y)) = y ⊗ₜ[ℝ] x := by
    intro y hy x
    refine tens_ext fun e f => ?_
    have := nought_of_rays hC ((pairing (ip e) (ip f)) ∘ₗ
      (T ∘ₗ T ∘ₗ (TensorProduct.mk ℝ V V).flip y - (TensorProduct.mk ℝ V V y)))
      (fun x hx => by simp [twice_rays hC h hx hy]) x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.flip_apply, TensorProduct.mk_apply] at this
    linarith
  have a2 : ∀ x y, T (T (x ⊗ₜ y)) = y ⊗ₜ[ℝ] x := by
    intro x y
    refine tens_ext fun e f => ?_
    have := nought_of_rays hC ((pairing (ip e) (ip f)) ∘ₗ
      (T ∘ₗ T ∘ₗ (TensorProduct.mk ℝ V V x) - (TensorProduct.mk ℝ V V).flip x))
      (fun y hy => by simp [a1 y hy x]) y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.flip_apply, TensorProduct.mk_apply] at this
    linarith
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [a2, TensorProduct.comm_tmul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end JustQuantum.Weak
