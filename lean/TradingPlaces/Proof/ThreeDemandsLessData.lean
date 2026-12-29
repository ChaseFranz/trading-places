import TradingPlaces.Proof.ThreeDemandsLessTwice
import TradingPlaces.Proof.JustQuantumStep

/-!
# Three demands, asked of each alone: what the later joints need (part 5)

The weaker demands (`ThreeDemandsLessTwice.lean`) give what the second joint of part 2 needs,
and so the cone and the odd part of the step.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace TensorProduct Kronecker ComplexOrder
open Matrix

namespace JustQuantum.Weak

open JustQuantum.Lists

section One

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- done twice it is the trade, and two that are alike stay -/
structure Half (C : Set V) (T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V) : Prop where
  twice : ∀ w, T (T w) = TensorProduct.comm ℝ V V w
  alike : ∀ z ∈ C, T (z ⊗ₜ z) = z ⊗ₜ z

/-- copy of `list_of_half_trade` without the list and the bound -/
theorem signs_of_half {C : Set V} (hC : IsProperCone C)
    {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} (hT : Half C T) :
    ∃ J J' : Four V, Signs C (dualC C) J J' ∧
      ∀ x y e f, J x y e f = 2 * pairing (ip e) (ip f)
        (T (x ⊗ₜ y)) - (⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫) := by
  have hc := cones_of_proper hC
  set t : V → V → V → V → ℝ := fun x y e f => pairing (ip e) (ip f) (T (x ⊗ₜ y)) with ht
  have ip_add : ∀ e e' : V, ip (e + e') = ip e + ip e' :=
      fun e e' => by ext z; simp [ip, inner_add_left]
  have ip_smul : ∀ (c : ℝ) (e : V), ip (c • e) = c • ip e := fun c e => by
    ext z; simp [ip, inner_smul_left]
  have a1 : ∀ x x' y e f, t (x + x') y e f = t x y e f + t x' y e f := fun x x' y e f => by
    simp only [ht, TensorProduct.add_tmul, map_add]
  have s1 : ∀ (c : ℝ) x y e f, t (c • x) y e f = c * t x y e f := fun c x y e f => by
    simp only [ht, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
  have a2 : ∀ x y y' e f, t x (y + y') e f = t x y e f + t x y' e f := fun x y y' e f => by
    simp only [ht, TensorProduct.tmul_add, map_add]
  have s2 : ∀ (c : ℝ) x y e f, t x (c • y) e f = c * t x y e f := fun c x y e f => by
    simp only [ht, TensorProduct.tmul_smul, map_smul, smul_eq_mul]
  have a3 : ∀ x y e e' f, t x y (e + e') f = t x y e f + t x y e' f := fun x y e e' f => by
    simp only [ht, pairing, ip_add, TensorProduct.map_add_left, LinearMap.comp_apply,
      LinearMap.add_apply, map_add]
  have s3 : ∀ (c : ℝ) x y e f, t x y (c • e) f = c * t x y e f := fun c x y e f => by
    simp only [ht, pairing, ip_smul, TensorProduct.map_smul_left, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, smul_eq_mul]
  have a4 : ∀ x y e f f', t x y e (f + f') = t x y e f + t x y e f' := fun x y e f f' => by
    simp only [ht, pairing, ip_add, TensorProduct.map_add_right, LinearMap.comp_apply,
      LinearMap.add_apply, map_add]
  have s4 : ∀ (c : ℝ) x y e f, t x y e (c • f) = c * t x y e f := fun c x y e f => by
    simp only [ht, pairing, ip_smul, TensorProduct.map_smul_right, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, smul_eq_mul]
  obtain ⟨M, hM⟩ := mk4 t a1 s1 a2 s2 a3 s3 a4 s4
  obtain ⟨Y, hY⟩ := mk4 (fun x y e f : V => ⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫)
    (fun _ _ _ _ _ => by simp only [inner_add_right]; ring)
    (fun _ _ _ _ _ => by simp only [inner_smul_right]; ring)
    (fun _ _ _ _ _ => by simp only [inner_add_right]; ring)
    (fun _ _ _ _ _ => by simp only [inner_smul_right]; ring)
    (fun _ _ _ _ _ => by simp only [inner_add_left]; ring)
    (fun _ _ _ _ _ => by simp only [inner_smul_left, RCLike.conj_to_real]; ring)
    (fun _ _ _ _ _ => by simp only [inner_add_left]; ring)
    (fun _ _ _ _ _ => by simp only [inner_smul_left, RCLike.conj_to_real]; ring)
  -- `t` and the trade
  have cm : ∀ (e f : V) (w : V ⊗[ℝ] V),
      pairing (ip e) (ip f) (TensorProduct.comm ℝ V V w) = pairing (ip f) (ip e) w := by
    intro e f w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [TensorProduct.comm_tmul, pairing_tmul, pairing_tmul, mul_comm]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have TS : ∀ w, TensorProduct.comm ℝ V V (T w) = T (TensorProduct.comm ℝ V V w) := by
    intro w; rw [← hT.twice, ← hT.twice]
  have tS : ∀ x y e f, t x y f e = t y x e f := by
    intro x y e f
    simp only [ht]
    rw [← cm, TS, TensorProduct.comm_tmul]
  -- the even part
  have even0 : ∀ x ∈ C, ∀ y ∈ C, ∀ e f, t x y e f + t y x e f = ⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e,
      y⟫ := by
    intro x hx y hy e f
    have b1 := hT.alike _ (hC.add x hx y hy)
    have b2 := hT.alike x hx
    have b3 := hT.alike y hy
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, b2, b3] at b1
    have b4 := congrArg (pairing (ip e) (ip f)) b1
    simp only [map_add, pairing_tmul, ip_apply] at b4
    simp only [ht]
    linarith
  have even1 : ∀ x ∈ C, ∀ y e f, t x y e f + t y x e f = ⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫ := by
    intro x hx y e f
    let L : V →L[ℝ] ℝ := ((M x).flip e).flip f + ((M.flip x).flip e).flip f
      - (((Y x).flip e).flip f)
    have hL : ∀ y, L y = t x y e f + t y x e f - (⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫) := fun y => by
      simp [L, hM, hY]
    have := hc.spans L (fun y hy => by rw [hL, even0 x hx y hy]; ring) y
    rw [hL] at this
    linarith
  have even : ∀ x y e f, t x y e f + t y x e f = ⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫ := by
    intro x y e f
    let L : V →L[ℝ] ℝ := ((M.flip y).flip e).flip f + ((M y).flip e).flip f
      - (((Y.flip y).flip e).flip f)
    have hL : ∀ x, L x = t x y e f + t y x e f - (⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫) := fun x => by
      simp [L, hM, hY]
    have := hc.spans L (fun x hx => by rw [hL, even1 x hx y]; ring) x
    rw [hL] at this
    linarith
  -- `T T` in the basis
  have TT : ∀ x y e f, ∑ i, ∑ j, t x y (bas V i) (bas V j) * t (bas V i) (bas V j) e f
      = ⟪e, y⟫ * ⟪f, x⟫ := by
    intro x y e f
    have b1 := hT.twice (x ⊗ₜ y)
    have b2 := congrArg (pairing (ip e) (ip f)) b1
    rw [TensorProduct.comm_tmul, pairing_tmul, ip_apply, ip_apply] at b2
    rw [← b2]
    conv_rhs => rw [← tens_expand (T (x ⊗ₜ[ℝ] y))]
    simp only [map_sum, map_smul, smul_eq_mul, ht]
  let J : Four V := (2 : ℝ) • M - Y
  have hJ : ∀ x y e f, J x y e f = 2 * t x y e f - (⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫) :=
    fun x y e f => by simp [J, hM, hY]
  obtain ⟨J', hJ'⟩ := mk4 (fun e f x y : V => J x y e f)
    (fun _ _ _ _ _ => by simp only [map_add, ContinuousLinearMap.add_apply])
    (fun _ _ _ _ _ => by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ _ _ => by simp only [map_add, ContinuousLinearMap.add_apply])
    (fun _ _ _ _ _ => by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ _ _ => by simp only [map_add, ContinuousLinearMap.add_apply])
    (fun _ _ _ _ _ => by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ _ _ => by simp only [map_add, ContinuousLinearMap.add_apply])
    (fun _ _ _ _ _ => by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])
  have sk : ∀ x y e f, J y x e f = - J x y e f := fun x y e f => by
    rw [hJ, hJ]; linarith [even x y e f]
  have sk' : ∀ x y e f, J x y f e = - J x y e f := fun x y e f => by
    rw [hJ, hJ, tS]; linarith [even x y e f]
  refine ⟨J, J',
    ⟨hc, fun x y e f => hJ' e f x y, sk, sk', ?_⟩, hJ⟩
  · intro x y e f
    have e1 := TT x y e f
    -- `t = (J + Y)/2`
    have ht2 : ∀ x y e f, t x y e f = 2⁻¹ * (J x y e f + Y x y e f) := fun x y e f => by
      rw [hJ, hY]; ring
    have s1 : ∑ i, ∑ j, J x y (bas V i) (bas V j) * Y (bas V i) (bas V j) e f = 0 := by
      have b1 := ex34 J x y e f
      have b2 := ex34 J x y f e
      have : ∑ i, ∑ j, J x y (bas V i) (bas V j) * Y (bas V i) (bas V j) e f
          = J x y e f + J x y f e := by
        rw [← b1, ← b2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hY, real_inner_comm (bas V i) e, real_inner_comm (bas V j) f,
          real_inner_comm (bas V i) f,
          real_inner_comm (bas V j) e]
        ring
      rw [this, sk']; ring
    have s2 : ∑ i, ∑ j, Y x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f = 0 := by
      have b1 := ex12 J x y e f
      have b2 := ex12 J y x e f
      have : ∑ i, ∑ j, Y x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f
          = J x y e f + J y x e f := by
        rw [← b1, ← b2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hY]
        ring
      rw [this, sk]; ring
    have s3 : ∑ i, ∑ j, Y x y (bas V i) (bas V j) * Y (bas V i) (bas V j) e f
        = Y x y e f + Y y x e f := by
      rw [← ex12 Y x y e f, ← ex12 Y y x e f, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hY x y]
      ring
    have e2 : ∑ i, ∑ j, t x y (bas V i) (bas V j) * t (bas V i) (bas V j) e f
        = 4⁻¹ * (∑ i, ∑ j, J x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f
          + ∑ i, ∑ j, J x y (bas V i) (bas V j) * Y (bas V i) (bas V j) e f
          + ∑ i, ∑ j, Y x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f
          + ∑ i, ∑ j, Y x y (bas V i) (bas V j) * Y (bas V i) (bas V j) e f) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ht2, ht2]; ring
    rw [e1, s1, s2, s3, hY, hY] at e2
    linarith

/-- The trade, as a linear map. -/
noncomputable abbrev Sm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V :=
  (TensorProduct.comm ℝ V V).toLinearMap

/-- The step with nothing done to the even part, and its own way with the odd part. -/
noncomputable def Od (T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V) : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V :=
  (2⁻¹ : ℝ) • (LinearMap.id + Sm V + T - T ∘ₗ Sm V)

theorem Od_apply (T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V) (w : V ⊗[ℝ] V) :
    Od T w = (2⁻¹ : ℝ) • (w + TensorProduct.comm ℝ V V w + T w - T (TensorProduct.comm ℝ V V w)) := by
  simp [Od]

variable {C : Set V} {F : Set (V →ₗ[ℝ] ℝ)} {u : V →ₗ[ℝ] ℝ} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V}

theorem swap_swap (w : V ⊗[ℝ] V) : TensorProduct.comm ℝ V V (TensorProduct.comm ℝ V V w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem goes_along (h2 : ∀ w, T (T w) = TensorProduct.comm ℝ V V w) (w : V ⊗[ℝ] V) :
    TensorProduct.comm ℝ V V (T w) = T (TensorProduct.comm ℝ V V w) := by rw [← h2, ← h2]

/-- the step without its even part is a half trade in the sense of `Half` -/
theorem half_Od (h2 : ∀ w, T (T w) = TensorProduct.comm ℝ V V w) : Half C (Od T) where
  alike z _ := by rw [Od_apply, TensorProduct.comm_tmul, add_sub_cancel_right, ← two_smul ℝ, smul_smul]; norm_num
  twice w := by
    set s := TensorProduct.comm ℝ V V w with hs
    have hss : TensorProduct.comm ℝ V V s = w := swap_swap w
    have e1 : TensorProduct.comm ℝ V V (Od T w) = (2⁻¹ : ℝ) • (s + w + T s - T w) := by
      rw [Od_apply, map_smul, map_sub, map_add, map_add, goes_along h2, goes_along h2, ← hs, hss]
    have e2 : T (Od T w) = (2⁻¹ : ℝ) • (T w + T s + s - w) := by
      rw [Od_apply, map_smul, map_sub, map_add, map_add, h2, h2, ← hs, hss]
    have e3 : T (TensorProduct.comm ℝ V V (Od T w)) = (2⁻¹ : ℝ) • (T s + T w + w - s) := by
      rw [e1, map_smul, map_sub, map_add, map_add, h2, h2, ← hs, hss]
    rw [Od_apply T (Od T w), e3, e1, e2, Od_apply, ← hs]
    module

/-- **The weaker demands give the data of the second joint**, for the step without its even part. -/
theorem weak_data {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V}
    {F : Set (V →ₗ[ℝ] ℝ)} {u : V →ₗ[ℝ] ℝ} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} (hC : IsProperCone C)
    (hd : 2 ≤ Module.finrank ℝ V) (h : WeakHalf C F u T) :
    ∃ J J' : Four V, Data C (dualC C) J J' ∧ ∀ x y e f, J x y e f = 2 * pairing (ip e) (ip f)
        (Od T (x ⊗ₜ y)) - (⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫) := by
  have h2 := twice hC h
  obtain ⟨J, J', hS, hform⟩ := signs_of_half hC (half_Od (C := C) h2)
  refine ⟨J, J', hS.toData hd ?_, hform⟩
  obtain ⟨w, hw⟩ := exists_ip u
  -- the odd part of the step
  have odd : ∀ x y e f, J x y e f = pairing (ip e) (ip f) (T (x ⊗ₜ y)) - pairing (ip e) (ip f) (T (y ⊗ₜ x)) := by
    intro x y e f
    rw [hform, Od_apply, TensorProduct.comm_tmul]
    simp only [map_smul, map_sub, map_add, pairing_tmul, ip_apply, smul_eq_mul]
    ring
  -- two that are alike, polarised
  have pol : ∀ x ∈ C, ∀ y ∈ C, ∀ e, pairing e u (T (x ⊗ₜ y)) + pairing e u (T (y ⊗ₜ x)) = e x * u y + e y * u x := by
    intro x hx y hy e
    have a1 := h.alike_first _ (hC.add x hx y hy) e
    have a2 := h.alike_first x hx e
    have a3 := h.alike_first y hy e
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at a1
    linarith
  have used : Used C (dualC C) (listC F) w J :=
    { toCones := hS.toCones
      skew := hS.skew
      skew' := hS.skew'
      tells_all := listC_tells_all h.tells_all
      bound := by
        intro x hx y hy e he h0 f hf
        have heC : ∀ z ∈ C, 0 ≤ ip e z := fun z hz => by rw [ip_apply, real_inner_comm]; exact he z hz
        have p1 := h.still x hx y hy (ip e) heC (ip f) hf
        have p2 := h.still y hy x hx (ip e) heC (ip f) hf
        have p3 := pol x hx y hy (ip e)
        rw [ip_apply, ip_apply, h0, zero_mul, zero_add, ← hw, ip_apply] at p3
        rw [← hw] at p1 p2
        rw [odd, abs_le, mul_comm]
        constructor <;> linarith [p1.1, p1.2, p2.1, p2.2] }
  exact fun x e hx he ge h0 => zero_of_shown used hx (hS.toTwoCones.good_shown he ge) h0

end One

section Two

/-- copy of `half_trade_is_quantum`, from the data on -/
theorem quantum_of_data {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V}
    (h2 : 2 ≤ Module.finrank ℝ V) {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} {J J' : Four V} (hD : Data C (dualC C) J J')
    (hform : ∀ x y e f, J x y e f = 2 * pairing (ip e) (ip f) (T (x ⊗ₜ y)) - (⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ Φ : V ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ),
      (∀ y, y ∈ C ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef) ∧
      ∀ w, mat Φ (T w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ := by
  have nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨k, Φ, X, hΦ, hX, hJX⟩ := hD.frame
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


/-- **What the weaker demands give, first part.** One thing is as a quantum thing with `N` levels, and the step does to each table
without its even part what half the trade does. -/
theorem cone_and_odd_part {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V}
    {F : Set (V →ₗ[ℝ] ℝ)} {u : V →ₗ[ℝ] ℝ} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} (hC : IsProperCone C)
    (hd : 2 ≤ Module.finrank ℝ V) (h : WeakHalf C F u T) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ Φ : V ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ),
      (∀ y, y ∈ C ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef) ∧
      ∀ w, mat Φ (Od T w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ := by
  obtain ⟨J, J', hD, hform⟩ := weak_data hC hd h
  exact quantum_of_data hd hD hform

end Two

end JustQuantum.Weak
