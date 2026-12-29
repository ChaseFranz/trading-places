import TradingPlaces.Proof.JustQuantumMotions
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Just the quantum things, second joint, part 14: from pairs to `J` (part 2)

What is proved: a half trade `T` with a list of rules `F` on a proper cone in a space with a
scalar product gives `WithList` (`list_of_half_trade`), for
`J x y e f = 2 (e ⊗ f) T(x ⊗ y) - e(x)f(y) - f(x)e(y)` and the list of the vectors that stand for
the rules of `F`. The bound for `J` is had for one rule of any kind and one rule of the list: once
from the pair `x ⊗ y`, and once from `y ⊗ x`. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace TensorProduct

namespace JustQuantum.Lists

theorem pairing_tmul {W : Type*} [AddCommGroup W] [Module ℝ W] (e f : W →ₗ[ℝ] ℝ) (x y : W) :
    pairing e f (x ⊗ₜ y) = e x * f y := by simp [pairing]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The dual cone, its members written as vectors. -/
def dualC (C : Set V) : Set V := {e | ∀ y ∈ C, 0 ≤ ⟪y, e⟫}

/-- A proper cone and its dual: each is the dual of the other, and both have inner points. -/
theorem cones_of_proper {C : Set V} (h : IsProperCone C) : TwoCones C (dualC C) := by
  obtain ⟨u, hu⟩ := h.inner
  have huC : u ∈ C := interior_subset hu
  have h0 : (0 : V) ∈ C := by have := h.smul 0 le_rfl u huC; rwa [zero_smul] at this
  have hconv : Convex ℝ C := fun x hx y hy a b ha hb _ => h.add _ (h.smul a ha x hx) _
      (h.smul b hb y hy)
  have dual : ∀ y, y ∈ C ↔ ∀ e ∈ dualC C, 0 ≤ ⟪e, y⟫ := by
    intro y
    refine ⟨fun hy e he => by rw [real_inner_comm]; exact he y hy, fun hy => ?_⟩
    by_contra hn
    obtain ⟨f, c, hfy, hfC⟩ := geometric_hahn_banach_point_closed hconv h.closed hn
    have hc : c < 0 := by have := hfC 0 h0; rwa [map_zero] at this
    have fpos : ∀ b ∈ C, 0 ≤ f b := by
      intro b hb
      by_contra hneg
      push Not at hneg
      have := hfC _ (h.smul (c / f b) (div_nonneg_of_nonpos hc.le hneg.le) b hb)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
      exact lt_irrefl _ this
    set e := (InnerProductSpace.toDual ℝ V).symm f with he
    have hef : ∀ z, ⟪e, z⟫ = f z := fun z => InnerProductSpace.toDual_symm_apply
    have m : e ∈ dualC C := fun z hz => by rw [real_inner_comm, hef]; exact fpos z hz
    have := hy e m
    rw [hef] at this
    linarith
  refine ⟨dual, fun e => Iff.rfl, ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
    refine ⟨u, huC, r / 2, by positivity, fun y hy => interior_subset (hball ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  · have c1 : Convex ℝ (dualC C) := by
      intro x hx y hy a b ha hb _ z hz
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      exact add_nonneg (mul_nonneg ha (hx z hz)) (mul_nonneg hb (hy z hz))
    have z1 : (0 : V) ∈ dualC C := fun z _ => by simp
    have sp : vectorSpan ℝ (dualC C) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro w hw
      have hz : ∀ e ∈ dualC C, ⟪e, w⟫ = 0 := by
        intro e he
        refine (Submodule.mem_orthogonal _ _).1 hw e ?_
        have := vsub_mem_vectorSpan ℝ he z1
        simpa using this
      refine h.pointed w ((dual w).2 fun e he => (hz e he).ge) ((dual (-w)).2 fun e he => ?_)
      rw [inner_neg_right, hz e he, neg_zero]
    have : (interior (dualC C)).Nonempty := by
      rw [c1.interior_nonempty_iff_affineSpan_eq_top,
        AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V ⟨0, z1⟩]
      exact sp
    obtain ⟨v, hv⟩ := this
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
    refine ⟨v, interior_subset hv, r / 2, by positivity, fun y hy => interior_subset (hball ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm]; linarith

/-- the function of a vector -/
noncomputable abbrev ip (e : V) : V →ₗ[ℝ] ℝ := (innerSL ℝ e).toLinearMap

omit [FiniteDimensional ℝ V] in
theorem ip_apply (e x : V) : ip e x = ⟪e, x⟫ := rfl

/-- a member of `V ⊗ V` written out in the basis -/
theorem tens_expand (w : V ⊗[ℝ] V) :
    ∑ i, ∑ j, pairing (ip (bas V i)) (ip (bas V j)) w • (bas V i ⊗ₜ[ℝ] bas V j) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    conv_rhs => rw [← expand x, ← expand y]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
      pairing_tmul,
      ip_apply]
    exact Finset.sum_comm
  | add a b ha hb =>
    conv_rhs => rw [← ha, ← hb]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

/-- two members of `V ⊗ V` with the same values are the same -/
theorem tens_ext {w w' : V ⊗[ℝ] V}
    (hw : ∀ e f : V, pairing (ip e) (ip f) w = pairing (ip e) (ip f) w') :
    w = w' := by
  rw [← tens_expand w, ← tens_expand w']
  simp only [hw]

/-- The rules of a list, written as vectors. -/
def listC (F : Set (V →ₗ[ℝ] ℝ)) : Set V := {e | ip e ∈ F}

/-- Each rule stands for a vector. -/
theorem exists_ip (f : V →ₗ[ℝ] ℝ) : ∃ e : V, ip e = f := by
  refine ⟨(InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap f), ?_⟩
  ext z
  rw [ip_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- If the rules of a list tell all, then so do the vectors that stand for them. -/
theorem listC_tells_all {F : Set (V →ₗ[ℝ] ℝ)} (hF : Submodule.span ℝ F = ⊤) :
    Submodule.span ℝ (listC F) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro w hw
  have h1 : ∀ f ∈ Submodule.span ℝ F, f w = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨e, rfl⟩ := exists_ip f
      exact (Submodule.mem_orthogonal _ _).1 hw e (Submodule.subset_span hf)
    | zero => rfl
    | add f g _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
    | smul a f _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]
  have h2 := h1 (ip w) (by rw [hF]; trivial)
  exact inner_self_eq_zero.1 h2

/-- **A half trade with a list of rules gives `WithList`**, for a proper cone in a space with a
scalar product and `J x y e f = 2 (e ⊗ f) T(x ⊗ y) - e(x)f(y) - f(x)e(y)`. -/
theorem list_of_half_trade {C : Set V} (hC : IsProperCone C) {F : Set (V →ₗ[ℝ] ℝ)}
    {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} (hT : HalfTradeWithList C F T) :
    ∃ J J' : Four V, WithList C (dualC C) (listC F) J J' ∧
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
    ⟨hc.toCones, fun x y e f => hJ' e f x y, sk, sk', ?_, ?_, listC_tells_all hT.tells_all,
    ?_⟩, hJ⟩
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
  · intro e he y hy
    rw [real_inner_comm]
    exact hT.rules _ he y hy
  · intro x hx y hy e he f hf
    have heC : ∀ z ∈ C, 0 ≤ ip e z := fun z hz => by
      rw [ip_apply, real_inner_comm]; exact he z hz
    have p1 : 0 ≤ t x y e f := hT.still x hx y hy (ip e) heC (ip f) hf
    have p2 : 0 ≤ t x y f e := by
      rw [tS]; exact hT.still y hy x hx (ip e) heC (ip f) hf
    have q1 := hJ x y e f
    have q2 := hJ x y f e
    have q3 := sk' x y e f
    rw [abs_le]
    constructor <;> linarith

end JustQuantum.Lists
