import TradingPlaces.Proof.ThreeDemandsLessEvenA

/-!
# Three demands, asked of each alone: the even part (part 5)

The even part of the step, and the end: the weaker demands say as much as the full ones. The thought:
what the step does to the even part beyond leaving it grows with the square of `t` along a line of
vectors, while half the trade gives a slice of the order of the fourth power. So it is nought.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace TensorProduct Kronecker ComplexOrder
open Matrix

namespace JustQuantum.Weak

open JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {N : ℕ}
variable (Φ : V ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
variable {C : Set V} {F : Set (V →ₗ[ℝ] ℝ)} {u : V →ₗ[ℝ] ℝ} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V}

/-- what the step does to the even part beyond leaving it -/
noncomputable def Dd (T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V) : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V := T - Od T

theorem Dd_tmul (y z : V) : Dd T (y ⊗ₜ z) = (2⁻¹ : ℝ) • (T (y ⊗ₜ z) + T (z ⊗ₜ y) - y ⊗ₜ z - z ⊗ₜ y) := by
  rw [Dd, LinearMap.sub_apply, Od_apply, TensorProduct.comm_tmul]; module

theorem Dd_swap (y z : V) : Dd T (y ⊗ₜ z) = Dd T (z ⊗ₜ y) := by rw [Dd_tmul, Dd_tmul]; module

section Psd

variable (hΦ : ∀ y, y ∈ C ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef)
include hΦ

theorem X_in (p : Fin N → ℂ) : X Φ p ∈ C := by
  rw [hΦ, X, LinearEquiv.apply_symm_apply]
  exact Matrix.posSemidef_vecMulVec_star_self p

theorem E_rule (x : Fin N → ℂ) : ∀ z ∈ C, 0 ≤ E Φ x z := by
  intro z hz
  have := ((hΦ z).1 hz).dotProduct_mulVec_nonneg x
  rw [← E_eq] at this
  exact_mod_cast this

theorem E_zero_of_line {p x : Fin N → ℂ} (h : p ⬝ᵥ x = 0) : E Φ x (X Φ p) = 0 := by
  have h1 : ((E Φ x (X Φ p) : ℝ) : ℂ) = star (p ⬝ᵥ x) * (p ⬝ᵥ x) := by
    rw [E_sum]
    simp only [X_entry, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h, mul_zero] at h1
  exact_mod_cast h1

/-- a member of the cone that no rule `E x` with `p · x = 0` finds is a multiple of `X p` -/
theorem line_of_zero {p : Fin N → ℂ} (hp : p ≠ 0) {z : V} (hz : z ∈ C) (h0 : ∀ x, p ⬝ᵥ x = 0 → E Φ x z = 0) :
    ∃ r : ℝ, z = r • X Φ p := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 hp
  refine ⟨((Φ z : Matrix (Fin N) (Fin N) ℂ) o o).re / Complex.normSq (p o), Φ.injective (Subtype.ext ?_)⟩
  ext j l
  rw [map_smul, selfAdjoint.val_smul, Matrix.smul_apply, X_entry, Complex.real_smul]
  exact psd_line ((hΦ z).1 hz) ho (fun x hx => by rw [← E_eq, h0 x hx]; simp) j l

/-- a vector that no rule `E x` finds is nought -/
theorem zero_of_E (hC : IsProperCone C) {z : V} (h0 : ∀ x, E Φ x z = 0) : z = 0 := by
  have m : ∀ z : V, (∀ x, E Φ x z = 0) → z ∈ C := fun z hz => by
    rw [hΦ]
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Φ z).2 fun x => by rw [← E_eq, hz x]; simp
  exact hC.pointed z (m z h0) (m _ fun x => by rw [map_neg, h0 x, neg_zero])

/-- **Two that are alike and on the rim stay as they are.** -/
theorem alike_rim (hC : IsProperCone C) (h : WeakHalf C F u T) (p : Fin N → ℂ) :
    T (X Φ p ⊗ₜ X Φ p) = X Φ p ⊗ₜ[ℝ] X Φ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [X_zero]
  have hc := cones_of_proper hC
  set x := X Φ p with hx
  have hxC : x ∈ C := X_in Φ hΦ p
  set s := T (x ⊗ₜ[ℝ] x) with hs
  have key : ∀ f ∈ Submodule.span ℝ F, ∃ r : ℝ, ∀ e : V, pairing (ip e) f s = r * ⟪e, x⟫ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, ha⟩ := exists_slice f s
      have rule : ∀ e ∈ dualC C, ∀ z ∈ C, 0 ≤ ip e z := fun e he z hz => by
        rw [ip_apply, real_inner_comm]; exact he z hz
      have ma : a ∈ C := (hc.dual a).2 fun e he => by
        rw [real_inner_comm, ha]; exact (h.still x hxC x hxC (ip e) (rule e he) f hf).1
      obtain ⟨r, hr⟩ := line_of_zero Φ hΦ hp ma (fun y hy => by
        obtain ⟨e, he⟩ := exists_ip (E Φ y)
        have h1 := h.still x hxC x hxC (E Φ y) (E_rule Φ hΦ y) f hf
        have h2 := h.alike_first x hxC (E Φ y)
        rw [E_zero_of_line Φ hΦ hy, zero_mul] at h2
        rw [h2] at h1
        rw [← he, ip_apply, real_inner_comm, ha, he]
        exact le_antisymm h1.2 h1.1)
      exact ⟨r, fun e => by rw [← ha, hr, inner_smul_left, real_inner_comm e]; simp [hx]⟩
    | zero => exact ⟨0, fun e => by rw [pairing_zero_right, zero_mul]⟩
    | add f g _ _ h1 h2 =>
      obtain ⟨r, hr⟩ := h1; obtain ⟨r', hr'⟩ := h2
      exact ⟨r + r', fun e => by rw [pairing_add_right, hr, hr', add_mul]⟩
    | smul c f _ h1 =>
      obtain ⟨r, hr⟩ := h1
      exact ⟨c * r, fun e => by rw [pairing_smul_right, hr, mul_assoc]⟩
  -- the second alone, by the trade
  have cm : ∀ (e f : V →ₗ[ℝ] ℝ) (w : V ⊗[ℝ] V), pairing e f (TensorProduct.comm ℝ V V w) = pairing f e w := by
    intro e f w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [TensorProduct.comm_tmul, pairing_tmul, pairing_tmul, mul_comm]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have second : ∀ e, pairing u e s = u x * e x := by
    intro e
    rw [← cm, hs, goes_along (twice hC h), TensorProduct.comm_tmul, h.alike_first x hxC, mul_comm]
  obtain ⟨v, hv⟩ := exists_ip u
  have hx0 : x ≠ 0 := by
    intro h0
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hp
    have h1 := X_entry Φ p o o
    rw [← hx, h0, map_zero] at h1
    have : star (p o) * p o = 0 := by simpa using h1.symm
    rcases mul_eq_zero.1 this with h2 | h2
    · exact ho (by simpa using h2)
    · exact ho h2
  have hux := h.sum_pos x hxC hx0
  refine tens_ext fun e f => ?_
  obtain ⟨r, hr⟩ := key (ip f) (by rw [h.tells_all]; trivial)
  have h1 := second (ip f)
  rw [← hv, hr v, ← ip_apply v x, hv, mul_comm] at h1
  have h2 := mul_left_cancel₀ hux.ne' h1
  rw [hr e, pairing_tmul, h2, ip_apply, ip_apply, mul_comm]

theorem Dd_rim (hC : IsProperCone C) (h : WeakHalf C F u T) (p : Fin N → ℂ) : Dd T (X Φ p ⊗ₜ X Φ p) = 0 := by
  rw [Dd_tmul, alike_rim Φ hΦ hC h]; module

/-- **On a line of vectors the even part grows with the square only.** -/
theorem Dd_line (hC : IsProperCone C) (h : WeakHalf C F u T) (p q : Fin N → ℂ) (t : ℝ) :
    Dd T (X Φ p ⊗ₜ X Φ (p + (t : ℂ) • q)) = t ^ 2 • Dd T (X Φ p ⊗ₜ X Φ q) := by
  refine tens_ext fun e f => ?_
  set b : V → V → ℝ := fun y z => pairing (ip e) (ip f) (Dd T (y ⊗ₜ z)) with hb
  set H := X Φ (p + q) - X Φ p - X Φ q with hH
  have add2 : ∀ y z z', b y (z + z') = b y z + b y z' := fun y z z' => by simp only [hb, TensorProduct.tmul_add, map_add]
  have smul2 : ∀ y (c : ℝ) z, b y (c • z) = c * b y z := fun y c z => by
    simp only [hb, TensorProduct.tmul_smul, map_smul, smul_eq_mul]
  have sym : ∀ y z, b y z = b z y := fun y z => by simp only [hb, Dd_swap y z]
  have rim : ∀ p, b (X Φ p) (X Φ p) = 0 := fun p => by simp only [hb, Dd_rim Φ hΦ hC h, map_zero]
  have line : ∀ t : ℝ, 2 * t * b (X Φ p) H + t ^ 2 * (b H H + 2 * b (X Φ p) (X Φ q)) + 2 * t ^ 3 * b H (X Φ q) = 0 := by
    intro t
    have h1 := rim (p + (t : ℂ) • q)
    rw [X_line, ← hH] at h1
    simp only [add2, smul2] at h1
    rw [sym (_ + _) (X Φ p), sym (_ + _) H, sym (_ + _) (X Φ q)] at h1
    simp only [add2, smul2, rim] at h1
    rw [sym H (X Φ p), sym (X Φ q) H, sym (X Φ q) (X Φ p)] at h1
    linarith
  have a0 : b (X Φ p) H = 0 := by
    have l1 := line 1; have l2 := line (-1); have l3 := line 2
    norm_num at l1 l2 l3
    linarith
  show b (X Φ p) (X Φ (p + (t : ℂ) • q)) = _
  rw [X_line, ← hH, add2, add2, smul2, smul2, a0, rim, map_smul, smul_eq_mul]
  ring

/-- **The one place where chances not below nought are used for the even part.** -/
theorem even_step (hC : IsProperCone C) (h : WeakHalf C F u T)
    (hT : ∀ w, mat Φ (Od T w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ) {f : V →ₗ[ℝ] ℝ}
    (hf : ∀ x ∈ C, ∀ y ∈ C, ∀ e : V →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ e z) → 0 ≤ pairing e f (T (x ⊗ₜ y)))
    {p : Fin N → ℂ} (hp : p ≠ 0) (q x : Fin N → ℂ) (hx : p ⬝ᵥ x = 0) :
    0 ≤ pairing (E Φ x) f (Dd T (X Φ p ⊗ₜ X Φ q)) := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 hp
  have ho' : p o ≠ 0 := ho
  have hI : (1 + Complex.I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  -- the rule turned a little, so that the slice of half the trade is of second order
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = -Complex.I * (q ⬝ᵥ x) / (1 + Complex.I) := ⟨_, rfl⟩
  have hα' : α * (1 + Complex.I) = -Complex.I * (q ⬝ᵥ x) := by rw [hα, div_mul_cancel₀ _ hI]
  set x1 : Fin N → ℂ := α • Pi.single o (p o)⁻¹ with hx1
  have px1 : p ⬝ᵥ x1 = α := by
    rw [hx1, dotProduct_smul, dotProduct_single, mul_inv_cancel₀ ho', smul_eq_mul, mul_one]
  set v : Fin N → ℂ := (Complex.I * (q ⬝ᵥ x1)) • p + α • q with hv
  set W := Dd T (X Φ p ⊗ₜ X Φ q) with hW
  set A := pairing (E Φ x) f W with hA
  set B := pairing (E Φ (x + x1)) f W - A - pairing (E Φ x1) f W with hB
  set K := pairing (E Φ x1) f W with hK
  refine OneZero.slope_nonneg (N := |B| + |2⁻¹ * f (X Φ v) + K|) fun t ht ht1 => ?_
  set xt := x + (t : ℂ) • x1 with hxt
  have c1 : p ⬝ᵥ xt = t * α := by rw [hxt, dotProduct_add, dotProduct_smul, hx, px1, zero_add, smul_eq_mul]
  have c2 : (p + (t : ℂ) • q) ⬝ᵥ xt = t * α + t * (q ⬝ᵥ x) + t ^ 2 * (q ⬝ᵥ x1) := by
    rw [add_dotProduct, c1, smul_dotProduct, hxt, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have c3 : (p ⬝ᵥ xt) • (p + (t : ℂ) • q) + (Complex.I * ((p + (t : ℂ) • q) ⬝ᵥ xt)) • p = ((t : ℂ) ^ 2) • v := by
    ext i
    rw [c1, c2, hv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (t * p i) * hα'
  have c4 : pairing (E Φ xt) f (Od T (X Φ p ⊗ₜ X Φ (p + (t : ℂ) • q))) = 2⁻¹ * (t ^ 4 * f (X Φ v)) := by
    rw [← sl_pairing, slice_half Φ hT, c3, X_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_pow,
      Complex.normSq_ofReal]
    ring
  have c5 : pairing (E Φ xt) f W = A + t * B + t ^ 2 * K := by
    rw [hxt, E_line, pairing_add_left, pairing_add_left, pairing_smul_left, pairing_smul_left, sub_eq_add_neg, sub_eq_add_neg,
      pairing_add_left, pairing_add_left, ← neg_one_smul ℝ (E Φ x), ← neg_one_smul ℝ (E Φ x1), pairing_smul_left, pairing_smul_left]
    ring
  have c6 := hf _ (X_in Φ hΦ p) _ (X_in Φ hΦ (p + (t : ℂ) • q)) _ (E_rule Φ hΦ xt)
  have c7 : T (X Φ p ⊗ₜ X Φ (p + (t : ℂ) • q)) = Od T (X Φ p ⊗ₜ X Φ (p + (t : ℂ) • q)) + t ^ 2 • W := by
    rw [hW, ← Dd_line Φ hΦ hC h, Dd, LinearMap.sub_apply]; abel
  rw [c7, map_add, c4, map_smul, smul_eq_mul, c5] at c6
  have c8 : 0 ≤ t ^ 2 * (A + t * B + t ^ 2 * (2⁻¹ * f (X Φ v) + K)) := by linarith
  have c9 := nonneg_of_mul_nonneg_right c8 (pow_pos ht 2)
  have d1 : t * B ≤ t * |B| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
  have d2 : t ^ 2 * (2⁻¹ * f (X Φ v) + K) ≤ t * |2⁻¹ * f (X Φ v) + K| := by
    have e1 : t ^ 2 * (2⁻¹ * f (X Φ v) + K) ≤ t ^ 2 * |2⁻¹ * f (X Φ v) + K| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
    have e2 : t ^ 2 * |2⁻¹ * f (X Φ v) + K| ≤ t * |2⁻¹ * f (X Φ v) + K| :=
      mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    linarith
  have d3 : 0 ≤ t * (A + t * |B| + t * |2⁻¹ * f (X Φ v) + K|) := mul_nonneg ht.le (by linarith)
  nlinarith

/-- **The even part is left as it is.** -/
theorem Dd_zero (hC : IsProperCone C) (h : WeakHalf C F u T)
    (hT : ∀ w, mat Φ (Od T w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ) : Dd T = 0 := by
  -- a rule that is nought at the one of the two
  have one : ∀ (p q x : Fin N → ℂ), p ⬝ᵥ x = 0 → ∀ f : V →ₗ[ℝ] ℝ, pairing (E Φ x) f (Dd T (X Φ p ⊗ₜ X Φ q)) = 0 := by
    intro p q x hx f
    rcases eq_or_ne p 0 with rfl | hp
    · simp [X_zero]
    have hf : f ∈ Submodule.span ℝ F := by rw [h.tells_all]; trivial
    have sum : pairing (E Φ x) u (Dd T (X Φ p ⊗ₜ X Φ q)) = 0 := by
      have m1 := X_in Φ hΦ p; have m2 := X_in Φ hΦ q
      have a1 := h.alike_first _ (hC.add _ m1 _ m2) (E Φ x)
      have a2 := h.alike_first _ m1 (E Φ x)
      have a3 := h.alike_first _ m2 (E Φ x)
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at a1
      rw [Dd_tmul]
      simp only [map_smul, map_sub, map_add, pairing_tmul, smul_eq_mul]
      linarith
    induction hf using Submodule.span_induction with
    | mem f hf =>
      have s1 := even_step Φ hΦ hC h hT (f := f) (fun x hx y hy e he => (h.still x hx y hy e he f hf).1) hp q x hx
      have s2 := even_step Φ hΦ hC h hT (f := u + (-1 : ℝ) • f) (fun x hx y hy e he => by
        rw [pairing_add_right, pairing_smul_right]; linarith [(h.still x hx y hy e he f hf).2]) hp q x hx
      rw [pairing_add_right, pairing_smul_right, sum] at s2
      linarith
    | zero => exact pairing_zero_right _ _
    | add f g _ _ h1 h2 => rw [pairing_add_right, h1, h2, add_zero]
    | smul c f _ h1 => rw [pairing_smul_right, h1, mul_zero]
  -- any rule `E x`
  have all : ∀ (p q x : Fin N → ℂ) (f : V →ₗ[ℝ] ℝ), pairing (E Φ x) f (Dd T (X Φ p ⊗ₜ X Φ q)) = 0 := by
    intro p q x f
    by_cases hq : q ⬝ᵥ x = 0
    · rw [Dd_swap]; exact one q p x hq f
    set c := (p ⬝ᵥ x) / (q ⬝ᵥ x) with hc
    by_cases hp : p ⬝ᵥ x = 0
    · exact one p q x hp f
    have hc0 : c ≠ 0 := div_ne_zero hp hq
    have h1 : (c • q - p) ⬝ᵥ x = 0 := by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hc, div_mul_cancel₀ _ hq, sub_self]
    have h2 := Dd_line Φ hΦ hC h p (c • q - p) 1
    rw [Complex.ofReal_one, one_smul, add_sub_cancel, one_pow, one_smul, X_smul, TensorProduct.tmul_smul, map_smul] at h2
    have h3 : pairing (E Φ x) f (Dd T (X Φ p ⊗ₜ X Φ (c • q - p))) = 0 := by rw [Dd_swap]; exact one _ p x h1 f
    rw [← h2, map_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Complex.normSq_pos.2 hc0).ne'
  have rim : ∀ p q, Dd T (X Φ p ⊗ₜ X Φ q) = 0 := by
    intro p q
    refine tens_ext fun e f => ?_
    obtain ⟨z, hz⟩ := exists_slice (ip f) (Dd T (X Φ p ⊗ₜ X Φ q))
    have z0 : z = 0 := zero_of_E Φ hΦ hC fun x => by
      obtain ⟨g, hg⟩ := exists_ip (E Φ x)
      rw [← hg, ip_apply, real_inner_comm, hz, hg]
      exact all p q x (ip f)
    rw [← hz, z0, inner_zero_left, map_zero]
  have sp : Submodule.span ℝ (Set.range (X Φ)) = ⊤ := by
    have h1 : (Submodule.span ℝ (Set.range (X Φ))).map Φ.toLinearMap = ⊤ :=
      R_top _ fun p => ⟨X Φ p, Submodule.subset_span ⟨p, rfl⟩, by simp [X]⟩
    have h3 := congrArg (Submodule.comap Φ.toLinearMap) h1
    rwa [Submodule.comap_map_eq_of_injective Φ.injective, Submodule.comap_top] at h3
  refine TensorProduct.ext ?_
  refine LinearMap.ext_on sp ?_
  rintro _ ⟨p, rfl⟩
  refine LinearMap.ext_on sp ?_
  rintro _ ⟨q, rfl⟩
  exact rim p q

end Psd

/-- **The weaker demands are enough.** Let `C` be a proper cone in a real space of finite dimension two or more, `F` a list of rules that
tells all, `u` the sum rule. Let the one be still in the cone when the other has been met with a rule of the list or with what is left of the
sum, after one step and after two; let two steps be the trade *up to what each of the two shows alone*; and let two that are alike *each
alone* show after a step what it showed before. Then for some `N ≥ 2` one thing is as a quantum thing with `N` levels, and the step is
half the trade. -/
theorem weak_is_quantum {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V}
    {F : Set (V →ₗ[ℝ] ℝ)} {u : V →ₗ[ℝ] ℝ} {T : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V} (hC : IsProperCone C)
    (hd : 2 ≤ Module.finrank ℝ V) (h : WeakHalf C F u T) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ Φ : V ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ),
      (∀ y, y ∈ C ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef) ∧
      ∀ w, mat Φ (T w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ := by
  obtain ⟨N, hN, Φ, hΦ, hT⟩ := cone_and_odd_part hC hd h
  refine ⟨N, hN, Φ, hΦ, fun w => ?_⟩
  have h0 := Dd_zero Φ hΦ hC h hT
  have : T = Od T := sub_eq_zero.1 h0
  rw [← hT, ← this]

end JustQuantum.Weak
