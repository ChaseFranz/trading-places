import Mathlib

/-!
# Many small steps make a flow (part 4, the list alone, file 1 of 6)

What is proved: let two families of linear maps start at the map that changes nothing, and let
them set out in the same direction. Then many small steps of the one come as near as one likes to
as many small steps of the other. If the second is a flow (its steps add up), and if each map of
the first leads from a closed set into itself, then each map of the flow does so, too
(`flow_keeps`, `keeps_of_forms`).

The way in plain words: the difference of two products of `k` factors is a sum of `k` terms, each
with one difference of two factors in it. For steps of the size `t / k` such a difference is much
smaller than `1 / k`. So the sum goes to nought.
-/

namespace HalfATrade.AnyNumber.FromList

open Filter Topology

section ring

variable {A : Type*} [NormedRing A]

theorem norm_pow_mul_le {a : A} {M : ℝ} (ha : ‖a‖ ≤ M) (c : A) (k : ℕ) :
    ‖a ^ k * c‖ ≤ M ^ k * ‖c‖ := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖a ^ (k + 1) * c‖ = ‖a * (a ^ k * c)‖ := by rw [pow_succ', mul_assoc]
      _ ≤ ‖a‖ * ‖a ^ k * c‖ := norm_mul_le _ _
      _ ≤ M * (M ^ k * ‖c‖) := mul_le_mul ha ih (norm_nonneg _) hM
      _ = M ^ (k + 1) * ‖c‖ := by ring

/-- If `a` and `b` have norms of at most `M`, and `M` is one at least, then the norm of the
difference of their `k`-th powers is at most `k * M ^ k` times that of their difference. -/
theorem norm_pow_sub_pow_le {a b : A} {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * M ^ k * ‖a - b‖ := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  induction k with
  | zero => simp
  | succ k ih =>
    have h : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h1 := norm_pow_mul_le ha (a - b) k
    have h2 : ‖(a ^ k - b ^ k) * b‖ ≤ (k * M ^ k * ‖a - b‖) * M :=
      (norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity))
    have h3 : M ^ k * ‖a - b‖ ≤ M ^ k * M * ‖a - b‖ := by
      have : M ^ k ≤ M ^ k * M := le_mul_of_one_le_right (by positivity) hM
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    rw [h]
    refine (norm_add_le _ _).trans ?_
    push_cast
    calc ‖a ^ k * (a - b)‖ + ‖(a ^ k - b ^ k) * b‖
        ≤ M ^ k * M * ‖a - b‖ + (k * M ^ k * ‖a - b‖) * M := add_le_add (h1.trans h3) h2
      _ = (k + 1) * M ^ (k + 1) * ‖a - b‖ := by ring

/-- **Many small steps.** Take two families, both one at nought and with the same derivative
there. Then the difference of the `k`-th powers of their values at `t / k` goes to nought as `k`
grows. -/
theorem pow_close [NormedSpace ℝ A] {f g : ℝ → A} {L : A} (h1 : ‖(1 : A)‖ ≤ 1) (f0 : f 0 = 1)
    (g0 : g 0 = 1) (hf : HasDerivAt f L 0) (hg : HasDerivAt g L 0) (t : ℝ) :
    Tendsto (fun k : ℕ => f (t / k) ^ k - g (t / k) ^ k) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ => t / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨C, hC, hCf⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨D, hD, hDg⟩ := hg.isBigO_sub.exists_pos
  have hd : HasDerivAt (fun s => f s - g s) 0 0 := by simpa using hf.fun_sub hg
  have hlo := hd.isLittleO
  have key : ∀ δ > 0, ∀ᶠ k : ℕ in atTop,
      ‖f (t / k) ^ k - g (t / k) ^ k‖ ≤ Real.exp ((C + D) * |t|) * |t| * δ := by
    intro δ hδ
    filter_upwards [hs.eventually hCf.bound, hs.eventually hDg.bound, hs.eventually (hlo.def hδ),
      eventually_gt_atTop 0] with k h2 h3 h4 hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    simp only [f0, g0, sub_zero, sub_self, smul_zero, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      at h2 h3 h4
    have hx : 0 ≤ (C + D) * |t| / k := by positivity
    have hf' : ‖f (t / k)‖ ≤ 1 + (C + D) * |t| / k := by
      have h5 : ‖f (t / k)‖ ≤ ‖(1 : A)‖ + ‖f (t / k) - 1‖ := by
        simpa using norm_add_le (1 : A) (f (t / k) - 1)
      have h6 : C * (|t| / k) ≤ (C + D) * |t| / k := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hg' : ‖g (t / k)‖ ≤ 1 + (C + D) * |t| / k := by
      have h5 : ‖g (t / k)‖ ≤ ‖(1 : A)‖ + ‖g (t / k) - 1‖ := by
        simpa using norm_add_le (1 : A) (g (t / k) - 1)
      have h6 : D * (|t| / k) ≤ (C + D) * |t| / k := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h7 := norm_pow_sub_pow_le (by linarith) hf' hg' k
    have h8 : (1 + (C + D) * |t| / k) ^ k ≤ Real.exp ((C + D) * |t|) := by
      calc (1 + (C + D) * |t| / k) ^ k ≤ (Real.exp ((C + D) * |t| / k)) ^ k := by
            refine pow_le_pow_left₀ (by linarith) ?_ k
            linarith [Real.add_one_le_exp ((C + D) * |t| / k)]
        _ = Real.exp ((C + D) * |t|) := by
            rw [← Real.exp_natCast_mul]; congr 1; field_simp
    calc ‖f (t / k) ^ k - g (t / k) ^ k‖
        ≤ k * (1 + (C + D) * |t| / k) ^ k * ‖f (t / k) - g (t / k)‖ := h7
      _ ≤ k * Real.exp ((C + D) * |t|) * (δ * (|t| / k)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h8 hk'.le) h4 (norm_nonneg _)
            (by positivity)
      _ = Real.exp ((C + D) * |t|) * |t| * δ := by field_simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hE : 0 ≤ Real.exp ((C + D) * |t|) * |t| := by positivity
  filter_upwards [key (ε / (Real.exp ((C + D) * |t|) * |t| + 1)) (by positivity)] with k hk
  rw [dist_zero_right]
  refine hk.trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

end ring

/-- **A flow keeps what small steps keep.** `K` is a closed set of a complex normed space. The
maps `f t` are linear and continuous, they lead from `K` into `K`, and `f 0` changes nothing. The
maps `g t` are linear and continuous, too, and a flow: `g (s + t)` is `g s` after `g t`, and `g 0`
changes nothing. At nought both families have the same derivative. Then each `g t` leads from `K`
into `K`. -/
theorem flow_keeps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Set E}
    (hK : IsClosed K) {f g : ℝ → E →L[ℂ] E} {L : E →L[ℂ] E} (f0 : f 0 = 1) (g0 : g 0 = 1)
    (hf : HasDerivAt f L 0) (hg : HasDerivAt g L 0) (hadd : ∀ s t, g (s + t) = g s * g t)
    (hfK : ∀ t, ∀ x ∈ K, f t x ∈ K) (t : ℝ) {x : E} (hx : x ∈ K) : g t x ∈ K := by
  have h1 := pow_close (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)) f0 g0 hf hg t
  have hpow : ∀ (s : ℝ) (k : ℕ), g s ^ k = g (k * s) := by
    intro s k
    induction k with
    | zero => simp [g0]
    | succ k ih => rw [pow_succ, ih, ← hadd]; congr 1; push_cast; ring
  have h2 : Tendsto (fun k : ℕ => (f (t / k) ^ k) x) atTop (𝓝 (g t x)) := by
    have h3 : Tendsto (fun k : ℕ => (f (t / k) ^ k - g (t / k) ^ k) x + g t x) atTop
        (𝓝 ((0 : E →L[ℂ] E) x + g t x)) :=
      ((ContinuousLinearMap.apply ℂ E x).continuous.tendsto _ |>.comp h1).add tendsto_const_nhds
    simp only [_root_.zero_apply, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [hpow, mul_div_cancel₀ _ hk']
    simp
  refine hK.mem_of_tendsto h2 (Eventually.of_forall fun k => ?_)
  have h4 : ∀ j : ℕ, (f (t / k) ^ j) x ∈ K := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [pow_succ']; exact hfK _ _ ih
  exact h4 k

/-! ### The form in which it is used -/

section derivatives

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem deriv_one {s c : ℝ → ℂ} {σ : ℂ} (hs : HasDerivAt s σ 0) (hc : HasDerivAt c 0 0)
    (s0 : s 0 = 0) (c0 : c 0 = 0) (a₀ a₁ a₂ a₃ a₄ a₅ : G) :
    HasDerivAt (fun θ : ℝ => a₀ + s θ • a₁ + c θ • a₂ + (c θ * c θ) • a₃ + (c θ * s θ) • a₄ +
      (s θ * s θ) • a₅) (σ • a₁) 0 := by
  have h := (((((hs.smul_const a₁).const_add a₀).fun_add (hc.smul_const a₂)).fun_add
    ((hc.fun_mul hc).smul_const a₃)).fun_add ((hc.fun_mul hs).smul_const a₄)).fun_add
    ((hs.fun_mul hs).smul_const a₅)
  simpa [s0, c0] using h

theorem deriv_two {u v : ℝ → ℂ} {μ ν : ℂ} (hu : HasDerivAt u μ 0) (hv : HasDerivAt v ν 0)
    (u0 : u 0 = 0) (v0 : v 0 = 0) (b₀ b₁ b₂ b₃ : G) :
    HasDerivAt (fun θ : ℝ => b₀ + u θ • b₁ + v θ • b₂ + (u θ * v θ) • b₃)
      (μ • b₁ + ν • b₂) 0 := by
  have h := (((hu.smul_const b₁).const_add b₀).fun_add (hv.smul_const b₂)).fun_add
    ((hu.fun_mul hv).smul_const b₃)
  simpa [u0, v0] using h

end derivatives

/-- **The same on any complex space of finitely many dimensions,** for two families of linear maps
`f` and `g` that are written out in the way in which they come up below. The numbers `s`, `c`,
`u`, `v` hang on the angle. They are nought at nought and have the derivatives `σ`, `0`, `μ`, `ν`
there. The first orders of `f` and `g` are the same, `g (s + t)` is `g s` after `g t`, and each `f
t` leads from the closed set `K` into `K`. Then each `g t` leads from `K` into `K`. -/
theorem keeps_of_forms {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] {K : Set V}
    (hK : IsClosed K) {f g : ℝ → V →ₗ[ℂ] V} {s c u v : ℝ → ℂ} {σ μ ν : ℂ}
    (hs : HasDerivAt s σ 0) (hc : HasDerivAt c 0 0) (hu : HasDerivAt u μ 0)
    (hv : HasDerivAt v ν 0) (s0 : s 0 = 0) (c0 : c 0 = 0) (u0 : u 0 = 0) (v0 : v 0 = 0)
    {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ : V →ₗ[ℂ] V}
    (hf : ∀ θ, f θ = 1 + s θ • a₁ + c θ • a₂ + (c θ * c θ) • a₃ + (c θ * s θ) • a₄ +
      (s θ * s θ) • a₅)
    (hg : ∀ θ, g θ = 1 + u θ • b₁ + v θ • b₂ + (u θ * v θ) • b₃)
    (hsame : σ • a₁ = μ • b₁ + ν • b₂) (hadd : ∀ s t, g (s + t) = g s * g t)
    (hfK : ∀ t, ∀ x ∈ K, f t x ∈ K) (t : ℝ) {x : V} (hx : x ∈ K) : g t x ∈ K := by
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  let S : (V →ₗ[ℂ] V) →ₗ[ℂ]
      ((Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ e.toLinearEquiv.conj.toLinearMap
  have hS : ∀ A y, S A y = e (A (e.symm y)) := fun A y => rfl
  have S1 : S 1 = 1 := by ext1 y; simp [hS]
  have Smul : ∀ A B, S (A * B) = S A * S B := by intro A B; ext1 y; simp [hS]
  have hK' : IsClosed (e.symm ⁻¹' K) := hK.preimage e.symm.continuous
  have h := flow_keeps (f := fun θ => S (f θ)) (g := fun θ => S (g θ)) (L := σ • S a₁) hK'
    (by simp [hf, s0, c0, S1]) (by simp [hg, u0, v0, S1]) ?_ ?_ ?_ ?_ t (x := e x)
    (by simpa using hx)
  · simpa [hS] using h
  · have := deriv_one hs hc s0 c0 (S 1) (S a₁) (S a₂) (S a₃) (S a₄) (S a₅)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    simp only [hf, map_add, map_smul]
  · have := deriv_two hu hv u0 v0 (S 1) (S b₁) (S b₂) (S b₃)
    rw [← map_smul, ← map_smul, ← map_add, ← hsame, map_smul] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    simp only [hg, map_add, map_smul]
  · intro p q; simp only [hadd, Smul]
  · intro p y hy
    simpa [hS] using hfK p _ hy

end HalfATrade.AnyNumber.FromList
