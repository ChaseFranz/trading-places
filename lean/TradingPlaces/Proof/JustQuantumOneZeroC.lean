import TradingPlaces.Proof.JustQuantumOneZeroA

/-!
# The first joint, part C: rules near a given one (the lowest points of step 1.3, part 2)

Here are only two cones, each the dual of the other, both with inner points; `J` does not occur.
Let `e` be a rule, `p` a point of the cone with `e(p) = 0`, and `v` a vector that is nought on the
face of `e`, that is, at each point of the cone at which `e` is nought. Take an inner rule `u'`
with `u'(p) = 1`. The *base* is the part of the cone where `u' = 1`; it is compact.

What is proved here:
* `lowest`: for `s > 0` take a point `q` of the base at which `e(x) + s v(x) + s |x - p|^2` is
  smallest. Then `e + s d` is a rule, where `d = v + 2 (q - p) + k u'` with the number `k` that
  makes it nought at `q`.
* `close_by`: for small `s` such a `q` is as close to `p` as one likes.
* `nearby`: so there are a point `q` of the cone near `p`, a vector `d` near `v` and some `s > 0`
  such that `e + s d` is a rule that is nought at `q`.

The way. At a smallest point the slope towards each other point of the base is not below nought;
this says that `e + s d` is not below nought on the base, and so on the cone. At `p` the value is
nought, so at `q` it is not above nought. On the base away from `p` it is above nought for small
`s`: where `e` is above nought by continuity, and where `e` is nought because `v` is nought there
too; the base is compact, so one bound for `s` does for all. The number `k` lies between
`|q - p|^2 - 2 (q - p).q` and `- v(q) - 2 (q - p).q`, and both tend to nought as `q` tends to `p`.
-/

open scoped RealInnerProductSpace Topology
open Filter

namespace JustQuantum

namespace OneZero

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V}

/-- If `t G + t^2 N` is not below nought for all `t` above nought and up to one, then `G` is not
below nought. -/
theorem slope_nonneg {G N : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * G + t ^ 2 * N) : 0 ≤ G := by
  have lim : Tendsto (fun t : ℝ => G + t * N) (𝓝[>] 0) (𝓝 G) := by
    have : Continuous fun t : ℝ => G + t * N := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine ge_of_tendsto lim ?_
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, small] with t ht ht1
  have h1 := h t ht ht1
  have h2 : t * G + t ^ 2 * N = t * (G + t * N) := by ring
  rw [h2] at h1
  exact nonneg_of_mul_nonneg_right h1 ht

variable (h : Cones C C')
include h

/-- Let two cones be each the dual of the other, both with inner points; `u'` a vector with
`u'(y)` at least `r |y|` on the cone, for some `r > 0`; `p` a point of the cone with `u'(p) = 1`;
`e` and `v` any vectors; and `s > 0`. Then there are a point `q` of the cone with `u'(q) = 1` and
a number `k` such that `e(q) + s v(q) + s |q - p|^2` is at most `e(p) + s v(p)`, and
`e + s (v + 2 (q - p) + k u')` is a rule and nought at `q`. -/
theorem lowest {u' p : V} {r : ℝ} (hr : 0 < r) (low : ∀ y ∈ C, r * ‖y‖ ≤ ⟪u', y⟫) (hp : p ∈ C)
    (hp1 : ⟪u', p⟫ = 1) (e v : V) {s : ℝ} (hs : 0 < s) :
    ∃ q ∈ C, ∃ k : ℝ, ⟪u', q⟫ = 1 ∧
      ⟪e, q⟫ + s * ⟪v, q⟫ + s * ‖q - p‖ ^ 2 ≤ ⟪e, p⟫ + s * ⟪v, p⟫ ∧
      e + s • (v + (2 : ℝ) • (q - p) + k • u') ∈ C' ∧
      ⟪e + s • (v + (2 : ℝ) • (q - p) + k • u'), q⟫ = 0 := by
  have Bc := (asTwo h).base_compact hr low
  obtain ⟨q, ⟨hqC, hq1⟩, hmin⟩ := Bc.exists_isMinOn ⟨p, hp, hp1⟩
    (f := fun y => ⟪e, y⟫ + s * ⟪v, y⟫ + s * ‖y - p‖ ^ 2) (by fun_prop)
  have hmin' : ∀ y ∈ C, ⟪u', y⟫ = 1 →
      ⟪e, q⟫ + s * ⟪v, q⟫ + s * ‖q - p‖ ^ 2 ≤ ⟪e, y⟫ + s * ⟪v, y⟫ + s * ‖y - p‖ ^ 2 :=
    fun y hy hy1 => hmin (show y ∈ {y | y ∈ C ∧ ⟪u', y⟫ = 1} from ⟨hy, hy1⟩)
  set k : ℝ := -(⟪e, q⟫ / s + ⟪v, q⟫ + 2 * ⟪q - p, q⟫) with hk
  have hsk : s * k = -(⟪e, q⟫ + s * ⟪v, q⟫ + 2 * s * ⟪q - p, q⟫) := by
    rw [hk]; field_simp
  have val : ∀ y, ⟪e + s • (v + (2 : ℝ) • (q - p) + k • u'), y⟫
      = ⟪e, y⟫ + s * ⟪v, y⟫ + 2 * s * ⟪q - p, y⟫ + s * k * ⟪u', y⟫ := by
    intro y
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  -- the slope towards another point of the base
  have first : ∀ y ∈ C, ⟪u', y⟫ = 1 →
      0 ≤ ⟪e, y - q⟫ + s * ⟪v, y - q⟫ + 2 * s * ⟪q - p, y - q⟫ := by
    intro y hy hy1
    refine slope_nonneg (N := s * ‖y - q‖ ^ 2) fun t ht ht1 => ?_
    have m : (1 - t) • q + t • y ∈ C :=
      add_in h (smul_in h hqC (by linarith)) (smul_in h hy ht.le)
    have m1 : ⟪u', (1 - t) • q + t • y⟫ = 1 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hq1, hy1]; ring
    have e1 : (1 - t) • q + t • y = q + t • (y - q) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have h1 := hmin' _ m m1
    have e2 : q + t • (y - q) - p = (q - p) + t • (y - q) := by abel
    rw [e1, e2, norm_add_sq_real, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    linarith
  refine ⟨q, hqC, k, hq1, ?_, ?_, ?_⟩
  · have := hmin' p hp hp1
    simpa using this
  · rw [h.dual']
    intro y hy
    rw [real_inner_comm]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hpos := Lists.TwoCones.pos_of_low hr (low y hy) hy0
    have hy1 : ⟪u', (⟪u', y⟫)⁻¹ • y⟫ = 1 := by
      rw [inner_smul_right, inv_mul_cancel₀ hpos.ne']
    have h1 := first _ (smul_in h hy (inv_nonneg.2 hpos.le)) hy1
    have h2 : 0 ≤ ⟪e + s • (v + (2 : ℝ) • (q - p) + k • u'), (⟪u', y⟫)⁻¹ • y⟫ := by
      rw [val, hy1, mul_one, hsk]
      rw [inner_sub_right, inner_sub_right, inner_sub_right] at h1
      linarith
    rw [inner_smul_right] at h2
    exact nonneg_of_mul_nonneg_right h2 (inv_pos.2 hpos)
  · rw [val, hq1, mul_one, hsk]; ring

/-- Let two cones be each the dual of the other, both with inner points; `u'` a vector with
`u'(y)` at least `r |y|` on the cone, for some `r > 0`; `p` any point; `e` a rule; `v` a vector
that is nought at each point of the cone at which `e` is nought; and `ε > 0`. Then for each small
enough `s > 0`: each point `x` of the cone with `u'(x) = 1` and `e(x) + s v(x) + s |x - p|^2` not
above nought is closer to `p` than `ε`. -/
theorem close_by {u' : V} {r : ℝ} (hr : 0 < r) (low : ∀ y ∈ C, r * ‖y‖ ≤ ⟪u', y⟫) (p : V)
    {e v : V} (he : e ∈ C') (hv : ∀ x ∈ C, ⟪e, x⟫ = 0 → ⟪v, x⟫ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < s → ∀ x ∈ C, ⟪u', x⟫ = 1 →
      ⟪e, x⟫ + s * ⟪v, x⟫ + s * ‖x - p‖ ^ 2 ≤ 0 → ‖x - p‖ < ε := by
  have Bc := (asTwo h).base_compact hr low
  have key : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ {y | y ∈ C ∧ ⟪u', y⟫ = 1},
      (0 < s → x ∈ C → ⟪e, x⟫ + s * ⟪v, x⟫ + s * ‖x - p‖ ^ 2 ≤ 0 → ‖x - p‖ < ε) := by
    refine Bc.eventually_forall_of_forall_eventually fun x hx => ?_
    rcases (nonneg h hx.1 he).lt_or_eq with hpos | hzero
    · have c1 : Continuous fun z : ℝ × V =>
          ⟪e, z.2⟫ + z.1 * ⟪v, z.2⟫ + z.1 * ‖z.2 - p‖ ^ 2 := by fun_prop
      have := c1.tendsto (0, x)
      simp only [zero_mul, add_zero] at this
      filter_upwards [this.eventually_const_lt hpos] with z hz _ _ hle
      exact absurd hz (not_lt.2 hle)
    · by_cases hnear : ‖x - p‖ < ε
      · have c1 : Continuous fun z : ℝ × V => ‖z.2 - p‖ := by fun_prop
        filter_upwards [(c1.tendsto (0, x)).eventually_lt_const hnear] with z hz _ _ _
        exact hz
      · have c1 : Continuous fun z : ℝ × V => ⟪v, z.2⟫ + ‖z.2 - p‖ ^ 2 := by fun_prop
        have pos : 0 < ⟪v, x⟫ + ‖x - p‖ ^ 2 := by
          rw [hv x hx.1 hzero.symm, zero_add]
          exact pow_pos (lt_of_lt_of_le hε (not_lt.1 hnear)) 2
        filter_upwards [(c1.tendsto (0, x)).eventually_const_lt pos] with z hz hs hzC hle
        exfalso
        have h1 := nonneg h hzC he
        have h2 := mul_pos hs hz
        linarith
  filter_upwards [key] with s hs hpos x hx hx1 hle
  exact hs x ⟨hx, hx1⟩ hpos hx hle

/-- Let two cones be each the dual of the other, both with inner points; `p` a point of the cone
that is not nought; `e` a rule with `e(p) = 0`; and `v` a vector that is nought at each point of
the cone at which `e` is nought. Then whatever holds for all pairs near `(p, v)` holds for some
pair `(q, d)` such that `q` is in the cone and, for some `s > 0`, the vector `e + s d` is a rule
that is nought at `q`. -/
theorem nearby {p e v : V} (hp : p ∈ C) (hp0 : p ≠ 0) (he : e ∈ C') (hep : ⟪e, p⟫ = 0)
    (hv : ∀ x ∈ C, ⟪e, x⟫ = 0 → ⟪v, x⟫ = 0) {P : V × V → Prop} (hP : ∀ᶠ z in 𝓝 (p, v), P z) :
    ∃ s : ℝ, 0 < s ∧ ∃ q ∈ C, ∃ d : V, P (q, d) ∧ e + s • d ∈ C' ∧ ⟪e + s • d, q⟫ = 0 := by
  -- an inner rule that is one at `p`
  obtain ⟨u', r, hr, low, hp1⟩ : ∃ u' : V, ∃ r : ℝ, 0 < r ∧ (∀ y ∈ C, r * ‖y‖ ≤ ⟪u', y⟫) ∧
      ⟪u', p⟫ = 1 := by
    obtain ⟨u, -, r, hr, low⟩ := (asTwo h).low
    have hpos := Lists.TwoCones.pos_of_low hr (low p hp) hp0
    refine ⟨(⟪u, p⟫)⁻¹ • u, (⟪u, p⟫)⁻¹ * r, mul_pos (inv_pos.2 hpos) hr, fun y hy => ?_, ?_⟩
    · rw [inner_smul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left (low y hy) (inv_nonneg.2 hpos.le)
    · rw [inner_smul_left]
      exact inv_mul_cancel₀ hpos.ne'
  have hvp := hv p hp hep
  -- the lowest points `q s` and the numbers `k s`
  have ex : ∀ s : ℝ, ∃ q : V, ∃ k : ℝ, 0 < s → q ∈ C ∧ ⟪u', q⟫ = 1 ∧
      ⟪e, q⟫ + s * ⟪v, q⟫ + s * ‖q - p‖ ^ 2 ≤ 0 ∧
      e + s • (v + (2 : ℝ) • (q - p) + k • u') ∈ C' ∧
      ⟪e + s • (v + (2 : ℝ) • (q - p) + k • u'), q⟫ = 0 := by
    intro s
    by_cases hs : 0 < s
    · obtain ⟨q, hq, k, h1, h2, h3, h4⟩ := lowest h hr low hp hp1 e v hs
      rw [hep, hvp, mul_zero, add_zero] at h2
      exact ⟨q, k, fun _ => ⟨hq, h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hs⟩
  choose q k hqk using ex
  -- the lowest points tend to `p`
  have tq : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hc := nhdsWithin_le_nhds (s := Set.Ioi 0) (close_by h hr low p he hv hε)
    filter_upwards [self_mem_nhdsWithin, hc] with s hs hc
    obtain ⟨a1, a2, a3, -, -⟩ := hqk s hs
    rw [dist_eq_norm]
    exact hc hs _ a1 a2 a3
  -- the numbers tend to nought
  have tk : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have c1 : Continuous fun x : V => ‖x - p‖ ^ 2 - 2 * ⟪x - p, x⟫ := by fun_prop
    have c2 : Continuous fun x : V => -⟪v, x⟫ - 2 * ⟪x - p, x⟫ := by fun_prop
    have t1 := (c1.tendsto p).comp tq
    have t2 := (c2.tendsto p).comp tq
    simp only [sub_self, norm_zero, inner_zero_left, hvp, neg_zero, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at t1 t2
    have eqn : ∀ s, 0 < s →
        ⟪e, q s⟫ + s * ⟪v, q s⟫ + 2 * s * ⟪q s - p, q s⟫ + s * k s = 0 := by
      intro s hs
      obtain ⟨-, a2, -, -, a5⟩ := hqk s hs
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, a2] at a5
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      have a3 := (hqk s hs').2.2.1
      have a6 := eqn s hs'
      refine le_of_mul_le_mul_left ?_ hs'
      simp only [Function.comp_apply]
      linarith
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      have a1 := nonneg h (hqk s hs').1 he
      have a6 := eqn s hs'
      refine le_of_mul_le_mul_left ?_ hs'
      simp only [Function.comp_apply]
      linarith
  have td : Tendsto (fun s => v + (2 : ℝ) • (q s - p) + k s • u') (𝓝[>] 0) (𝓝 v) := by
    have := ((tq.sub_const p).const_smul (2 : ℝ)).const_add v |>.add (tk.smul_const u')
    simpa using this
  have hPs := (tq.prodMk_nhds td).eventually hP
  obtain ⟨s, hPs, hs⟩ := (hPs.and self_mem_nhdsWithin).exists
  obtain ⟨a1, -, -, a4, a5⟩ := hqk s hs
  exact ⟨s, hs, q s, a1, _, hPs, a4, a5⟩

end OneZero

end JustQuantum
