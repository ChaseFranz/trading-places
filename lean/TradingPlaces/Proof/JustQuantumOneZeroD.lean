import TradingPlaces.Proof.JustQuantumOneZeroB
import TradingPlaces.Proof.JustQuantumOneZeroC

/-!
# The first joint, part D: the new step (step 1.3, part 2)

`p` is a point of the cone that shows the rule `e`: up to a factor `e` is the only rule that is
nought at `p`. `u` is an inner point of the cone with `e(u) = 1`.

What is proved here:
* `new_step`: if a vector `v` is nought on the face of `e`, then `J(p^u)(e,v) = 0`. In other
  words: the vector `w` with `f(w) = J(p^u)(e,f)` for all `f` lies in the span of the face of `e`.

The way. Suppose `J(p^u)(e,v) > 0`. By part C there are `q` near `p`, `d` near `v` and some
`s > 0` such that `E = e + s d` is a rule that is nought at `q`. The rules that are nought at `q`
and one at `u` are all near `e`, so `J(q^u)(g,d)` is above one number `c > 0` for all of them
(`steady`). Now take `J(p^q)(e,E)` in two ways (`clash`).

* By step 1.1 it is `e(q) s J(p^u)(e,d)`, which is not below nought.
* It is also `J(q^p)(E,e)`. For a ray `g` that is nought at `q`, in the place of `E`, steps 1.1
  and 1.2 say that this is at most `- s c g(p)`. `E` lies in the closed hull of such rays, so
  `J(q^p)(E,e)` is at most `- s c E(p)`.

So `E(p) = 0`, so `E` is a multiple of `e`, and `J(p^u)(e,E) = 0`. But it is `s J(p^u)(e,d)`,
which is above nought.
-/

open scoped RealInnerProductSpace Topology
open Filter

namespace JustQuantum

namespace OneZero

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' F : Set V} {J : Four V}

/-- Let two cones be each the dual of the other, both with inner points; `J` any four-linear form;
`u` a point with `g(u)` at least `r |g|` for each rule `g`, for some `r > 0`; `e` a vector with
`e(u) = 1` such that each rule that is nought at `p` is a multiple of `e`; and `c` a number below
`J(p^u)(e,v)`. Then for all `q` near `p` and all `d` near `v`: `J(q^u)(g,d)` is above `c` for each
rule `g` with `g(u) = 1` that is nought at `q`. -/
theorem steady (h : Cones C C') (J : Four V) {e p u v : V} {r : ℝ} (hr : 0 < r)
    (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫) (hue : ⟪e, u⟫ = 1)
    (hall : ∀ g ∈ C', ⟪g, p⟫ = 0 → ∃ t : ℝ, g = t • e) {c : ℝ} (hc : c < J p u e v) :
    ∀ᶠ z : V × V in 𝓝 (p, v), ∀ g ∈ C', ⟪u, g⟫ = 1 → ⟪g, z.1⟫ = 0 → c < J z.1 u g z.2 := by
  have Kc := (asTwo (swap h)).base_compact hr low
  have key : ∀ᶠ z : V × V in 𝓝 (p, v), ∀ g ∈ {g | g ∈ C' ∧ ⟪u, g⟫ = 1},
      (⟪g, z.1⟫ = 0 → c < J z.1 u g z.2) := by
    refine Kc.eventually_forall_of_forall_eventually fun g hg => ?_
    by_cases h0 : ⟪g, p⟫ = 0
    · -- such a `g` is `e`
      obtain ⟨t, ht⟩ := hall g hg.1 h0
      have ht1 : t = 1 := by
        have := hg.2
        rwa [ht, inner_smul_right, real_inner_comm, hue, mul_one] at this
      rw [ht1, one_smul] at ht
      have c1 : Continuous fun y : (V × V) × V => J y.1.1 u y.2 y.1.2 := by fun_prop
      have t1 := c1.tendsto ((p, v), g)
      rw [ht] at t1 ⊢
      filter_upwards [t1.eventually_const_lt hc] with y hy _
      exact hy
    · have c1 : Continuous fun y : (V × V) × V => ⟪y.2, y.1.1⟫ := by fun_prop
      filter_upwards [(c1.tendsto ((p, v), g)).eventually_ne h0] with y hy h1
      exact absurd h1 hy
  filter_upwards [key] with z hz g hg hg1 h0
  exact hz g ⟨hg, hg1⟩ h0

variable (h : Used C C' F J)
include h

/-- The two ways of reading `J(p^q)(e,E)` cannot both hold. Let two cones, a list and `J` be as in
`Used`; `u` a point with `g(u)` at least `r |g|` for each rule `g`, for some `r > 0`; `e` a ray of
the cone of rules with `e(u) = 1`; `p` a point of the cone at which `e` is nought and at which
each rule that is nought is a multiple of `e`; `q` a point of the cone; `s > 0`; and `e + s d` a
rule that is nought at `q`. Then it cannot be that `J(p^u)(e,d)` is above nought and that
`J(q^u)(g,d)` is above some `c > 0` for each rule `g` with `g(u) = 1` that is nought at `q`. -/
theorem clash {e p q u d : V} {r : ℝ} (hr : 0 < r) (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫)
    (he : Ray C' e) (hue : ⟪e, u⟫ = 1) (hp : p ∈ C) (hep : ⟪e, p⟫ = 0)
    (hall : ∀ g ∈ C', ⟪g, p⟫ = 0 → ∃ t : ℝ, g = t • e) (hq : q ∈ C) {s : ℝ} (hs : 0 < s)
    (hE : e + s • d ∈ C') (hEq : ⟪e + s • d, q⟫ = 0) {c : ℝ} (hc : 0 < c) (h1 : 0 < J p u e d)
    (h2 : ∀ g ∈ C', ⟪u, g⟫ = 1 → ⟪g, q⟫ = 0 → c < J q u g d) : False := by
  have hd := h.toCones
  have val : J p u e (e + s • d) = s * J p u e d := by
    rw [map_add, map_smul, alike_zero h, zero_add, smul_eq_mul]
  -- the first way
  have first : 0 ≤ J p q e (e + s • d) := by
    have := split h hp he hep q u (e + s • d)
    rw [hue, one_mul, val] at this
    rw [this]
    exact mul_nonneg (nonneg hd hq he.1) (mul_pos hs h1).le
  -- the second way, first for a ray
  have ray : ∀ g, Ray C' g → ⟪q, g⟫ = 0 → J q p g e + s * c * ⟪p, g⟫ ≤ 0 := by
    intro g hg hqg
    have hgq : ⟪g, q⟫ = 0 := by rw [real_inner_comm]; exact hqg
    have z : J q u g (e + s • d) = 0 :=
      (asTwo (swap hd)).face_span hq (J q u g)
        (fun y hy h0 => both h hq hg hy hgq (by rw [real_inner_comm]; exact h0) u) _ hE
        (by rw [real_inner_comm]; exact hEq)
    rw [map_add, map_smul, smul_eq_mul] at z
    have hT := Lists.TwoCones.pos_of_low hr (low g hg.1) hg.2.1
    have h3 := h2 ((⟪u, g⟫)⁻¹ • g) (smul_in (swap hd) hg.1 (inv_nonneg.2 hT.le))
      (by rw [inner_smul_right, inv_mul_cancel₀ hT.ne'])
      (by rw [inner_smul_left, hgq, mul_zero])
    have h4 : J q u ((⟪u, g⟫)⁻¹ • g) d = (⟪u, g⟫)⁻¹ * J q u g d := by
      rw [map_smul]; rfl
    rw [h4, lt_inv_mul_iff₀ hT] at h3
    have h5 := split h hq hg hgq p u e
    rw [real_inner_comm u g] at h5
    have h6 : 0 ≤ ⟪g, p⟫ := nonneg hd hp hg.1
    have h7 := mul_nonneg (mul_nonneg h6 hs.le) (sub_nonneg.2 h3.le)
    refine le_of_mul_le_mul_left ?_ hT
    rw [mul_zero, mul_add, h5, real_inner_comm g p]
    have h8 : J q u g e = -(s * J q u g d) := by linarith
    rw [h8]
    linarith
  -- and so for the rule itself
  have second : J q p (e + s • d) e + s * c * ⟪p, e + s • d⟫ ≤ 0 :=
    face_le (swap hd) hq ((J q p).flip e + (s * c) • innerSL ℝ p)
      (fun g hg hqg => ray g hg hqg) _ hE (by rw [real_inner_comm]; exact hEq)
  have same : J q p (e + s • d) e = J p q e (e + s • d) := by
    rw [h.skew p q, h.skew' p q e, neg_neg]
  have h4 : ⟪e + s • d, p⟫ = 0 := by
    refine le_antisymm ?_ (nonneg hd hp hE)
    rw [same, real_inner_comm] at second
    have h5 : s * c * ⟪e + s • d, p⟫ ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h5 (mul_pos hs hc)
  obtain ⟨t, ht⟩ := hall _ hE h4
  rw [ht, map_smul, alike_zero h, smul_zero] at val
  exact (mul_pos hs h1).ne val

/-- Step 1.3 with "not above nought" in the place of "nought"; the conditions are those of
`new_step`. -/
theorem new_step_le {e p u v : V} {r : ℝ} (hr : 0 < r) (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫)
    (he : Ray C' e) (hue : ⟪e, u⟫ = 1) (hp : p ∈ C) (hep : ⟪e, p⟫ = 0)
    (hall : ∀ g ∈ C', ⟪g, p⟫ = 0 → ∃ t : ℝ, g = t • e)
    (hv : ∀ x ∈ C, ⟪e, x⟫ = 0 → ⟪v, x⟫ = 0) : J p u e v ≤ 0 := by
  by_contra hneg
  push Not at hneg
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hneg
  have hc : 0 < J p u e v / 2 := half_pos hneg
  have e1 := steady h.toCones J hr low hue hall (half_lt_self hneg)
  have c1 : Continuous fun z : V × V => J p u e z.2 := by fun_prop
  have e2 : ∀ᶠ z : V × V in 𝓝 (p, v), 0 < J p u e z.2 :=
    (c1.tendsto (p, v)).eventually_const_lt hneg
  obtain ⟨s, hs, q, hq, d, ⟨g1, g2⟩, hE, hEq⟩ :=
    nearby h.toCones hp hp0 he.1 hep hv (e1.and e2)
  exact clash h hr low he hue hp hep hall hq hs hE hEq hc g2 g1

/-- **Step 1.3, the new step.** Let two cones, a list and `J` be as in `Used`; `u` a point with
`g(u)` at least `r |g|` for each rule `g`, for some `r > 0`; `e` a ray of the cone of rules with
`e(u) = 1`; `p` a point of the cone at which `e` is nought and at which each rule that is nought
is a multiple of `e`; and `v` a vector that is nought at each point of the cone at which `e` is
nought. Then `J(p^u)(e,v) = 0`. -/
theorem new_step {e p u v : V} {r : ℝ} (hr : 0 < r) (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫)
    (he : Ray C' e) (hue : ⟪e, u⟫ = 1) (hp : p ∈ C) (hep : ⟪e, p⟫ = 0)
    (hall : ∀ g ∈ C', ⟪g, p⟫ = 0 → ∃ t : ℝ, g = t • e)
    (hv : ∀ x ∈ C, ⟪e, x⟫ = 0 → ⟪v, x⟫ = 0) : J p u e v = 0 := by
  have h1 := new_step_le h hr low he hue hp hep hall hv
  have h2 := new_step_le h (v := -v) hr low he hue hp hep hall
    (fun x hx h0 => by rw [inner_neg_left, hv x hx h0, neg_zero])
  rw [map_neg] at h2
  linarith

end OneZero

end JustQuantum
