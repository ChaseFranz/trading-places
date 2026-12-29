import TradingPlaces.Proof.JustQuantumOneZeroA
import TradingPlaces.Proof.JustQuantumOneZeroC

/-!
# Three demands, asked of each alone: the first joint (part 5)

A copy of the first joint of part 2 with a weaker bound. Only the structure `Used` and the
proof of `split_list` differ from the files copied. It shows: for the first joint it is enough that,
where a rule `e` is nought at `x`, the size of `J(x∧y)(e,f)` is at most `w(x) e(y)`, with one fixed
rule `w` for all `f` of the list. That much follows from *two that are alike: each alone shows after
a step what it showed before*.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

open scoped RealInnerProductSpace Topology
open Filter

namespace JustQuantum

namespace Weak

open OneZero

section PartB

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' F : Set V} {w : V} {J : Four V}

/-- What the proof uses. Two cones, each the dual of the other, both with inner points; `J`
changes its sign if the two things or the two rules are traded; the rules of the list `F` tell
all; and the bound holds for any two points of the cone, any rule and any rule of the list. -/
structure Used (C C' F : Set V) (w : V) (J : Four V) : Prop extends Cones C C' where
  skew : ∀ x y e f, J y x e f = - J x y e f
  skew' : ∀ x y e f, J x y f e = - J x y e f
  tells_all : Submodule.span ℝ F = ⊤
  bound : ∀ x ∈ C, ∀ y ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → ∀ f ∈ F, |J x y e f| ≤ ⟪w, x⟫ * ⟪e, y⟫

variable (h : Used C C' F w J)
include h

omit [FiniteDimensional ℝ V] in
theorem alike_zero (x y e : V) : J x y e e = 0 := by
  have := h.skew' x y e e; linarith

/-- Let two cones, a list and `J` be as in `Used`. Then there is a point of the cone at which each
rule that is not nought is above nought. -/
theorem inner_point : ∃ u ∈ C, ∀ e ∈ C', e ≠ 0 → 0 < ⟪e, u⟫ := by
  obtain ⟨u, hu, r, hr, low⟩ := (asTwo (swap h.toCones)).low
  exact ⟨u, hu, fun e he h0 => by
    rw [real_inner_comm]; exact Lists.TwoCones.pos_of_low hr (low e he) h0⟩

/-- Step 1.1 for one rule `f` of the list: let two cones, a list and `J` be as in `Used`; `e` a
ray of the cone of rules; `x` a point of the cone at which `e` is nought; and `f` in the list.
Then there is a number `a` with `J(x^y)(e,f) = a e(y)` for all `y`. -/
theorem split_list {x e f : V} (hx : x ∈ C) (he : Ray C' e) (h0 : ⟪e, x⟫ = 0) (hf : f ∈ F) :
    ∃ a : ℝ, ∀ y, J x y e f = a * ⟪e, y⟫ := by
  have := FiniteDimensional.completeSpace ℝ V
  -- the vector that stands for `J(x^.)(e,f)`
  set j : V := (InnerProductSpace.toDual ℝ V).symm (((J x).flip e).flip f) with hj
  have hjy : ∀ y, ⟪j, y⟫ = J x y e f := fun y => by
    rw [hj, InnerProductSpace.toDual_symm_apply]; rfl
  have hb : ∀ y ∈ C, |J x y e f| ≤ ⟪w, x⟫ * ⟪e, y⟫ := fun y hy =>
    h.bound x hx y hy e he.1 h0 f hf
  have m1 : ⟪w, x⟫ • e + j ∈ C' := by
    rw [h.dual']
    intro y hy
    rw [real_inner_comm, inner_add_left, inner_smul_left, hjy]
    have := (abs_le.1 (hb y hy)).1
    simp only [RCLike.conj_to_real]
    linarith
  have m2 : ⟪w, x⟫ • e - j ∈ C' := by
    rw [h.dual']
    intro y hy
    rw [real_inner_comm, inner_sub_left, inner_smul_left, hjy]
    have := (abs_le.1 (hb y hy)).2
    simp only [RCLike.conj_to_real]
    linarith
  obtain ⟨r, hr⟩ := he.2.2 _ m1 _ m2 (2 * ⟪w, x⟫) (by rw [mul_smul, two_smul]; abel)
  refine ⟨r - ⟪w, x⟫, fun y => ?_⟩
  have e1 : j = (r - ⟪w, x⟫) • e := by rw [sub_smul, ← hr]; abel
  rw [← hjy, e1, inner_smul_left]
  simp

/-- **Step 1.1.** Let two cones, a list and `J` be as in `Used`; let `e` be a ray of the cone of
rules and `x` a point of the cone at which `e` is nought. Then
`e(z) J(x^y)(e,f) = e(y) J(x^z)(e,f)` for all `y`, `z` and `f`. -/
theorem split {x e : V} (hx : x ∈ C) (he : Ray C' e) (h0 : ⟪e, x⟫ = 0) (y z f : V) :
    ⟪e, z⟫ * J x y e f = ⟪e, y⟫ * J x z e f := by
  have hf : f ∈ Submodule.span ℝ F := by rw [h.tells_all]; trivial
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha⟩ := split_list h hx he h0 hf
    rw [ha, ha]; ring
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, map_add, mul_add, mul_add, hf, hg]
  | smul a f _ hf =>
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination a * hf

/-- **Step 1.2.** Let two cones, a list and `J` be as in `Used`, and let `e` and `e'` be two rays
of the cone of rules that are both nought at a point `q` of the cone. Then `J(q^y)(e,e') = 0` for
all `y`. -/
theorem both {q e e' : V} (hq : q ∈ C) (he : Ray C' e) (he' : Ray C' e') (h0 : ⟪e, q⟫ = 0)
    (h0' : ⟪e', q⟫ = 0) (y : V) : J q y e e' = 0 := by
  obtain ⟨u, hu, hpos⟩ := inner_point h
  have p1 := hpos e he.1 he.2.1
  have p2 := hpos e' he'.1 he'.2.1
  have s1 : ∀ y, ⟪e, u⟫ * J q y e e' = ⟪e, y⟫ * J q u e e' := fun y => split h hq he h0 y u e'
  have s2 : ∀ y, ⟪e', u⟫ * J q y e e' = ⟪e', y⟫ * J q u e e' := fun y => by
    have := split h hq he' h0' y u e
    rw [h.skew' q y e e', h.skew' q u e e'] at this
    linarith
  have a0 : J q u e e' = 0 := by
    by_contra hne
    have e1 : ⟪e', u⟫ • e = ⟪e, u⟫ • e' := by
      refine ext_inner_right ℝ fun y => ?_
      rw [inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      refine mul_right_cancel₀ hne ?_
      linear_combination ⟪e, u⟫ * s2 y - ⟪e', u⟫ * s1 y
    have e2 : e' = (⟪e', u⟫ / ⟪e, u⟫) • e := by
      rw [div_eq_inv_mul, mul_smul, e1, smul_smul, inv_mul_cancel₀ p1.ne', one_smul]
    apply hne
    rw [e2, map_smul, alike_zero h, smul_zero]
  have := s1 y
  rw [a0, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left p1.ne'


end PartB

section PartD

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' F : Set V} {w : V} {J : Four V}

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

variable (h : Used C C' F w J)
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


end PartD

section PartZ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' F : Set V} {w : V} {J : Four V}

/-- What the points of the cone span at which `e` is nought. -/
def faceSpan (C : Set V) (e : V) : Submodule ℝ V := Submodule.span ℝ {z | z ∈ C ∧ ⟪e, z⟫ = 0}

/-- Let `W` be a linear map that takes a subspace `S` into itself, `f` a vector and `k` a number
with `f(W z) = k f(z)` for all `z` in `S`. Then `|f(W z)|` is at most `|W| |f(z)|` for all `z` in
`S`. -/
theorem share_le (S : Submodule ℝ V) (W : V →L[ℝ] V) (hW : ∀ z ∈ S, W z ∈ S) {f : V} {k : ℝ}
    (hk : ∀ z ∈ S, ⟪f, W z⟫ = k * ⟪f, z⟫) : ∀ z ∈ S, |⟪f, W z⟫| ≤ ‖W‖ * |⟪f, z⟫| := by
  intro z hz
  -- the part of `f` in `S`
  set g : V := S.starProjection f with hg
  have hgS : g ∈ S := Submodule.starProjection_apply_mem S f
  have hfg : ∀ y ∈ S, ⟪f, y⟫ = ⟪g, y⟫ := by
    intro y hy
    have h1 := Submodule.sub_starProjection_mem_orthogonal (K := S) f
    have h2 := (Submodule.mem_orthogonal' S _).1 h1 y hy
    rw [inner_sub_left] at h2
    linarith
  rcases eq_or_ne g 0 with h0 | h0
  · have h1 : ⟪f, z⟫ = 0 := by rw [hfg z hz, h0, inner_zero_left]
    rw [hk z hz, h1]; simp
  · have hn : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
    have h1 : ⟪g, W g⟫ = k * ‖g‖ ^ 2 := by
      rw [← hfg _ (hW g hgS), hk g hgS, hfg g hgS, real_inner_self_eq_norm_sq]
    have h2 : |k| * ‖g‖ ^ 2 ≤ ‖W‖ * ‖g‖ ^ 2 := by
      calc |k| * ‖g‖ ^ 2 = |⟪g, W g⟫| := by rw [h1, abs_mul, abs_of_pos hn]
        _ ≤ ‖g‖ * ‖W g‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖g‖ * (‖W‖ * ‖g‖) := mul_le_mul_of_nonneg_left (W.le_opNorm g) (norm_nonneg _)
        _ = ‖W‖ * ‖g‖ ^ 2 := by ring
    have h3 : |k| ≤ ‖W‖ := le_of_mul_le_mul_right h2 hn
    rw [hk z hz, abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

variable (h : Used C C' F w J)
include h

/-- Let two cones, a list and `J` be as in `Used`. Then for any `u` and `e` there is a linear map
`W` with `f(W z) = J(z^u)(e,f)` for all `z` and `f`. -/
theorem exists_map (u e : V) : ∃ W : V →L[ℝ] V, ∀ z f, ⟪f, W z⟫ = J z u e f :=
  ⟨-Lists.D J u e, fun z f => by
    rw [neg_apply, inner_neg_right, Lists.inner_D, h.skew', neg_neg]⟩

/-- Let two cones, a list and `J` be as in `Used`. Then for each rule `e` that is not nought there
are a point `u` of the cone and a number `r > 0` such that `e(u) = 1` and `g(u)` is at least
`r |g|` for each rule `g`. -/
theorem exists_unit {e : V} (he : e ∈ C') (he0 : e ≠ 0) : ∃ u ∈ C, ∃ r : ℝ, 0 < r ∧
    (∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫) ∧ ⟪e, u⟫ = 1 := by
  obtain ⟨u, hu, r, hr, low⟩ := (asTwo (swap h.toCones)).low
  have hpos := Lists.TwoCones.pos_of_low hr (low e he) he0
  refine ⟨(⟪u, e⟫)⁻¹ • u, smul_in h.toCones hu (inv_nonneg.2 hpos.le), (⟪u, e⟫)⁻¹ * r,
    mul_pos (inv_pos.2 hpos) hr, fun g hg => ?_, ?_⟩
  · rw [inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (low g hg) (inv_nonneg.2 hpos.le)
  · rw [inner_smul_right, real_inner_comm u e, inv_mul_cancel₀ hpos.ne']

/-- **Step 1.4.** Let two cones, a list and `J` be as in `Used`; `e` a shown rule; `u` a point
with `g(u)` at least `r |g|` for each rule `g`, for some `r > 0`, and with `e(u) = 1`; and `W` the
linear map with `f(W z) = J(z^u)(e,f)` for all `z` and `f`. Then `W` takes the span of the face of
`e` into itself. -/
theorem face_into_face {e u : V} (he : Shown C C' e) {r : ℝ} (hr : 0 < r)
    (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫) (hue : ⟪e, u⟫ = 1) {W : V →L[ℝ] V}
    (hW : ∀ z f, ⟪f, W z⟫ = J z u e f) : ∀ z ∈ faceSpan C e, W z ∈ faceSpan C e := by
  have hray := shown_ray h.toCones he
  obtain ⟨heC, -, p, hp, hep, hall⟩ := he
  -- for the points of the face: `p` and `p + z` both show `e`
  have gen : ∀ z ∈ C, ⟪e, z⟫ = 0 → W z ∈ faceSpan C e := by
    intro z hz hez
    rw [← Submodule.orthogonal_orthogonal (faceSpan C e), Submodule.mem_orthogonal]
    intro v hv
    have hv' : ∀ x ∈ C, ⟪e, x⟫ = 0 → ⟪v, x⟫ = 0 := fun x hx h0 =>
      (Submodule.mem_orthogonal' _ _).1 hv x (Submodule.subset_span ⟨hx, h0⟩)
    have h1 := new_step h hr low hray hue hp hep hall hv'
    have h2 := new_step h hr low hray hue (add_in h.toCones hp hz)
      (by rw [inner_add_right, hep, hez, add_zero])
      (fun g hg h0 => hall g hg (by
        rw [inner_add_right] at h0
        linarith [nonneg h.toCones hp hg, nonneg h.toCones hz hg])) hv'
    rw [hW]
    rw [map_add] at h2
    simp only [add_apply, h1, zero_add] at h2
    exact h2
  intro z hz
  unfold faceSpan at hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact gen z hz.1 hz.2
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ a hz

/-- Let two cones, a list and `J` be as in `Used`; `e` and `f` shown rules; `u` a point with
`g(u)` at least `r |g|` for each rule `g`, for some `r > 0`, and with `e(u) = 1`; and `W` the
linear map with `f(W z) = J(z^u)(e,f)` for all `z` and `f`. Then there is a number `k` with
`f(W z) = k f(z)` for all `z` in the span of the face of `e`. -/
theorem share {e f u : V} (he : Shown C C' e) (hf : Shown C C' f) {r : ℝ} (hr : 0 < r)
    (low : ∀ g ∈ C', r * ‖g‖ ≤ ⟪u, g⟫) (hue : ⟪e, u⟫ = 1) {W : V →L[ℝ] V}
    (hW : ∀ z f, ⟪f, W z⟫ = J z u e f) :
    ∃ k : ℝ, ∀ z ∈ faceSpan C e, ⟪f, W z⟫ = k * ⟪f, z⟫ := by
  have rayE := shown_ray h.toCones he
  have rayF := shown_ray h.toCones hf
  obtain ⟨hfC, hf0, q, hq, hfq, hall⟩ := hf
  have hfu : 0 < ⟪f, u⟫ := by
    rw [real_inner_comm]; exact Lists.TwoCones.pos_of_low hr (low f hfC) hf0
  by_cases heq : ⟪e, q⟫ = 0
  · -- `e` and `f` are on one ray
    obtain ⟨t, ht⟩ := hall e he.1 heq
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact he.2.1 (by rw [ht, zero_smul])
    refine ⟨0, fun z _ => ?_⟩
    have h1 := alike_zero h z u e
    nth_rewrite 2 [ht] at h1
    rw [map_smul, smul_eq_mul] at h1
    rw [hW, zero_mul]
    exact (mul_eq_zero.1 h1).resolve_left ht0
  · -- `J(z^q)(e,f)` in two ways
    refine ⟨J q u f e / (⟪f, u⟫ * ⟪e, q⟫), fun z hz => ?_⟩
    have one : J z q e f = ⟪e, q⟫ * J z u e f := by
      unfold faceSpan at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        have := split h hz.1 rayE hz.2 q u f
        rwa [hue, one_mul] at this
      | zero => simp
      | add y z _ _ hy hz =>
        rw [map_add]
        simp only [add_apply, hy, hz]
        ring
      | smul a z _ hz =>
        rw [map_smul]
        simp only [smul_apply, smul_eq_mul, hz]
        ring
    have two := split h hq rayF hfq z u e
    have same : J q z f e = J z q e f := by rw [h.skew z q, h.skew' z q e, neg_neg]
    rw [same, one] at two
    rw [hW, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hfu.ne' heq)]
    linarith

/-- **Step 1.5, and the first joint with fewer conditions.** Let two cones be each the dual of the
other, both with inner points; let `J` be four-linear and change its sign if the two things or the
two rules are traded; let the rules of a list tell all; and let `|J(x^y)(e,f)|` be at most
`e(x) f(y) + f(x) e(y)` for all `x`, `y` in the cone, each rule `e` and each `f` of the list. Then
for each ray `x` of the cone and each shown rule `e` with `e(x) = 0` there is a number `c` with
`J(x^y)(e,f) = c e(y) f(x)` for all `y` and `f`. -/
theorem zero_of_shown {x e : V} (hx : Ray C x) (he : Shown C C' e) (h0 : ⟪e, x⟫ = 0) :
    ∃ c : ℝ, Zp J x e c := by
  obtain ⟨u, hu, r, hr, low, hue⟩ := exists_unit h he.1 he.2.1
  obtain ⟨W, hW⟩ := exists_map h u e
  have hxS : x ∈ faceSpan C e := Submodule.subset_span ⟨hx.1, h0⟩
  have into := face_into_face h he hr low hue hW
  have size : ∀ f, Shown C C' f → |⟪f, W x⟫| ≤ ‖W‖ * ⟪f, x⟫ := by
    intro f hf
    obtain ⟨k, hk⟩ := share h he hf hr low hue hW
    have := share_le (faceSpan C e) W into hk x hxS
    rwa [abs_of_nonneg (nonneg h.toCones hx.1 hf.1)] at this
  have m1 : ‖W‖ • x + W x ∈ C := by
    refine shown_cut h.toCones fun f hf => ?_
    rw [inner_add_right, inner_smul_right]
    linarith [(abs_le.1 (size f hf)).1]
  have m2 : ‖W‖ • x - W x ∈ C := by
    refine shown_cut h.toCones fun f hf => ?_
    rw [inner_sub_right, inner_smul_right]
    linarith [(abs_le.1 (size f hf)).2]
  obtain ⟨t, ht⟩ := hx.2.2 _ m1 _ m2 (2 * ‖W‖) (by rw [mul_smul, two_smul]; abel)
  have hWx : W x = (t - ‖W‖) • x := by rw [sub_smul, ← ht]; abel
  refine ⟨t - ‖W‖, fun y f => ?_⟩
  have h1 := split h hx.1 (shown_ray h.toCones he) h0 y u f
  rw [hue, one_mul, ← hW, hWx, inner_smul_right] at h1
  rw [h1]; ring


end PartZ

end Weak

end JustQuantum
