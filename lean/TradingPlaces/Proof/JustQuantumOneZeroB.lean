import TradingPlaces.Proof.JustQuantumOneZeroA

/-!
# The first joint, part B: what one zero gives (steps 1.1 and 1.2, part 2)

`J x y e f` stands for `J(x^y)(e,f)`; `e` and `f` are rules, written as vectors.

What is proved here:
* `Used`: what the proof of the first joint uses of the conditions in `WithList`. Three are left
  out: that `J` done twice is minus one, that `J'` is the transpose of `J`, and that the list lies
  in the cone of rules.
* Step 1.1 (`split`): if `e` is a ray of the cone of rules and `x` a point of the cone with
  `e(x) = 0`, then `J(x^y)(e,f)` is `e(y)` times something that does not hang on `y`.
* Step 1.2 (`both`): if two rays `e` and `e'` of the cone of rules are nought at one point `q` of
  the cone, then `J(q^y)(e,e') = 0` for all `y`.

The way. For a rule `f` of the list the bound says that `f(x) e + J(x^.)(e,f)` and
`f(x) e - J(x^.)(e,f)` are not below nought on the cone. They add up to `2 f(x) e`, and `e` is a
ray, so each is a multiple of `e`. The rules of the list span, so the same holds for all `f`. For
1.2 put `a = J(q^u)(e,e')` with an inner point `u`. Trading the two rules gives
`e'(u) e(y) a = e(u) e'(y) a` for all `y`. So `a = 0`, or `e` and `e'` are on one ray; and then
`a = 0` too, as `J` changes its sign at the trade.
-/

open scoped RealInnerProductSpace Topology
open Filter

namespace JustQuantum

namespace OneZero

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' F : Set V} {J J' : Four V}

/-- What the proof uses. Two cones, each the dual of the other, both with inner points; `J`
changes its sign if the two things or the two rules are traded; the rules of the list `F` tell
all; and the bound holds for any two points of the cone, any rule and any rule of the list. -/
structure Used (C C' F : Set V) (J : Four V) : Prop extends Cones C C' where
  skew : ∀ x y e f, J y x e f = - J x y e f
  skew' : ∀ x y e f, J x y f e = - J x y e f
  tells_all : Submodule.span ℝ F = ⊤
  bound : ∀ x ∈ C, ∀ y ∈ C, ∀ e ∈ C', ∀ f ∈ F, |J x y e f| ≤ ⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫

/-- The conditions of the joint file give those that are used. -/
theorem used (h : WithList C C' F J J') : Used C C' F J where
  toCones := h.toCones
  skew := h.skew
  skew' := h.skew'
  tells_all := h.tells_all
  bound := h.bound

variable (h : Used C C' F J)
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
  have hb : ∀ y ∈ C, |J x y e f| ≤ ⟪f, x⟫ * ⟪e, y⟫ := fun y hy => by
    have := h.bound x hx y hy e he.1 f hf
    rwa [h0, zero_mul, zero_add] at this
  have m1 : ⟪f, x⟫ • e + j ∈ C' := by
    rw [h.dual']
    intro y hy
    rw [real_inner_comm, inner_add_left, inner_smul_left, hjy]
    have := (abs_le.1 (hb y hy)).1
    simp only [RCLike.conj_to_real]
    linarith
  have m2 : ⟪f, x⟫ • e - j ∈ C' := by
    rw [h.dual']
    intro y hy
    rw [real_inner_comm, inner_sub_left, inner_smul_left, hjy]
    have := (abs_le.1 (hb y hy)).2
    simp only [RCLike.conj_to_real]
    linarith
  obtain ⟨r, hr⟩ := he.2.2 _ m1 _ m2 (2 * ⟪f, x⟫) (by rw [mul_smul, two_smul]; abel)
  refine ⟨r - ⟪f, x⟫, fun y => ?_⟩
  have e1 : j = (r - ⟪f, x⟫) • e := by rw [sub_smul, ← hr]; abel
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

end OneZero

end JustQuantum
