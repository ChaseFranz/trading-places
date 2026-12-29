import TradingPlaces.Proof.JustQuantumScaling

/-!
# Just the quantum things, second joint, part 9: a pair of good rays (part 2)

One good ray `x` of `C` and one good ray `e` of `C'` with `e(x) = 1`. `K = D(x,e)` is the quarter
turn, and `T` holds all `t` for which `J(x^t)` lies over `x`. What is proved: the points
`x_t = exp(D(t,e)) x` of `C` span `V`, and with the rules `e_n = exp(D'(n,x)) e` of `C'` one has
`e_n(x_t) = (1 - n(t)/2)^2 + (n(K t)/2)^2`. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace Topology
open NormedSpace (exp)
open Filter

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V} {J J' : Four V}

/-- all `t` for which `J(x^t)` lies over `x` -/
def T (J : Four V) (x : V) : Submodule ℝ V where
  carrier := {t | ∀ k1 k2, ⟪k1, x⟫ = 0 → ⟪k2, x⟫ = 0 → J x t k1 k2 = 0}
  add_mem' := by
    intro a b ha hb k1 k2 h1 h2
    have e1 := ha k1 k2 h1 h2
    have e2 := hb k1 k2 h1 h2
    simp only [map_add, ContinuousLinearMap.add_apply]
    linarith
  zero_mem' := by intro k1 k2 _ _; simp
  smul_mem' := by
    intro c a ha k1 k2 h1 h2
    have e1 := ha k1 k2 h1 h2
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [e1, mul_zero]

theorem mem_T {x t : V} : t ∈ T J x ↔ ∀ k1 k2, ⟪k1, x⟫ = 0 → ⟪k2, x⟫ = 0 → J x t k1 k2 = 0 :=
    Iff.rfl

/-- a pair of good rays -/
structure Pair (C C' : Set V) (x e : V) : Prop where
  mem : x ∈ C
  mem' : e ∈ C'
  good : Good C' x
  good' : Good C e
  one : ⟪e, x⟫ = 1

theorem Pair.swap {x e : V} (p : Pair C C' x e) : Pair C' C e x :=
  ⟨p.mem', p.mem, p.good', p.good, by rw [real_inner_comm]; exact p.one⟩

namespace Data

variable (h : Data C C' J J') {x e : V} (p : Pair C C' x e)
include h

theorem eK (t : V) : ⟪e, D J x e t⟫ = 0 := by rw [inner_D, h.self']

theorem Kx : D J x e x = 0 := inner_ext' fun g => by rw [inner_D, h.self, inner_zero_right]

theorem Kadj (z η : V) : ⟪z, D J' e x η⟫ = ⟪η, D J x e z⟫ := by
  rw [inner_D, inner_D, h.tr]

theorem Ax (t : V) : D J t e x = - D J x e t := h.D_swap x t e

include p

theorem form {t : V} (ht : t ∈ T J x) (g k : V) :
    J x t g k = ⟪g, x⟫ * ⟪k, D J x e t⟫ - ⟪k, x⟫ * ⟪g, D J x e t⟫ := by
  have a1 : ⟪g - ⟪g, x⟫ • e, x⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, p.one]; simp
  have a2 : ⟪k - ⟪k, x⟫ • e, x⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, p.one]; simp
  have a3 := ht _ _ a1 a2
  have a4 : J x t g e = - ⟪g, D J x e t⟫ := by rw [inner_D, h.skew t x]
  have a5 : J x t e k = ⟪k, D J x e t⟫ := by rw [inner_D, h.skew x t, h.skew' x t e k, neg_neg];
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h.self', a4, a5] at a3
  linarith

theorem x_mem : x ∈ T J x := fun k1 k2 _ _ => h.self x k1 k2

theorem twiceT {t : V} (ht : t ∈ T J x) (g k : V) :
    J x (D J x e t) g k = -(⟪g, x⟫ * ⟪k, t⟫ - ⟪g, t⟫ * ⟪k, x⟫) :=
  h.twice (fun g k => h.form p ht g k) g k

theorem K_mem {t : V} (ht : t ∈ T J x) : D J x e t ∈ T J x := by
  intro k1 k2 h1 h2
  rw [h.twiceT p ht, h1, h2]; ring

theorem KK {t : V} (ht : t ∈ T J x) : D J x e (D J x e t) = - t + ⟪e, t⟫ • x := by
  refine inner_ext' fun g => ?_
  have e1 := h.form p (h.K_mem p ht) e g
  rw [h.twiceT p ht, p.one, h.eK] at e1
  rw [inner_add_right, inner_neg_right, inner_smul_right]
  linarith

theorem flow_mem {A : V →L[ℝ] V} (hA : Keeps C A) : A x ∈ T J x :=
  fun _ _ h1 h2 => h.scaling p.mem p.good hA h1 h2

theorem D_mem (y f : V) : D J y f x ∈ T J x := h.flow_mem p (h.keeps y f)

theorem bracket_mem {A B : V →L[ℝ] V} (hA : Keeps C A) (hB : Keeps C B) :
    A (B x) - B (A x) ∈ T J x := fun _ _ h1 h2 => h.bracket p.mem p.good hA hB h1 h2

theorem perp {g : V} (hg : g ∈ (T J x)ᗮ) (y k : V) : J x y g k = 0 := by
  rw [← inner_D, real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 hg _ (h.D_mem p y k)

/-- taking away the part along `x` -/
theorem mem_E {t : V} (ht : t ∈ T J x) :
    t - ⟪e, t⟫ • x ∈ T J x ∧ ⟪e, t - ⟪e, t⟫ • x⟫ = 0 := by
  refine ⟨Submodule.sub_mem _ ht (Submodule.smul_mem _ _ (h.x_mem p)), ?_⟩
  rw [inner_sub_right, inner_smul_right, p.one]; ring

/-- **The points `x_t` span**, said by coefficients. Let `x`, `e` be a pair of good rays. Only
nought is orthogonal to `x`, to all `t` with `e(t) = 0` for which `J(x^t)` lies over `x`, and to
all their second derivatives `D(t,e) D(t,e) x`. -/
theorem span {g : V} (g0 : ⟪g, x⟫ = 0) (g1 : ∀ t ∈ T J x, ⟪e, t⟫ = 0 → ⟪g, t⟫ = 0)
    (g2 : ∀ t ∈ T J x, ⟪e, t⟫ = 0 → ⟪g, D J t e (D J t e x)⟫ = 0) : g = 0 := by
  have gT : ∀ t ∈ T J x, ⟪g, t⟫ = 0 := by
    intro t ht
    obtain ⟨a, b⟩ := h.mem_E p ht
    have := g1 _ a b
    rw [inner_sub_right, inner_smul_right, g0] at this
    linarith
  have gP : g ∈ (T J x)ᗮ := (Submodule.mem_orthogonal _ _).2 fun u hu => by
    rw [real_inner_comm]; exact gT u hu
  -- the mixed second derivatives
  have mix : ∀ t ∈ T J x, ⟪e, t⟫ = 0 → ∀ r ∈ T J x, ⟪e, r⟫ = 0 →
      ⟪g, D J t e (D J r e x)⟫ = 0 := by
    intro t ht t0 r hr r0
    have s1 := g2 (t + r) (Submodule.add_mem _ ht hr) (by rw [inner_add_right, t0, r0, add_zero])
    have s2 := g2 t ht t0
    have s3 := g2 r hr r0
    have s4 := gT _ (h.bracket_mem p (h.keeps t e) (h.keeps r e))
    rw [inner_sub_right] at s4
    rw [D_add] at s1
    simp only [ContinuousLinearMap.add_apply, map_add, inner_add_right] at s1
    linarith
  have key : ∀ s ∈ T J x, ∀ t ∈ T J x, J s t g e = 0 := by
    intro s hs t ht
    obtain ⟨hs1, hs0⟩ := h.mem_E p hs
    obtain ⟨ht1, ht0⟩ := h.mem_E p ht
    set s' := s - ⟪e, s⟫ • x with hs'
    set t' := t - ⟪e, t⟫ • x with ht'
    have es : s = s' + ⟪e, s⟫ • x := by rw [hs']; abel
    have et : t = t' + ⟪e, t⟫ • x := by rw [ht']; abel
    -- s' = D(K s', e) x
    have e1 : D J (D J x e s') e x = s' := by
      rw [h.Ax, h.KK p hs1, hs0]; simp
    have e2 : J s' t' g e = 0 := by
      rw [← inner_D]
      conv_lhs => rw [← e1]
      exact mix t' ht1 ht0 _ (h.K_mem p hs1) (h.eK s')
    have e3 : ∀ y, J x y g e = 0 := fun y => h.perp p gP y e
    have e4 : ∀ y, J y x g e = 0 := fun y => by rw [h.skew, e3, neg_zero]
    rw [es, et]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, e2, e3, e4, mul_zero, add_zero]
  refine inner_ext' (V := V) fun y => ?_
  have := h.over (x := x) (y := y) (T := T J x) (fun g' hg' k => h.perp p hg' y k) (g0 := g)
    (e0 := e) key
  rw [g0, p.one] at this
  rw [inner_zero_right, real_inner_comm]
  linarith

/-- the second derivative of a flow that keeps `C`: `J(x ^ AAx) = Ax ^ K A x` over `x` -/
theorem second {A : V →L[ℝ] V} (hA : Keeps C A) {k1 k2 : V} (h1 : ⟪k1, x⟫ = 0) (h2 : ⟪k2, x⟫ = 0) :
    J x (A (A x)) k1 k2
      = ⟪k1, A x⟫ * ⟪k2, D J x e (A x)⟫ - ⟪k2, A x⟫ * ⟪k1, D J x e (A x)⟫ := by
  set B := ContinuousLinearMap.adjoint A with hB
  have adj : ∀ s : ℝ, ContinuousLinearMap.adjoint (exp (s • A)) = exp (s • B) := by
    intro s
    rw [hB, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      NormedSpace.star_exp, star_smul, star_trivial]
  have dneg : ∀ k : V, HasDerivAt (fun s : ℝ => exp ((-s) • B) k) (-(B k)) 0 := by
    intro k
    have h3 := (flow_deriv B k (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def, NormedSpace.exp_zero] using h3
  have du := flow_deriv0 A x
  have dv := A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) du
  have d1 := J.hasFDerivAt.comp_hasDerivAt (0 : ℝ) du
  have d2 := ((d1.clm_apply dv).clm_apply (dneg k1)).clm_apply (dneg k2)
  have F0 : (fun s : ℝ => ((((J ∘ fun s : ℝ => exp (s • A) x) s)
      ((A ∘ fun s : ℝ => exp (s • A) x) s)) (exp ((-s) • B) k1)) (exp ((-s) • B) k2))
      = fun _ => 0 := by
    funext s
    have q1 : ∀ k, ⟪k, x⟫ = 0 → ⟪exp ((-s) • B) k, exp (s • A) x⟫ = 0 := by
      intro k hk
      rw [← adj, ContinuousLinearMap.adjoint_inner_left, flow_inv_apply, hk]
    exact h.scaling (hA s x p.mem) (h.good_flow hA p.good s) hA (q1 k1 h1) (q1 k2 h2)
  rw [F0] at d2
  have d3 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique d2
  simp only [Function.comp, zero_smul, neg_zero, NormedSpace.exp_zero,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.add_apply, map_neg,
    ContinuousLinearMap.neg_apply, h.self] at d3
  have t1 := h.form p (h.flow_mem p hA)
  simp only [t1, hB, ContinuousLinearMap.adjoint_inner_left, h1, h2] at d3
  linarith

end Data

/-- the flow at time one when the third derivative is zero -/
theorem exp_three (A : V →L[ℝ] V) (x : V) (h3 : A (A (A x)) = 0) :
    exp A x = x + A x + (2⁻¹ : ℝ) • A (A x) := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (ContinuousLinearMap.apply ℝ V x)
  have hz : ∀ n, 3 ≤ n → (A ^ n) x = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add]
    simp [pow_succ, h3]
  have hf : HasSum (fun n : ℕ => (ContinuousLinearMap.apply ℝ V x) (((n.factorial : ℝ)⁻¹) • A ^ n))
      (∑ n ∈ Finset.range 3, (ContinuousLinearMap.apply ℝ V x) (((n.factorial : ℝ)⁻¹) • A ^ n)) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      have : 3 ≤ n := by simpa using hn
      simp [hz n this])
  have := hs.unique hf
  simp only [ContinuousLinearMap.apply_apply] at this
  rw [this]
  simp [Finset.sum_range_succ, pow_succ, Nat.factorial]

namespace Data

variable (h : Data C C' J J') {x e : V} (p : Pair C C' x e)
include h p

/-- the second derivative of `x_t` is seen by none of the rules in `T'` -/
theorem second_perp {t : V} (ht0 : ⟪e, t⟫ = 0) : D J t e (D J t e x) ∈ (T J' e)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun η hη => ?_
  rw [inner_D, ← h.tr, h.swap.skew e η, h.swap.form p.swap hη, h.Ax]
  rw [inner_neg_left, inner_neg_left, real_inner_comm e, h.eK, real_inner_comm e t, ht0]
  ring

theorem third {t : V} (ht0 : ⟪e, t⟫ = 0) : D J t e (D J t e (D J t e x)) = 0 := by
  refine inner_ext' fun g => ?_
  rw [inner_D, ← h.tr, h.swap.skew e g, h.swap.perp p.swap (h.second_perp p ht0), inner_zero_right]
  simp

/-- the points `x_t` of `C` -/
theorem point_eq {t : V} (ht0 : ⟪e, t⟫ = 0) :
    exp (D J t e) x = x - D J x e t + (2⁻¹ : ℝ) • D J t e (D J t e x) := by
  rw [exp_three _ _ (h.third p ht0), h.Ax]
  abel_nf

omit p in
theorem point_mem (hx : x ∈ C) (t : V) : exp (D J t e) x ∈ C := by
  have := h.keeps t e 1 x hx
  rwa [one_smul] at this

/-- **The pairing.** Let `x`, `e` be a pair of good rays, `t` a direction with `J(x^t)` over `x`
and `e(t) = 0`, and `η` a rule with `J'(e^η)` over `e` and `η(x) = 0`. Then the rule
`exp(D'(η,x)) e` gives at the point `exp(D(t,e)) x` the number `(1 - η(t)/2)^2 + (η(K t)/2)^2`,
where `K = D(x,e)` is the quarter turn. -/
theorem pairing {t η : V} (ht : t ∈ T J x) (ht0 : ⟪e, t⟫ = 0) (hη : η ∈ T J' e) (hη0 : ⟪x, η⟫ = 0) :
    ⟪exp (D J' η x) e, exp (D J t e) x⟫
      = (1 - ⟪η, t⟫ / 2) ^ 2 + (⟪η, D J x e t⟫ / 2) ^ 2 := by
  rw [h.point_eq p ht0, h.swap.point_eq p.swap hη0]
  set y := D J t e (D J t e x) with hy
  set y' := D J' η x (D J' η x e) with hy'
  have yp := h.second_perp p ht0
  have yp' := h.swap.second_perp p.swap hη0
  have a1 : ⟪e, y⟫ = 0 := (Submodule.mem_orthogonal _ _).1 yp e (h.swap.x_mem p.swap)
  have a2 : ⟪D J' e x η, y⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 yp _ (h.swap.K_mem p.swap hη)
  have a3 : ⟪y', x⟫ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 yp' x (h.x_mem p)
  have a4 : ⟪y', D J x e t⟫ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 yp' _ (h.K_mem p ht)
  have a5 : ⟪D J' e x η, x⟫ = 0 := by
    rw [real_inner_comm, h.Kadj, h.Kx, inner_zero_right]
  have a6 : ⟪D J' e x η, D J x e t⟫ = - ⟪η, t⟫ := by
    rw [real_inner_comm, h.Kadj, h.KK p ht, ht0]; simp
  have a7 : ⟪D J' e x η, t⟫ = ⟪η, D J x e t⟫ := by
    rw [real_inner_comm, h.Kadj]
  have hη0' : ⟪η, x⟫ = 0 := by rw [real_inner_comm]; exact hη0
  have a8 : ⟪y', y⟫ = ⟪η, t⟫ ^ 2 + ⟪η, D J x e t⟫ ^ 2 := by
    have b1 : ⟪y', y⟫ = J x y (D J' e x η) η := by
      rw [real_inner_comm, hy', h.inner_D', h.swap.Ax]
      rw [h.skew x y]; simp
    rw [b1, hy, h.second p (h.keeps t e) a5 hη0', h.Ax]
    simp only [map_neg, inner_neg_right, h.KK p ht, ht0, zero_smul, add_zero, a6, a7]
    ring
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, p.one, h.eK, a1, a2, a3, a4, a5, a6, a8]
  ring

end Data

namespace TwoCones

variable (h : TwoCones C C')
include h

/-- If the space holds more than one point, there is a pair of good rays. -/
theorem exists_pair [Nontrivial V] : ∃ x e : V, Pair C C' x e := by
  -- a good rule
  obtain ⟨u, hu, r, hr, hball⟩ := h.fat'
  have hb : ∃ b ∈ C', b ≠ 0 := by
    by_cases hu0 : u = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      refine ⟨(r / ‖v‖) • v, hball _ ?_, ?_⟩
      · rw [hu0, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
      · exact smul_ne_zero (div_pos hr hn).ne' hv
    · exact ⟨u, hu, hu0⟩
  obtain ⟨b, hbC, hb0⟩ := hb
  obtain ⟨e, he, ge, hpe⟩ := h.swap.exists_good b ⟨b, hbC, real_inner_self_pos.2 hb0⟩
  have he0 : e ≠ 0 := by rintro rfl; simp at hpe
  -- an inner point of `C` where it is positive
  obtain ⟨u0, hu0, r0, hr0, hball0⟩ := h.fat
  have hn : 0 < ‖e‖ := norm_pos_iff.2 he0
  have hC : u0 + (r0 / ‖e‖) • e ∈ C := by
    apply hball0
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  have hpos : 0 < ⟪e, u0 + (r0 / ‖e‖) • e⟫ := by
    have := (h.dual _).1 hu0 e he
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < r0 / ‖e‖ * ‖e‖ ^ 2 := by positivity
    linarith
  obtain ⟨x, hx, gx, hpx⟩ := h.exists_good e ⟨_, hC, hpos⟩
  refine ⟨x, (⟪e, x⟫)⁻¹ • e, hx, h.swap.smul_mem he (inv_nonneg.2 hpx.le), gx,
    good_smul ge (inv_pos.2 hpx), ?_⟩
  rw [inner_smul_left]
  simp only [RCLike.conj_to_real]
  exact inv_mul_cancel₀ hpx.ne'

end TwoCones
end JustQuantum.Lists
