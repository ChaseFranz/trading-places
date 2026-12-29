import TradingPlaces.Proof.JustQuantumCone

/-!
# Just the quantum things, second joint, part 12: the form of `J` (part 2)

What is proved: `J(x_s ^ x_{s+r})` written out in the points of the frame (`Data.J_pt`), and from
it the frame, the cone and the form of `J` in one linear bijection (`Data.frame`). -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace ComplexOrder
open NormedSpace (exp)

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V} {J J' : Four V}

namespace Data

variable (h : Data C C' J J') {x e : V} (p : Pair C C' x e)
include h p

/-- `F`, the part of `V` seen by no rule in `T'`, is killed by all `D(t,e)` -/
theorem F_zero {y : V} (hy : y ∈ (T J' e)ᗮ) (t : V) : D J t e y = 0 := by
  refine inner_ext' fun g => ?_
  rw [inner_D, ← h.tr, h.swap.skew e g, h.swap.perp p.swap hy, inner_zero_right, neg_zero]

theorem E_to_F {s t : V} (hs : ⟪e, s⟫ = 0) (ht : ⟪e, t⟫ = 0) : D J t e s ∈ (T J' e)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun η hη => ?_
  rw [inner_D, ← h.tr, h.swap.skew e η, h.swap.form p.swap hη, real_inner_comm e s, hs,
    real_inner_comm e t, ht]
  ring

theorem T_F {w : V} (h1 : w ∈ T J x) (h2 : w ∈ (T J' e)ᗮ) : w = 0 := by
  have he : ⟪e, w⟫ = 0 := (Submodule.mem_orthogonal _ _).1 h2 e (h.swap.x_mem p.swap)
  refine h.swap.rule_zero p.swap (mem_Ed.2 ⟨h1, he⟩) fun t ht => ?_
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 h2 t (mem_Ed.1 ht).1

theorem eAx (t : V) : ⟪e, D J t e x⟫ = 0 := by rw [inner_D, h.self']

/-- the `D(t,e)` commute on `x` -/
theorem comm {s t : V} (hs : ⟪e, s⟫ = 0) (ht : ⟪e, t⟫ = 0) :
    D J s e (D J t e x) = D J t e (D J s e x) :=
  sub_eq_zero.1 (h.T_F p (h.bracket_mem p (h.keeps s e) (h.keeps t e))
    (Submodule.sub_mem _ (h.E_to_F p (h.eAx p t) hs) (h.E_to_F p (h.eAx p s) ht)))

omit h p in
/-- the points `x_t` -/
noncomputable def pt (J : Four V) (x e t : V) : V := exp (D J t e) x

theorem pt_eq {t : V} (ht0 : ⟪e, t⟫ = 0) :
    pt J x e t = x + D J t e x + (2⁻¹ : ℝ) • D J t e (D J t e x) := by
  rw [pt, exp_three _ _ (h.third p ht0)]

/-- `D(r,e) x_s` -/
theorem A_pt {s : V} (hs : ⟪e, s⟫ = 0) (r : V) :
    D J r e (pt J x e s) = D J r e x + D J r e (D J s e x) := by
  rw [h.pt_eq p hs, map_add, map_add, map_smul, h.F_zero p (h.second_perp p hs), smul_zero,
    add_zero]

theorem AA_pt {s r : V} (hs : ⟪e, s⟫ = 0) (hr : ⟪e, r⟫ = 0) :
    D J r e (D J r e (pt J x e s)) = D J r e (D J r e x) := by
  rw [h.A_pt p hs, map_add, h.F_zero p (h.E_to_F p (h.eAx p s) hr), add_zero]

theorem pt_step {s r : V} (hs : ⟪e, s⟫ = 0) (hr : ⟪e, r⟫ = 0) :
    pt J x e (s + r) = pt J x e s + D J r e (pt J x e s)
      + (2⁻¹ : ℝ) • D J r e (D J r e (pt J x e s)) := by
  have hsr : ⟪e, s + r⟫ = 0 := by rw [inner_add_right, hs, hr, add_zero]
  rw [h.AA_pt p hs hr, h.A_pt p hs, h.pt_eq p hsr, h.pt_eq p hs, D_add]
  simp only [ContinuousLinearMap.add_apply, map_add]
  rw [h.comm p hs hr]
  module

omit h p in
theorem D_neg (J : Four V) (t e : V) : D J (-t) e = - D J t e := by
  ext v
  refine inner_ext' fun g => ?_
  rw [inner_D]
  simp only [ContinuousLinearMap.neg_apply, inner_neg_right, inner_D, map_neg]

theorem A_eq {s r : V} (hs : ⟪e, s⟫ = 0) (hr : ⟪e, r⟫ = 0) :
    D J r e (pt J x e s) = (2⁻¹ : ℝ) • (pt J x e (s + r) - pt J x e (s - r)) := by
  have hr' : ⟪e, -r⟫ = 0 := by rw [inner_neg_right, hr, neg_zero]
  rw [sub_eq_add_neg s r, h.pt_step p hs hr, h.pt_step p hs hr', D_neg]
  simp only [ContinuousLinearMap.neg_apply, map_neg]
  module

/-- `(x_s, e)` is a pair again -/
theorem pt_pair {s : V} (hs : ⟪e, s⟫ = 0) : Pair C C' (pt J x e s) e where
  mem := h.point_mem p.mem s
  mem' := p.mem'
  good := by
    have := h.good_flow (h.keeps s e) p.good 1
    rwa [one_smul] at this
  good' := p.good'
  one := by
    have a1 : ⟪e, D J s e (D J s e x)⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 (h.second_perp p hs) e (h.swap.x_mem p.swap)
    rw [h.pt_eq p hs, inner_add_right, inner_add_right, inner_smul_right, p.one, h.eAx p, a1]
    ring

/-- the quarter turn at `x_s` takes `D(r,e) x_s` to `D(Kr,e) x_s` -/
theorem K_pt {s r : V} (hs : s ∈ Ed J x e) (hr : r ∈ Ed J x e) :
    D J (pt J x e s) e (D J r e (pt J x e s)) = D J (D J x e r) e (pt J x e s) := by
  have hs0 := (mem_Ed.1 hs).2
  have hr0 := (mem_Ed.1 hr).2
  have f1 : D J r e (D J s e x) ∈ (T J' e)ᗮ := h.E_to_F p (h.eAx p s) hr0
  have f2 := h.second_perp p hs0
  have q : ∀ z, D J (pt J x e s) e z = D J x e z - D J z e (D J s e x) := by
    intro z
    rw [h.D_swap, h.pt_eq p hs0, map_add, map_add, map_smul, h.F_zero p f2, h.D_swap x z e]
    module
  rw [q, h.A_pt p hs0, h.A_pt p hs0, map_add, h.F_zero p f1, D_add]
  have e1 : D J (D J r e (D J s e x)) e (D J s e x) = 0 := by
    rw [h.D_swap, h.F_zero p f1, neg_zero]
  have e2 : D J r e x = - D J x e r := h.Ax r
  have e3 : D J x e (D J r e x) = r := by rw [e2, map_neg, h.KK_Ed p hr, neg_neg]
  have e4 : D J (D J x e r) e x = r := by rw [h.Ax, h.KK_Ed p hr, neg_neg]
  rw [ContinuousLinearMap.add_apply, e1, e3, e4, e2, D_neg, ContinuousLinearMap.neg_apply]
  module

/-- **The form of `J`.** Let `x`, `e` be a pair of good rays, `s` and `r` directions with `J(x^s)`
and `J(x^r)` over `x` and `e(s) = e(r) = 0`, and `x_s = exp(D(s,e)) x`. Put `a = D(r,e) x_s` and
`b = D(K r,e) x_s`. Then `J(x_s ^ x_{s+r}) = x_s ^ b + (a ^ b)/2`. -/
theorem J_pt {s r : V} (hs : s ∈ Ed J x e) (hr : r ∈ Ed J x e) (g k : V) :
    J (pt J x e s) (pt J x e (s + r)) g k
      = ⟪g, pt J x e s⟫ * ⟪k, D J (D J x e r) e (pt J x e s)⟫
        - ⟪k, pt J x e s⟫ * ⟪g, D J (D J x e r) e (pt J x e s)⟫
        + 2⁻¹ * (⟪g, D J r e (pt J x e s)⟫ * ⟪k, D J (D J x e r) e (pt J x e s)⟫
          - ⟪k, D J r e (pt J x e s)⟫ * ⟪g, D J (D J x e r) e (pt J x e s)⟫) := by
  have hs0 := (mem_Ed.1 hs).2
  have hr0 := (mem_Ed.1 hr).2
  have pq := h.pt_pair p hs0
  have hKb := h.K_pt p hs hr
  rw [h.pt_step p hs0 hr0]
  have hyF : D J r e (D J r e (pt J x e s)) ∈ (T J' e)ᗮ := by
    rw [h.AA_pt p hs0 hr0]; exact h.second_perp p hr0
  generalize hq : pt J x e s = q at *
  have m := h.flow_mem pq (h.keeps r e)
  have j1 := h.form pq m g k
  rw [hKb] at j1
  have a1 : ⟪g - ⟪g, q⟫ • e, q⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, pq.one]; simp
  have a2 : ⟪k - ⟪k, q⟫ • e, q⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, pq.one]; simp
  have j2 := h.second pq (h.keeps r e) a1 a2
  rw [hKb] at j2
  have z1 : ∀ g, J q (D J r e (D J r e q)) g e = 0 := by
    intro g
    rw [h.skew, ← inner_D, h.F_zero p hyF, inner_zero_right, neg_zero]
  have z2 : ∀ g, J q (D J r e (D J r e q)) e g = 0 := by
    intro g
    rw [h.skew', z1, neg_zero]
  have b1 : ⟪e, D J r e q⟫ = 0 := by rw [inner_D, h.self']
  have b2 : ⟪e, D J (D J x e r) e q⟫ = 0 := by rw [inner_D, h.self']
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, z1, z2, inner_sub_left, inner_smul_left, RCLike.conj_to_real, b1, b2] at j2
  rw [map_add, map_add, map_smul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h.self, j1]
  linarith

omit p in
/-- **The frame.** If a cone in a space with more than one point has `Data`, then for some `k`
there are a linear bijection `Φ` of the space onto the Hermitian matrices with `k + 1` rows, and a
point `X z` for each `z` in `ℂ^k`, such that `Φ` takes the cone onto the positive semidefinite
matrices and each `X z` to the matrix `conj(u) u^T` with `u = (1, z)`, and
`J(X z ^ X (z + d)) = X z ^ b + (a ^ b)/2` with `a = (X (z + d) - X (z - d))/2` and
`b = (X (z - i d) - X (z + i d))/2`. -/
theorem frame [Nontrivial V] : ∃ (k : ℕ) (Φ : V ≃ₗ[ℝ] Hk k) (X : (Fin k → ℂ) → V),
    (∀ y, y ∈ C ↔ (Φ y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).PosSemidef) ∧
    (∀ z, Φ (X z) = R (Fin.cons 1 z)) ∧
    ∀ z d g l, ∀ a b, a = (2⁻¹ : ℝ) • (X (z + d) - X (z - d)) →
      b = (2⁻¹ : ℝ) • (X (z - Complex.I • d) - X (z + Complex.I • d)) →
      J (X z) (X (z + d)) g l = ⟪g, X z⟫ * ⟪l, b⟫ - ⟪l, X z⟫ * ⟪g, b⟫
        + 2⁻¹ * (⟪g, a⟫ * ⟪l, b⟫ - ⟪l, a⟫ * ⟪g, b⟫) := by
  obtain ⟨x, e, p⟩ := h.exists_pair
  let KE : Ed J x e →ₗ[ℝ] Ed J x e := (D J x e).toLinearMap.restrict fun t ht => h.K_Ed p ht
  have hKE : ∀ t : Ed J x e, ((KE t : Ed J x e) : V) = D J x e t := fun t => rfl
  have hKK : ∀ t : Ed J x e, KE (KE t) = -t := fun t => Subtype.ext (by
    rw [hKE, hKE, h.KK_Ed p t.2]; rfl)
  obtain ⟨k, b, hb'⟩ := complex_frame (-KE) (fun t => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg, hKK])
  have hb : ∀ z, KE (b z) = - b (Complex.I • z) := fun z => by
    rw [hb', LinearMap.neg_apply, neg_neg]
  -- the functional that belongs to `c`
  let φ : (Fin k → ℂ) → (Ed J x e →ₗ[ℝ] ℝ) := fun c =>
    { toFun := fun t => -2 * (∑ j, b.symm t j * c j).re
      map_add' := by
        intro s t
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]
        ring
      map_smul' := by
        intro r t
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul,
          mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul]
        ring }
  have hφ : ∀ c z, φ c (b z) = -2 * (∑ j, z j * c j).re := by
    intro c z
    show -2 * (∑ j, b.symm (b z) j * c j).re = _
    rw [LinearEquiv.symm_apply_apply]
  have hφK : ∀ c z, φ c (KE (b z)) = -2 * (∑ j, z j * c j).im := by
    intro c z
    rw [hb, map_neg, hφ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Complex.I_mul_re]
    ring
  choose η hη hηt using fun c => h.exists_rule p (φ c)
  -- every rule in `E'` belongs to some `c`
  have onto : ∀ η0 ∈ Ed J' e x, ∃ c, η c = η0 := by
    intro η0 h0
    let ψ : (Fin k → ℂ) →ₗ[ℝ] ℝ :=
      (innerSL ℝ η0).toLinearMap ∘ₗ (Ed J x e).subtype ∘ₗ b.toLinearMap
    have hψ : ∀ z, ψ z = ⟪η0, ((b z : Ed J x e) : V)⟫ := fun z => rfl
    let c : Fin k → ℂ := fun j => ⟨-(1/2) * ψ (Pi.single j 1), (1/2) * ψ (Pi.single j Complex.I)⟩
    refine ⟨c, ?_⟩
    have e1 : ∀ z, ψ z = φ c (b z) := by
      intro z
      have e2 : z = ∑ j, ((z j).re • (Pi.single j (1 : ℂ) : Fin k → ℂ)
          + (z j).im • (Pi.single j Complex.I : Fin k → ℂ)) := by
        conv_lhs => rw [← Finset.univ_sum_single z]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
        congr 1
        simp only [Complex.real_smul, mul_one]
        exact (Complex.re_add_im (z j)).symm
      rw [hφ]
      conv_lhs => rw [e2]
      rw [map_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_smul, map_smul, Complex.mul_re]
      simp only [smul_eq_mul, c]
      ring
    refine sub_eq_zero.1 (h.rule_zero p (Submodule.sub_mem _ (hη c) h0) fun t ht => ?_)
    rw [inner_sub_left, hηt c ⟨t, ht⟩]
    have e3 := e1 (b.symm ⟨t, ht⟩)
    rw [LinearEquiv.apply_symm_apply, hψ, LinearEquiv.apply_symm_apply] at e3
    rw [← e3, sub_self]
  obtain ⟨Φ, hX, hΦ⟩ := psd_of_frame (k := k) h.dual
    (fun z => pt J x e (b z : V)) (fun c => exp (D J' (η c) x) e)
    (fun z => h.point_mem p.mem _) (fun c => h.swap.point_mem p.mem' _)
    (fun c z => by
      have m1 := mem_Ed.1 (b z).2
      have m2 := mem_Ed.1 (hη c)
      show ⟪exp (D J' (η c) x) e, exp (D J (b z : V) e) x⟫ = _
      rw [h.pairing p m1.1 m1.2 m2.1 m2.2, hηt, ← hKE, hηt, hφ, hφK, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      ring)
    (fun g hg => h.points_span p fun t ht => by
      have := hg (b.symm ⟨t, ht⟩)
      simp only [LinearEquiv.apply_symm_apply] at this
      exact this)
    (fun y hy => h.swap.points_span p.swap fun η0 h0 => by
      obtain ⟨c, rfl⟩ := onto η0 h0
      rw [real_inner_comm]; exact hy c)
  refine ⟨k, Φ, fun z => pt J x e (b z : V), hΦ, hX, ?_⟩
  intro z d g l a' b' ha' hb''
  beta_reduce at ha' hb''
  have hs := (b z).2
  have hr := (b d).2
  have hs0 := (mem_Ed.1 hs).2
  have hr0 := (mem_Ed.1 hr).2
  have hKr := h.K_Ed p hr
  have hKr0 := (mem_Ed.1 hKr).2
  have c1 : ∀ z d, ((b (z + d) : Ed J x e) : V) = (b z : V) + (b d : V) := fun z d => by
    rw [map_add]; rfl
  have c2 : ∀ z d, ((b (z - d) : Ed J x e) : V) = (b z : V) - (b d : V) := fun z d => by
    rw [map_sub]; rfl
  have c3 : ((b (Complex.I • d) : Ed J x e) : V) = - D J x e (b d : V) := by
    rw [← hKE, hb]; simp
  have ea : a' = D J (b d : V) e (pt J x e (b z : V)) := by
    rw [ha', h.A_eq p hs0 hr0, c1, c2]
  have eb : b' = D J (D J x e (b d : V)) e (pt J x e (b z : V)) := by
    rw [hb'', h.A_eq p hs0 hKr0, c1, c2, c3, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [ea, eb]
  show J (pt J x e (b z : V)) (pt J x e (b (z + d) : V)) g l = _
  rw [c1]
  exact h.J_pt p hs hr g l

end Data
end JustQuantum.Lists
