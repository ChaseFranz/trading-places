import TradingPlaces.Proof.JustQuantumDual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Just the quantum things, second joint, part 8: from good rules to all rules (part 2)

What is proved: `TwoCones.from_good`. Let `L x e` be linear in the way `x` and in the rule `e`, and
let it be nought whenever `x` is in the cone and `e` is a good rule that is nought at `x`. Then it
is nought for all rules `e` of the dual cone that are nought at `x`, good or not.

The way. Take the rules `g` of a base that are nought at `x`. Suppose `L x` were positive at one
of them. Choose a point `q` far off on the other side, and for each `n` the rule `g n` of the base
that is farthest from `q + n x`. It is good, and the way that belongs to it, over `n`, tends to
`x`. A limit of the `g n` is nought at `x`, it is on the positive side of `L x`, and by the
hypothesis `L x` is nought there. This cannot be. -/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace Topology
open Filter

namespace JustQuantum.Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {C C' : Set V}

namespace TwoCones

variable (h : TwoCones C C')
include h

/-- The step behind `from_good`, for one side: if `L x` is given by the vector `w` up to a factor,
then no rule `b` that is nought at `x` is on the positive side of `w`. -/
theorem from_good_side (L : V →L[ℝ] V →L[ℝ] ℝ)
    (hL : ∀ x ∈ C, ∀ e ∈ C', Good C e → ⟪e, x⟫ = 0 → L x e = 0) {x w : V} (hx : x ∈ C)
    (hw : ∀ g, L x g = 0 → ⟪w, g⟫ = 0) {b : V} (hb : b ∈ C') (hbx : ⟪b, x⟫ = 0) : ⟪w, b⟫ ≤ 0 := by
  by_contra hneg
  push Not at hneg
  obtain ⟨u, hu, r, hr, low⟩ := h.swap.low
  have Bc := h.swap.base_compact hr low
  have Bn : ∀ y ∈ C', ⟪u, y⟫ = 1 → ‖y‖ ≤ 1 / r := by
    intro y hy hy1
    have := low y hy
    rw [hy1] at this
    rw [le_div_iff₀ hr]; linarith
  have hb0 : b ≠ 0 := by rintro rfl; simp at hneg
  have hp := pos_of_low hr (low b hb) hb0
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = (⟪u, b⟫)⁻¹ • b := ⟨_, rfl⟩
  have mb : b1 ∈ C' := by rw [hb1]; exact h.swap.smul_mem hb (inv_nonneg.2 hp.le)
  have ub : ⟪u, b1⟫ = 1 := by rw [hb1, inner_smul_right, inv_mul_cancel₀ hp.ne']
  have wb : 0 < ⟪w, b1⟫ := by rw [hb1, inner_smul_right]; positivity
  have xb : ⟪x, b1⟫ = 0 := by rw [hb1, inner_smul_right, real_inner_comm b x, hbx, mul_zero]
  obtain ⟨q, hq⟩ : ∃ q, q = b1 - ((2 * (1 / r)) ^ 2 / ⟪w, b1⟫) • w := ⟨_, rfl⟩
  -- the rules farthest from `q + n x`
  have ex : ∀ n : ℕ, ∃ g ∈ C', ⟪u, g⟫ = 1 ∧ ∀ y ∈ C', ⟪u, y⟫ = 1 →
      ‖y - (q + ((n : ℝ) + 1) • x)‖ ≤ ‖g - (q + ((n : ℝ) + 1) • x)‖ := by
    intro n
    obtain ⟨g, hg, hmax⟩ := Bc.exists_isMaxOn ⟨b1, mb, ub⟩
      (f := fun y => ‖y - (q + ((n : ℝ) + 1) • x)‖) (by fun_prop)
    exact ⟨g, hg.1, hg.2, fun y hy hy1 => hmax ⟨hy, hy1⟩⟩
  choose g gC gu gfar using ex
  -- what is known of them
  have pn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have f1 : ∀ n, ⟪x, g n⟫ ≤ 1 / ((n : ℝ) + 1) * ((‖g n - q‖ ^ 2 - ‖b1 - q‖ ^ 2) / 2) := by
    intro n
    have e1 := pow_le_pow_left₀ (norm_nonneg _) (gfar n b1 mb ub) 2
    rw [← sub_sub, ← sub_sub, norm_sub_sq_real (b1 - q), norm_sub_sq_real (g n - q)] at e1
    simp only [inner_smul_right, inner_sub_left, real_inner_comm x b1, real_inner_comm x (g n),
      xb] at e1
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (pn n)]
    linarith
  have f0 : ∀ n, 0 ≤ ⟪x, g n⟫ := fun n => h.swap.nn (gC n) hx
  have f2 : ∀ n, ‖b1 - q‖ ≤ ‖g n - q‖ := by
    intro n
    have e1 := (f0 n).trans (f1 n)
    have e2 : 0 ≤ (‖g n - q‖ ^ 2 - ‖b1 - q‖ ^ 2) / 2 :=
      nonneg_of_mul_nonneg_right e1 (one_div_pos.2 (pn n))
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have f3 : ∀ n, L x (g n) = 1 / ((n : ℝ) + 1) * (L (g n - q) (g n) - ⟪g n - q, g n⟫ * L u (g n))
      + ⟪x, g n⟫ * L u (g n) := by
    intro n
    obtain ⟨m1, m0, gd⟩ := h.swap.far_good hr low (gu n) (gfar n)
    have e1 := hL _ m1 (g n) (gC n) gd (by rw [real_inner_comm]; exact m0)
    simp only [← sub_sub, map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real] at e1 ⊢
    have := (pn n).ne'
    field_simp
    linarith
  -- a limit
  obtain ⟨g0, ⟨g0C, g0u⟩, φ, hφ, lim⟩ := Bc.tendsto_subseq (x := g) fun n => ⟨gC n, gu n⟩
  have l0 : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have lx : Tendsto (fun n => ⟪x, g (φ n)⟫) atTop (𝓝 ⟪x, g0⟫) :=
    ((continuous_const.inner continuous_id).tendsto g0).comp lim
  have x0 : ⟪x, g0⟫ = 0 := by
    refine le_antisymm ?_ (h.swap.nn g0C hx)
    have c1 : Continuous fun y : V => (‖y - q‖ ^ 2 - ‖b1 - q‖ ^ 2) / 2 := by fun_prop
    have l1 := l0.mul ((c1.tendsto g0).comp lim)
    rw [zero_mul] at l1
    exact le_of_tendsto_of_tendsto' lx l1 fun n => f1 (φ n)
  have w0 : 0 < ⟪w, g0⟫ := by
    have c1 : Continuous fun y : V => ‖y - q‖ := by fun_prop
    have l1 := ge_of_tendsto' ((c1.tendsto g0).comp lim) fun n => f2 (φ n)
    rw [hq] at l1
    exact side (by positivity) wb (Bn b1 mb ub) (Bn g0 g0C g0u) l1
  have L0 : L x g0 = 0 := by
    have c1 : Continuous fun y : V => L (y - q) y - ⟪y - q, y⟫ * L u y := by fun_prop
    have c2 : Continuous fun y : V => L u y := by fun_prop
    have c3 : Continuous fun y : V => L x y := by fun_prop
    have l1 := (l0.mul ((c1.tendsto g0).comp lim)).add (lx.mul ((c2.tendsto g0).comp lim))
    rw [x0, zero_mul, zero_mul, add_zero] at l1
    refine tendsto_nhds_unique ((c3.tendsto g0).comp lim) (l1.congr fun n => ?_)
    exact (f3 (φ n)).symm
  exact w0.ne' (hw g0 L0)

/-- **From good rules to all rules.** If `L x e`, linear in `x` and in `e`, is nought whenever `x`
is in the cone and `e` is a good rule that is nought at `x`, then it is nought for each rule `e`
of the dual cone that is nought at `x`. -/
theorem from_good (L : V →L[ℝ] V →L[ℝ] ℝ)
    (hL : ∀ x ∈ C, ∀ e ∈ C', Good C e → ⟪e, x⟫ = 0 → L x e = 0) :
    ∀ x ∈ C, ∀ e ∈ C', ⟪e, x⟫ = 0 → L x e = 0 := by
  intro x hx e he h0
  obtain ⟨w, hw⟩ : ∃ w : V, w = (InnerProductSpace.toDual ℝ V).symm (L x) := ⟨_, rfl⟩
  have hwL : ∀ g, ⟪w, g⟫ = L x g := fun g => by rw [hw]; exact InnerProductSpace.toDual_symm_apply
  have a1 := h.from_good_side L hL (w := w) hx (fun g hg => by rw [hwL, hg]) he h0
  have a2 := h.from_good_side L hL (w := -w) hx (fun g hg => by
    rw [inner_neg_left, hwL, hg, neg_zero]) he h0
  rw [inner_neg_left, hwL] at a2
  rw [hwL] at a1
  linarith

end TwoCones
end JustQuantum.Lists
