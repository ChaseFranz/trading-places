import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

/-!
# Four demands: sums, multiples and products (part 5, claim W, tools)

Two tools for claim W. They speak of sets of points in a real space and of lists of numbers, and of
nothing else.

* `Several.two_sides`: take a convex set, and a count that goes along with sums and multiples and
  is one on each point of the set. What is made up from the set by sums and multiples, is not nought
  and has the count nought is a multiple of the difference of two points of the set.
* `Several.products_enough_of`: if some lists make up all lists of numbers by sums and multiples,
  then their products, one factor for each place, make up all products of lists.
  `Several.single_product`: what is one at one row of places and nought at all others is a product.

The way: for a convex set the multiples of a point less a multiple of a point are closed under sums
and multiples. And a product of lists is a sum of products if one of its factors is a sum: so change
one factor after the other.
-/
namespace HalfATrade

namespace Several

/-! ## A plus side and a minus side -/

section Sides

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V}

/-- What a convex set makes up by sums and multiples is a multiple of one of its points less a
multiple of another one. -/
theorem two_multiples (hC : Convex ℝ C) (hne : C.Nonempty) {d : V} (hd : d ∈ Submodule.span ℝ C) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∃ x ∈ C, ∃ y ∈ C, d = a • x - b • y := by
  -- the sum of two multiples, both not below nought, is such a multiple
  have add : ∀ {a a' : ℝ} {x x' : V}, 0 ≤ a → 0 ≤ a' → x ∈ C → x' ∈ C →
      ∃ z ∈ C, a • x + a' • x' = (a + a') • z := by
    intro a a' x x' ha ha' hx hx'
    rcases eq_or_lt_of_le (add_nonneg ha ha') with h | h
    · have h1 : a = 0 := by linarith
      have h2 : a' = 0 := by linarith
      exact ⟨x, hx, by rw [h1, h2]; simp⟩
    · refine ⟨(a / (a + a')) • x + (a' / (a + a')) • x', hC hx hx' (by positivity) (by positivity)
        (by rw [← add_div, div_self h.ne']), ?_⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
  obtain ⟨x₀, hx₀⟩ := hne
  induction hd using Submodule.span_induction with
  | mem x hx => exact ⟨1, 0, zero_le_one, le_rfl, x, hx, x, hx, by simp⟩
  | zero => exact ⟨0, 0, le_rfl, le_rfl, x₀, hx₀, x₀, hx₀, by simp⟩
  | add d d' _ _ h h' =>
    obtain ⟨a, b, ha, hb, x, hx, y, hy, rfl⟩ := h
    obtain ⟨a', b', ha', hb', x', hx', y', hy', rfl⟩ := h'
    obtain ⟨z, hz, h1⟩ := add ha ha' hx hx'
    obtain ⟨u, hu, h2⟩ := add hb hb' hy hy'
    exact ⟨a + a', b + b', add_nonneg ha ha', add_nonneg hb hb', z, hz, u, hu, by
      rw [← h1, ← h2]; abel⟩
  | smul c d _ h =>
    obtain ⟨a, b, ha, hb, x, hx, y, hy, rfl⟩ := h
    rcases le_total 0 c with hc | hc
    · exact ⟨c * a, c * b, mul_nonneg hc ha, mul_nonneg hc hb, x, hx, y, hy, by
        rw [smul_sub, smul_smul, smul_smul]⟩
    · refine ⟨-c * b, -c * a, mul_nonneg (neg_nonneg.mpr hc) hb, mul_nonneg (neg_nonneg.mpr hc) ha,
        y, hy, x, hx, ?_⟩
      module

/-- **A plus side and a minus side.** Take a convex set of a real space, and a count that goes along
with sums and multiples and is one on each point of the set. If something that is not nought is made
up from the set by sums and multiples, and its count is nought, then it is a multiple, with a factor
above nought, of the difference of two points of the set. -/
theorem two_sides (hC : Convex ℝ C) (φ : V →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, φ x = 1) {d : V}
    (hd : d ∈ Submodule.span ℝ C) (h0 : φ d = 0) (hne : d ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∃ x ∈ C, ∃ y ∈ C, d = a • (x - y) := by
  have hC0 : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Submodule.span_empty] at hd
    exact hne ((Submodule.mem_bot ℝ).mp hd)
  obtain ⟨a, b, ha, -, x, hx, y, hy, rfl⟩ := two_multiples hC hC0 hd
  rw [map_sub, map_smul, map_smul, hφ x hx, hφ y hy, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h0
  obtain rfl : a = b := by linarith
  refine ⟨a, lt_of_le_of_ne ha fun h => hne ?_, x, hx, y, hy, (smul_sub _ _ _).symm⟩
  rw [← h, zero_smul, zero_smul, sub_zero]

end Sides

/-! ## Products make up everything -/

section Products

variable {ι U : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of `f i (u i)` over all places, as a rule that goes along with sums and multiples in
each `f i`. -/
noncomputable def productRule (ι U : Type*) [Fintype ι] :
    MultilinearMap (RingHom.id ℝ) (fun _ : ι => U → ℝ) ((ι → U) → ℝ) :=
  MultilinearMap.pi fun u =>
    (MultilinearMap.mkPiAlgebra ℝ ι ℝ).compLinearMap fun i => LinearMap.proj (u i)

omit [DecidableEq ι] in
theorem productRule_apply (f : ι → U → ℝ) (u : ι → U) : productRule ι U f u = ∏ i, f i (u i) := rfl

/-- **Products make up everything.** If the lists in `S` make up all lists of numbers by sums and
multiples, then each product of lists, one for each place, is made up by sums and multiples from
products of lists in `S`. -/
theorem products_enough_of {S : Set (U → ℝ)} (hS : Submodule.span ℝ S = ⊤) (f : ι → U → ℝ) :
    productRule ι U f ∈ Submodule.span ℝ (productRule ι U '' {x | ∀ i, x i ∈ S}) := by
  have key : ∀ t : Finset ι, ∀ f : ι → U → ℝ, (∀ i, i ∉ t → f i ∈ S) →
      productRule ι U f ∈ Submodule.span ℝ (productRule ι U '' {x | ∀ i, x i ∈ S}) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun f h => Submodule.subset_span ⟨f, fun i => h i (Finset.notMem_empty i), rfl⟩
    | insert j t _ ih =>
      intro f h
      suffices h1 : ∀ g ∈ Submodule.span ℝ S, productRule ι U (Function.update f j g) ∈
          Submodule.span ℝ (productRule ι U '' {x | ∀ i, x i ∈ S}) by
        have h2 := h1 (f j) (hS ▸ Submodule.mem_top)
        rwa [Function.update_eq_self] at h2
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        refine ih _ fun i hi => ?_
        rcases eq_or_ne i j with rfl | hij
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hij]
          exact h i (by simp [hij, hi])
      | zero =>
        rw [MultilinearMap.map_update_zero]
        exact Submodule.zero_mem _
      | add g g' _ _ hg hg' =>
        rw [MultilinearMap.map_update_add]
        exact Submodule.add_mem _ hg hg'
      | smul c g _ hg =>
        rw [MultilinearMap.map_update_smul]
        exact Submodule.smul_mem _ _ hg
  exact key Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi

omit [DecidableEq ι] in
/-- What is one at one row of places and nought at all others is a product. -/
theorem single_product [DecidableEq U] (o : ι → U) :
    productRule ι U (fun i => Pi.single (o i) 1) = Pi.single o 1 := by
  funext u
  rw [productRule_apply]
  simp only [Pi.single_apply, funext_iff]
  rw [Fintype.prod_ite_zero]
  simp

end Products

end Several

end HalfATrade
