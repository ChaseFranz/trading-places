import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Three demands: means of turns (part 5, beside *things of things*)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This file is on matrices only. A *turn* takes a matrix `X` to `U X Uᴴ`, with `Uᴴ U = 1`. If a toss
decides between turns, what comes of `X` is a mean of what comes of it by the single turns.

What is proved here, in plain words:

* `isCompact_hull`: the means of the members of a closed and bounded set are a closed and bounded
  set (for a space with finitely many dimensions).
* `mean_is_one`: if some matrices stretch nothing, and their mean, done twice, stretches nothing
  either, then they are all the same matrix.
* `LinearRule`, `ruled`, `turnRule`: rules that go along with sums and multiples, written down so
  that one can speak of means and of limits of them.

What is made of it stands in `ThreeDemandsGroupsTurns.lean` (`single_turn`): if a mean of turns each
of which leaves one row alone is, done twice, a single turn that leaves this row alone, then it is
itself a single turn, one of those of which it is the mean.

The way: a rule is written down by what it makes of each matrix with a single one (`LinearRule`).
The mean `A` of the matrices `U` can be read off from what the rule makes of the matrices with one
column only. The mean of the squares of the distances of the `U` from `A` is `1 - Aᴴ A`. If `A`
done twice stretches nothing, then neither does `A`, so this is nought, and so are all distances.
-/

namespace HalfATrade

open Matrix

namespace Three

/-! ## Means of a closed and bounded set -/

/-- The odds of a toss between `d` cases: not below nought, and together one. -/
def oddsFor (d : ℕ) : Set (Fin d → ℝ) := {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1}

theorem isCompact_odds (d : ℕ) : IsCompact (oddsFor d) := by
  refine (isCompact_univ_pi fun _ : Fin d =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun c hc i _ => ⟨hc.1 i, ?_⟩
  · have h : oddsFor d = (⋂ i, {c | 0 ≤ c i}) ∩ {c | ∑ i, c i = 1} := by
      ext c
      simp [oddsFor]
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · rw [← hc.2]
    exact Finset.single_le_sum (fun j _ => hc.1 j) (Finset.mem_univ i)

/-- **The means of the members of a closed and bounded set are a closed and bounded set.** The space
has finitely many dimensions. -/
theorem isCompact_hull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  let d := Module.finrank ℝ V + 1
  let g : (Fin d → ℝ) × (Fin d → V) → V := fun x => ∑ i, x.1 i • x.2 i
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have h1 : IsCompact (oddsFor d ×ˢ Set.pi Set.univ fun _ : Fin d => s) :=
    (isCompact_odds d).prod (isCompact_univ_pi fun _ => hs)
  have h2 : convexHull ℝ s = g '' (oddsFor d ×ˢ Set.pi Set.univ fun _ : Fin d => s) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, haff, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have h3 : Fintype.card ι ≤ Fintype.card (Fin d) := by
        rw [Fintype.card_fin]
        exact haff.card_le_finrank_succ.trans
          (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h3
      have h4 : ∀ j ∉ Set.range e, Function.extend e w 0 j = 0 := fun j hj =>
        Function.extend_apply' _ _ _ hj
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => p), ⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
      · change 0 ≤ Function.extend e w 0 j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact (hw i).le
        · rw [h4 j hj]
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w _ h4 fun i =>
          (e.injective.extend_apply w 0 i).symm).symm
      · intro j _
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          change Function.extend e z (fun _ => p) (e i) ∈ s
          rw [e.injective.extend_apply]
          exact hz ⟨i, rfl⟩
        · change Function.extend e z (fun _ => p) j ∈ s
          rw [Function.extend_apply' _ _ _ hj]
          exact hp
      · refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
        · change Function.extend e w 0 j • _ = 0
          rw [h4 j hj, zero_smul]
        · change _ = Function.extend e w 0 (e i) • Function.extend e z (fun _ => p) (e i)
          rw [e.injective.extend_apply, e.injective.extend_apply]
    · rintro _ ⟨⟨c, z⟩, ⟨hc, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hc.1 i) hc.2 fun i _ =>
        subset_convexHull ℝ s (hz i (Set.mem_univ i))
  rw [h2]
  exact h1.image hg

/-! ## Rules for matrices, and turns -/

section Rules

variable {I : Type*} [Fintype I]

/-- **A rule for matrices** that goes along with sums and multiples, written down by what it makes
of each matrix with a single one: `t k l p q` is the entry at `p`, `q` of what it makes of the
matrix that has a one at `k`, `l` and nought everywhere else. -/
abbrev LinearRule (I : Type*) := I → I → I → I → ℂ

/-- What a rule makes of a matrix. -/
def ruled (t : LinearRule I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun p q => ∑ k, ∑ l, X k l * t k l p q

/-- **To turn by `U`:** the rule that takes `X` to `U X Uᴴ`. -/
def turnRule {I : Type*} (U : Matrix I I ℂ) : LinearRule I := fun k l p q => U p k * star (U q l)

theorem ruled_turnRule (U X : Matrix I I ℂ) : ruled (turnRule U) X = U * X * Uᴴ := by
  ext p q
  rw [Matrix.mul_apply, ruled, Matrix.of_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [turnRule, Matrix.conjTranspose_apply]
  ring

theorem ruled_add (t : LinearRule I) (X Y : Matrix I I ℂ) :
    ruled t (X + Y) = ruled t X + ruled t Y := by
  ext p q
  simp only [ruled, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem ruled_smul (t : LinearRule I) (c : ℂ) (X : Matrix I I ℂ) :
    ruled t (c • X) = c • ruled t X := by
  ext p q
  simp only [ruled, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- What a rule makes of `X`, as a map that goes along with sums and multiples of `X`. -/
def ruledMap (t : LinearRule I) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun := ruled t
  map_add' := ruled_add t
  map_smul' := ruled_smul t

/-- What a rule makes of `X`, as a map that goes along with sums and real multiples of the rule. -/
def ruledBy (X : Matrix I I ℂ) : LinearRule I →ₗ[ℝ] Matrix I I ℂ where
  toFun t := ruled t X
  map_add' t s := by
    ext p q
    simp only [ruled, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c t := by
    ext p q
    simp only [ruled, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
      Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem ruledBy_apply (X : Matrix I I ℂ) (t : LinearRule I) : ruledBy X t = ruled t X := rfl

theorem continuous_ruled (X : Matrix I I ℂ) : Continuous fun t : LinearRule I => ruled t X := by
  refine continuous_matrix fun p q => ?_
  change Continuous fun t : LinearRule I => ∑ k, ∑ l, X k l * t k l p q
  fun_prop

omit [Fintype I] in
theorem continuous_turnRule : Continuous (turnRule : Matrix I I ℂ → LinearRule I) := by
  refine continuous_pi fun k => continuous_pi fun l => continuous_pi fun p => continuous_pi
    fun q => ?_
  exact (continuous_id.matrix_elem p k).mul (continuous_id.matrix_elem q l).star

end Rules

/-! ## A mean that stretches nothing if done twice -/

section Mean

variable {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]

omit [DecidableEq I] in
theorem square_nonneg (M : Matrix I I ℂ) : 0 ≤ (Mᴴ * M).trace.re := by
  open scoped ComplexOrder in
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).1

omit [DecidableEq I] in
open scoped ComplexOrder in
theorem eq_zero_of_square {M : Matrix I I ℂ} (h : (Mᴴ * M).trace.re = 0) : M = 0 := by
  have h1 : (Mᴴ * M).trace = 0 := by
    have h2 := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg
    exact Complex.ext h h2.2.symm
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1

/-- **Matrices whose mean, done twice, stretches nothing are all the same.** Conditions: finitely
many matrices `U i`, each with `(U i)ᴴ (U i) = 1`; odds above nought that add up to one; `A` is the
mean; and `(A A)ᴴ (A A) = 1`. Then each `U i` is `A`. -/
theorem mean_is_one {c : ι → ℝ} (hc : ∀ i, 0 < c i) (h1 : ∑ i, c i = 1) {U : ι → Matrix I I ℂ}
    (hU : ∀ i, (U i)ᴴ * U i = 1) {A : Matrix I I ℂ} (hA : ∑ i, c i • U i = A)
    (h2 : (A * A)ᴴ * (A * A) = 1) (i : ι) : U i = A := by
  -- the mean of the squares of the distances
  have h3 : ∑ i, c i • ((U i - A)ᴴ * (U i - A)) = 1 - Aᴴ * A := by
    have h4 : ∀ i, c i • ((U i - A)ᴴ * (U i - A)) =
        c i • (1 : Matrix I I ℂ) - (c i • U i)ᴴ * A - Aᴴ * (c i • U i) + c i • (Aᴴ * A) := by
      intro i
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hU,
        Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul]
      simp only [smul_sub]
      abel
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul, h1, one_smul, one_smul,
      ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.conjTranspose_sum, hA]
    abel
  have h5 : ∀ B : Matrix I I ℂ, ∑ i, c i * (((U i - A) * B)ᴴ * ((U i - A) * B)).trace.re =
      (Bᴴ * B).trace.re - ((A * B)ᴴ * (A * B)).trace.re := by
    intro B
    have h6 := congrArg (fun X : Matrix I I ℂ => (Bᴴ * X * B).trace.re) h3
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_sub, Complex.sub_re, Matrix.mul_one, smul_eq_mul] at h6
    simp only [Matrix.conjTranspose_mul]
    rw [show Bᴴ * Aᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B by simp only [Matrix.mul_assoc]]
    rw [← h6]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.trace_sub, Complex.sub_re]
  have h7 := h5 1
  have h8 := h5 A
  rw [h2] at h8
  simp only [Matrix.mul_one, Matrix.conjTranspose_one] at h7
  have h9 : ∑ i, c i * ((U i - A)ᴴ * (U i - A)).trace.re = 0 := by
    have a1 : 0 ≤ ∑ i, c i * ((U i - A)ᴴ * (U i - A)).trace.re :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (square_nonneg _)
    have a2 : 0 ≤ ∑ i, c i * (((U i - A) * A)ᴴ * ((U i - A) * A)).trace.re :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (square_nonneg _)
    linarith
  have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hc i).le (square_nonneg (U i - A))).mp h9 i (Finset.mem_univ i)
  exact sub_eq_zero.mp (eq_zero_of_square ((mul_eq_zero.mp h10).resolve_left (hc i).ne'))

end Mean

end Three

end HalfATrade
