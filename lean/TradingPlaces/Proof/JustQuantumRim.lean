import TradingPlaces.Proof.JustQuantumEndless
import TradingPlaces.Proof.JustQuantumOneStep

/-!
# Just the quantum things: how many questions, and what the rim is (part 2)

*What is proved.*

* `how_many_questions`, given the third joint (`CoreOfSheets`): with a finite list of questions, not
  empty, there is a world that meets all demands but the last just if the number of questions is `N`
  times `N` less one for some `N` from two on: 3, 8, 15 and so on.
* `quantum_inside_can_be`, without the joint: only on the rim can ways be missing. That they can be
  missing there is shown in `JustQuantumNoRim.lean`.

*The way, in plain words.* The first is claims F and G put together. For the second, say that a
density matrix is inside if some multiple of the matrix one, above nought, can be taken from it and
what is left is not below nought. Around the leanings of such a matrix all leanings, if they are
near enough, are those of density matrices. So they lie in the inside of the body, and the inside
of a convex body is the same with the rim and without it. -/

namespace HalfATrade
namespace JustWorld

open Matrix
open Levels
open World_ hiding answer table
open Worlds hiding table sheet_trade sheet_toss leaning_otherNames
open scoped Kronecker ComplexOrder

/-! ## The number of questions -/

/-- A full list stays a full list if the questions get other names. -/
theorem fullList_renamed {Q P : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E)
    (e : P ≃ Q) : FullList fun p => E (e p) := by
  have h : withOne (fun p => E (e p)) = withOne E ∘ e.optionCongr := by
    funext i
    cases i <;> rfl
  refine ⟨fun q a => ?_, ?_, ?_⟩
  · exact hE.not_below (e q) a
  · rw [h]
    exact hE.apart.comp _ e.optionCongr.injective
  · rw [h, e.optionCongr.surjective.range_comp]
    exact hE.enough

/-! ## The inside -/

section Inside

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix is **inside** if some multiple of the matrix one, above nought, can be taken from it
and what is left is not below nought. -/
def Inside (r : Matrix n n ℂ) : Prop := ∃ c : ℝ, 0 < c ∧ (r - c • (1 : Matrix n n ℂ)).PosSemidef

/-- In the words of the textbooks: a matrix is inside just if it is positive definite. -/
theorem inside_iff_posDef (r : Matrix n n ℂ) : Inside r ↔ r.PosDef := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 : (c • (1 : Matrix n n ℂ)).PosDef := Matrix.PosDef.one.smul hc
    have h2 := h1.add_posSemidef h
    rwa [add_sub_cancel] at h2
  · intro h
    rcases isEmpty_or_nonempty n with hn | hn
    · exact ⟨1, one_pos, by rw [Subsingleton.elim (r - _) 0]; exact .zero⟩
    open scoped Matrix.Norms.L2Operator MatrixOrder in
    have h1 : ∃ c > 0, algebraMap ℝ (Matrix n n ℂ) c ≤ r :=
      (CFC.exists_pos_algebraMap_le_iff r h.isHermitian.isSelfAdjoint).2 fun x hx =>
        (Matrix.isStrictlyPositive_iff_posDef.2 h).spectrum_pos hx
    obtain ⟨c, hc, h2⟩ := h1
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h2
    exact ⟨c, hc, h2⟩

end Inside

/-- The leanings which density matrices give. -/
def body {Q : Type*} {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) : Set (Q → ℝ) :=
  {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re}

/-- Around the leanings of a density matrix that is inside there is room for all others near by. -/
theorem room_around {Q : Type*} [Fintype Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (hE : FullList E) {r : Matrix (Fin N) (Fin N) ℂ} (hr : Density r) (hin : Inside r) :
    (fun q => (r * yesLessNo E (some q)).trace.re) ∈ interior (body E) := by
  classical
  obtain ⟨c, hc, hin⟩ := hin
  choose D hD using exists_direction hE
  choose b hb using fun q => exists_bound (hD q).1
  have hB : 0 ≤ ∑ q, b q := Finset.sum_nonneg fun q _ => (hb q).1.le
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨c / (1 + ∑ q, b q), by positivity, fun X hX => ?_⟩
  set X0 : Q → ℝ := fun q => (r * yesLessNo E (some q)).trace.re with hX0
  have h1 : ∀ q, |X q - X0 q| ≤ c / (1 + ∑ q, b q) := fun q => by
    have h2 := (dist_le_pi_dist X X0 q).trans (Metric.mem_ball.1 hX).le
    rwa [Real.dist_eq] at h2
  let t : Q → ℝ := fun q => (X q - X0 q) / 4
  have ht : ∑ q, |t q| * b q ≤ c := by
    have h2 : ∀ q, |t q| * b q ≤ c / (1 + ∑ q, b q) * b q := fun q => by
      refine mul_le_mul_of_nonneg_right ?_ (hb q).1.le
      have h3 : |t q| = |X q - X0 q| / 4 := by simp only [t, abs_div]; norm_num
      have h4 := h1 q
      have h5 := abs_nonneg (X q - X0 q)
      rw [h3]
      linarith
    refine (Finset.sum_le_sum fun q _ => h2 q).trans ?_
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨r + ∑ q, t q • D q, ⟨?_, ?_⟩, fun p => ?_⟩
  · have h2 : ∀ q, ((|t q| * b q) • (1 : Matrix (Fin N) (Fin N) ℂ) + t q • D q).PosSemidef := by
      intro q
      rcases abs_cases (t q) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h5 := (hb q).2.1.smul h4
        rw [h3]
        convert h5 using 1
        module
      · have h5 := (hb q).2.2.smul (a := -t q) (by linarith)
        rw [h3]
        convert h5 using 1
        module
    have h3 := (hin.add (Matrix.PosSemidef.one.smul (sub_nonneg.2 ht))).add
      (Matrix.posSemidef_sum Finset.univ fun q _ => h2 q)
    convert h3 using 1
    rw [Finset.sum_add_distrib, ← Finset.sum_smul]
    module
  · rw [Matrix.trace_add, Matrix.trace_sum, hr.trace_one]
    simp [Matrix.trace_smul, (hD _).2.1]
  · have h2 : ∀ q, ((t q • D q) * yesLessNo E (some p)).trace.re =
        if q = p then X p - X0 p else 0 := by
      intro q
      simp only [yesLessNo, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, Matrix.trace_sub, (hD q).2.1]
      by_cases hq : q = p
      · subst hq
        rw [(hD q).2.2.1]
        simp [t]
        ring
      · rw [(hD q).2.2.2 p (Ne.symm hq)]
        simp [hq]
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
    simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change X p = X0 p + _
    ring

end JustWorld

open JustWorld Levels

/-- **How many questions can there be, given the joint.** Let the joint (`CoreOfSheets`) hold, and
take a finite list of questions, not empty. There is a world with these questions that meets all
demands but the last if and only if the number of questions is `N` times `N` less one for some `N`
from two on. -/
theorem how_many_questions (core : CoreOfSheets) (Q : Type) [Fintype Q] [Nonempty Q] :
    (∃ W : World Q, ∀ i, i ≠ 8 → Demand W i) ↔ ∃ N, 2 ≤ N ∧ Fintype.card Q + 1 = N ^ 2 := by
  constructor
  · rintro ⟨W, h⟩
    obtain ⟨N, hN, hcard, -⟩ := just_the_quantum_things core Q W h
    exact ⟨N, hN, hcard⟩
  · rintro ⟨N, hN, hcard⟩
    obtain ⟨⟨E, hE⟩, h⟩ := each_of_them N hN
    have e : Q ≃ Fin (N ^ 2 - 1) := Fintype.equivFinOfCardEq (by omega)
    obtain ⟨W, -, h1, -⟩ := h Q _ (fullList_renamed hE e)
    exact ⟨W, h1⟩

open scoped ComplexOrder in
/-- **Only on the rim can ways be missing.** Let a world with a finite list of questions, not
empty, meet the demands *by chance*, *tosses* and *questions*, and let the ways of one thing, with
the rim, be those which the density matrices give for a full list of questions. Then each density
matrix that is positive definite gives a way in which one thing can be. (No joint is needed.) -/
theorem quantum_inside_can_be {Q : Type*} [Finite Q] [Nonempty Q] {W : World Q} {N : ℕ}
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (h0 : Demand W 0) (h1 : Demand W 1) (h2 : Demand W 2)
    (hE : FullList E) (hone : closure W.one = quantumWays E) {r : Matrix (Fin N) (Fin N) ℂ}
    (hr : Density r) (hin : r.PosDef) : chances E r ∈ W.one := by
  have := Fintype.ofFinite Q
  have hinj : Function.Injective (Worlds.leansBy : (Q → ℝ) → Way Q) :=
    Function.LeftInverse.injective Worlds.leaning_leansBy
  have h3 : closure (World_.leanings W) = body E := by
    refine Set.image_injective.2 hinj ?_
    change Worlds.leansBy '' closure (leaning '' W.one) = Worlds.leansBy '' body E
    rw [← closure_of_ways fun x hx => (h0.1 x hx).add_up, hone]
    exact (ways_of_leanings E).symm
  have h4 := room_around hE hr ((inside_iff_posDef r).2 hin)
  rw [← h3, (World_.leanings_convex h1).interior_closure_eq_interior_of_nonempty_interior
    (World_.has_inner_points (World_.leanings_nonempty h2) (World_.leanings_own h0 h2)
      (World_.leanings_convex h1))] at h4
  obtain ⟨x, hx, h5⟩ := interior_subset h4
  have h6 : x = chances E r := by
    rw [← leansBy_of_matrix E hr.trace_one, ← h5, Worlds.leansBy_leaning (h0.1 x hx).add_up]
  rw [← h6]
  exact hx

end HalfATrade
