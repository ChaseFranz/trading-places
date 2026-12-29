import TradingPlaces.Proof.FourDemandsGathered
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Four demands are enough: off the rim everything comes about just so (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Claim T says that what can come about for `n` things comes *as near as one likes* to each way of
`n` quantum things. But for the rim nothing has to be left to nearness.

What is proved here, in plain words:

* `off_the_rim`: take a full and finite list of questions, one at least, and any convex set of rows
  for `n` things that fills, with its rim, just the ways of `n` quantum things. Then it holds the
  table of each matrix with the trace one that is above nought (positive definite: no eigenvalue is
  nought).
* `off_the_rim_comes_about`: so, **given claim O of part 4**, if a kind of thing meets the
  four demands, then each way of `n` quantum things with a matrix above nought comes about exactly,
  by steps, by tosses and by asking some of the things.

The way: a convex set in a space of finite dimension has the same inner points as the same set with
its rim (`mem_of_nhds_closure`). A matrix above nought stays above nought if it is changed a little
(`above_nearby`), so it is an inner point among the Hermitian matrices with the trace one.
-/

namespace HalfATrade

open Gather AnyNumber Matrix Levels Topology
open scoped ComplexOrder

namespace Gather

/-! ## Inner points of a convex set -/

/-- If a convex set in a real space of finite dimension, taken with its rim, holds all points near
`x`, then the set itself holds `x`. -/
theorem mem_of_nhds_closure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} (hs : Convex ℝ s) {x : V} (hx : closure s ∈ 𝓝 x) :
    x ∈ s := by
  have h1 : x ∈ interior (closure s) := mem_interior_iff_mem_nhds.mpr hx
  have h2 : closure s ⊆ (affineSpan ℝ s : Set V) :=
    closure_minimal (subset_affineSpan ℝ s) (AffineSubspace.isClosed_of_finiteDimensional _)
  have h3 : affineSpan ℝ s = ⊤ := by
    refine top_unique ?_
    rw [← isOpen_interior.affineSpan_eq_top ⟨x, h1⟩]
    exact affineSpan_le.mpr (interior_subset.trans h2)
  have h4 := hs.interior_closure_eq_interior_of_nonempty_interior
    ((hs.interior_nonempty_iff_affineSpan_eq_top).mpr h3)
  rw [h4] at h1
  exact interior_subset h1

/-! ## Matrices near one that is above nought -/

section Near

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The Hermitian matrices with the trace nought, as a real space. -/
def traceNought (m : Type*) [Fintype m] [DecidableEq m] : Submodule ℝ (Matrix m m ℂ) where
  carrier := {h | h.IsHermitian ∧ h.trace = 0}
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩
  add_mem' h h' := ⟨h.1.add h'.1, by rw [Matrix.trace_add, h.2, h'.2, add_zero]⟩
  smul_mem' c X (h : X.IsHermitian ∧ X.trace = 0) := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.1.eq, star_trivial]
    · rw [Matrix.trace_smul, h.2, smul_zero]

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- **Near a matrix above nought** there are only matrices that are not below nought: this holds
for a small change by a Hermitian matrix with the trace nought. -/
theorem above_nearby [Nonempty m] {R : Matrix m m ℂ} (hR : R.PosDef) :
    {h : traceNought m | (R + (h : Matrix m m ℂ)).PosSemidef} ∈ 𝓝 (0 : traceNought m) := by
  have h1 : IsStrictlyPositive R := hR.isStrictlyPositive
  obtain ⟨r, hr, h2⟩ : ∃ r > 0, algebraMap ℝ (Matrix m m ℂ) r ≤ R :=
    (CFC.exists_pos_algebraMap_le_iff R hR.isHermitian.isSelfAdjoint).2
      fun x hx => h1.spectrum_pos hx
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : traceNought m) hr) fun h hh => ?_
  have h3 : ‖(h : Matrix m m ℂ)‖ < r := by
    rw [mem_ball_zero_iff] at hh
    exact hh
  have h4 := IsSelfAdjoint.neg_algebraMap_norm_le_self (h : Matrix m m ℂ) h.2.1.isSelfAdjoint
  have h5 : algebraMap ℝ (Matrix m m ℂ) ‖(h : Matrix m m ℂ)‖ ≤ algebraMap ℝ (Matrix m m ℂ) r :=
    algebraMap_mono _ h3.le
  have h6 : 0 ≤ R + (h : Matrix m m ℂ) := by
    calc (0 : Matrix m m ℂ) = algebraMap ℝ (Matrix m m ℂ) r - algebraMap ℝ (Matrix m m ℂ) r :=
          (sub_self _).symm
      _ ≤ R - algebraMap ℝ (Matrix m m ℂ) ‖(h : Matrix m m ℂ)‖ := sub_le_sub h2 h5
      _ = R + -algebraMap ℝ (Matrix m m ℂ) ‖(h : Matrix m m ℂ)‖ := sub_eq_add_neg _ _
      _ ≤ R + (h : Matrix m m ℂ) := by gcongr
  exact Matrix.nonneg_iff_posSemidef.mp h6

end Near

end Gather

/-! ## Convex sets of rows -/

section Rows

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

open scoped Matrix.Norms.L2Operator in
/-- **Off the rim nothing is missing.** Conditions: a full and finite list of questions, one at
least; `W` is a convex set of rows for `n` things, and with its rim it is just the set of the ways
of `n` quantum things that are asked these questions; and `R` is a Hermitian matrix with the trace
one all of whose eigenvalues are above nought. Then the table of `R` is in `W` itself. -/
theorem off_the_rim [Fintype Q] [Nonempty Q] (hE : FullList E) {W : Set (Row Q n)} (hW : Convex ℝ W)
    (hcl : closure W = quantumRows E n) {R : Mat N n} (hR : R.PosDef) (h1 : R.trace = 1) :
    tableOfRow E R ∈ W := by
  have hne : Nonempty (Fin n → Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨G, hGc, hGh, hG⟩ := exists_read_row hE n
  have hadd : ∀ X Y : Mat N n, tableOfRow E (X + Y) = tableOfRow E X + tableOfRow E Y := by
    intro X Y
    funext y a
    exact tableOfRow_add E X Y y a
  have hsmul : ∀ (c : ℝ) (X : Mat N n), tableOfRow E (c • X) = c • tableOfRow E X := fun c X => by
    funext y a
    exact tableOfRow_smul E c X y a
  -- the matrices that are off `R` by a little and whose table is in `W`
  let s : Set (traceNought (Fin n → Fin N)) := {h | tableOfRow E (R + (h : Mat N n)) ∈ W}
  have hs : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    have e : R + ((a • x + b • y : traceNought (Fin n → Fin N)) : Mat N n) =
        a • (R + (x : Mat N n)) + b • (R + (y : Mat N n)) := by
      have e1 : R = a • R + b • R := by rw [← add_smul, hab, one_smul]
      calc R + ((a • x + b • y : traceNought (Fin n → Fin N)) : Mat N n)
          = (a • R + b • R) + (a • (x : Mat N n) + b • (y : Mat N n)) := by rw [← e1]; rfl
        _ = _ := by rw [smul_add, smul_add]; abel
    change tableOfRow E _ ∈ W
    rw [e, hadd, hsmul, hsmul]
    exact hW hx hy ha hb hab
  -- the way back from a row to its matrix, as far as it is off `R`
  let c : ℝ := (Fintype.card (Fin n → Fin N) : ℝ)⁻¹
  have hc : (c : ℂ) * (Fintype.card (Fin n → Fin N) : ℂ) = 1 := by
    have h2 : (Fintype.card (Fin n → Fin N) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    push_cast [c]
    exact inv_mul_cancel₀ h2
  have hoff : ∀ w, (G w - R - ((G w - R).trace.re * c) • (1 : Mat N n)).IsHermitian ∧
      (G w - R - ((G w - R).trace.re * c) • (1 : Mat N n)).trace = 0 := by
    intro w
    have h2 : (G w - R).IsHermitian := (hGh w).sub hR.isHermitian
    refine ⟨h2.sub ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul,
        Complex.ofReal_mul, mul_assoc, hc, mul_one, trace_ofReal h2, sub_self]
  let back : Row Q n → traceNought (Fin n → Fin N) := fun w => ⟨_, hoff w⟩
  have hback : Continuous back := by
    refine Continuous.subtype_mk ?_ _
    have h2 : Continuous fun w => (G w - R).trace.re :=
      Complex.continuous_re.comp ((hGc.sub continuous_const).matrix_trace)
    exact (hGc.sub continuous_const).sub ((h2.mul continuous_const).smul continuous_const)
  have hread : ∀ h : traceNought (Fin n → Fin N), (R + (h : Mat N n)).IsHermitian →
      back (tableOfRow E (R + (h : Mat N n))) = h := by
    intro h hh
    refine Subtype.ext ?_
    change G _ - R - ((G _ - R).trace.re * c) • (1 : Mat N n) = h
    rw [hG _ hh, add_sub_cancel_left, h.2.2, Complex.zero_re, zero_mul, zero_smul, sub_zero]
  have hback' : back '' W ⊆ s := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 : w ∈ quantumRows E n := by
      rw [← hcl]
      exact subset_closure hw
    obtain ⟨R', hR', rfl⟩ := h2
    have h3 : (R' - R).IsHermitian ∧ (R' - R).trace = 0 :=
      ⟨hR'.not_below.isHermitian.sub hR.isHermitian, by
        rw [Matrix.trace_sub, hR'.trace_one, h1, sub_self]⟩
    have h4 : R + (R' - R) = R' := add_sub_cancel R R'
    have h5 := hread ⟨R' - R, h3⟩ (by
      change (R + (R' - R)).IsHermitian
      rw [h4]
      exact hR'.not_below.isHermitian)
    change back (tableOfRow E (R + (R' - R))) = _ at h5
    rw [h4] at h5
    change tableOfRow E (R + (back (tableOfRow E R') : Mat N n)) ∈ W
    rw [h5]
    change tableOfRow E (R + (R' - R)) ∈ W
    rwa [h4]
  -- all that is near is in the closure
  have hnear : closure s ∈ 𝓝 (0 : traceNought (Fin n → Fin N)) := by
    refine Filter.mem_of_superset (above_nearby hR) fun h hh => ?_
    have h2 : tableOfRow E (R + (h : Mat N n)) ∈ closure W := by
      rw [hcl]
      exact ⟨_, ⟨hh, by rw [Matrix.trace_add, h1, h.2.2, add_zero]⟩, rfl⟩
    have h3 := image_closure_subset_closure_image hback (Set.mem_image_of_mem back h2)
    rw [hread h hh.isHermitian] at h3
    exact closure_mono hback' h3
  have h0 : (0 : traceNought (Fin n → Fin N)) ∈ s := mem_of_nhds_closure hs hnear
  change tableOfRow E (R + 0) ∈ W at h0
  rwa [add_zero] at h0

end Rows

/-- **Off the rim everything comes about just so, if claim O of part 4 holds.** Given is
claim O (`TheListIsEnough`). Take any kind of thing with a finite list of questions, one at least,
that meets the four demands. Then there are a number `N` of levels, two or more, and a full list of
questions such that each way of one thing is a way of a quantum thing, a step does what half the
trade does, each row that comes about for `n` things is a way of `n` quantum things, and for each
Hermitian matrix with the trace one all of whose eigenvalues are above nought its table comes about
exactly. -/
theorem off_the_rim_comes_about (h : TheListIsEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
        ∀ n, (∀ w : Row Q n, ComesAbout K n w → w ∈ quantumRows E n) ∧
          ∀ R : Mat N n, R.PosDef → R.trace = 1 → ComesAbout K n (tableOfRow E R) := by
  intro Q _ _ K hK
  obtain ⟨N, hN, E, hE, h1, h2⟩ := everything_comes_about_of h Q K hK
  refine ⟨N, hN, E, hE, h1, fun n => ⟨fun w hw => ?_, fun R hR hR1 => ?_⟩⟩
  · rw [← h2 n]
    exact subset_closure hw
  · exact off_the_rim hE (convex_comesAbout K n) (h2 n) hR hR1

end HalfATrade
