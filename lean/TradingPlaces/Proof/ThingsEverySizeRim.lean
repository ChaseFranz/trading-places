import TradingPlaces.Proof.ThingsEverySizeVectors

/-!
# Things of every size: the rim is there already (part 3, beside claim M)

**What is proved here.** For quantum things with any number of levels, asked any list of
questions, the ways of one thing and the ways of two are closed sets without far ends
(`EverySize.isCompact_one`, `EverySize.isCompact_two`). So counting the rim in changes nothing
(`EverySize.closure_one`, `EverySize.closure_two`).

**The way, in plain words.** No entry of a density matrix has a size above one, and what is not
below nought and has the trace one stays so on the rim.
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q n : Type*} [Fintype n] [DecidableEq n]

/-- No entry of a density matrix has a size above one. -/
theorem density_entry {r : Matrix n n ℂ} (hr : Density r) (i j : n) : ‖r i j‖ ≤ 1 := by
  obtain ⟨D, hD⟩ := sum_of_vectors hr.not_below
  have h1 : ∀ i j, r i j = ∑ s, D s i * star (D s j) := by
    intro i j
    rw [hD, Matrix.sum_apply]
    rfl
  have h2 : ∀ i, ∑ s, ‖D s i‖ ^ 2 ≤ 1 := by
    intro i
    have h3 : (∑ s, ‖D s i‖ ^ 2 : ℝ) = (r i i).re := by
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h4 : ∑ i, (r i i).re = 1 := by
      have h5 := congrArg Complex.re hr.trace_one
      rwa [Matrix.trace, Complex.re_sum, Complex.one_re] at h5
    rw [h3, ← h4]
    refine Finset.single_le_sum (f := fun i => (r i i).re) (fun i _ => ?_) (Finset.mem_univ i)
    exact (Complex.nonneg_iff.mp hr.not_below.diag_nonneg).1
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  have h3 : ∀ s, ‖D s i * star (D s j)‖ ≤ (‖D s i‖ ^ 2 + ‖D s j‖ ^ 2) / 2 := by
    intro s
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖D s i‖ - ‖D s j‖)]
  refine (Finset.sum_le_sum fun s _ => h3 s).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [h2 i, h2 j]

/-- The density matrices are a closed set without far ends. -/
theorem isCompact_density : IsCompact {r : Matrix n n ℂ | Density r} := by
  have hb : IsCompact (Set.pi Set.univ fun _ : n => Set.pi Set.univ fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hb.of_isClosed_subset ?_ ?_
  · have h : {r : Matrix n n ℂ | Density r} =
        {r : Matrix n n ℂ | r.PosSemidef} ∩ {r : Matrix n n ℂ | r.trace = 1} := by
      ext r
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [h]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_eq (continuous_id.matrix_trace) continuous_const)
  · intro r hr i _ j _
    rw [mem_closedBall_zero_iff]
    exact density_entry hr i j

theorem continuous_chances (E : Q → Matrix n n ℂ) : Continuous (chances E) := by
  refine continuous_pi fun q => continuous_pi fun a => ?_
  exact Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)

theorem continuous_table (E : Q → Matrix n n ℂ) : Continuous (table E) := by
  refine continuous_pi fun p => continuous_pi fun a => continuous_pi fun q => continuous_pi fun b =>
    ?_
  exact Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)

theorem isCompact_one (E : Q → Matrix n n ℂ) : IsCompact (quantum E).one :=
  isCompact_density.image (continuous_chances E)

theorem isCompact_two (E : Q → Matrix n n ℂ) : IsCompact (quantum E).two :=
  isCompact_density.image (continuous_table E)

/-- For quantum things the rim is counted in from the start. -/
theorem closure_one (E : Q → Matrix n n ℂ) : closure (quantum E).one = (quantum E).one :=
  (isCompact_one E).isClosed.closure_eq

theorem closure_two (E : Q → Matrix n n ℂ) : closure (quantum E).two = (quantum E).two :=
  (isCompact_two E).isClosed.closure_eq

end EverySize
end HalfATrade
