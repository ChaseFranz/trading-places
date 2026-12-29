import TradingPlaces.Proof.JustQuantumFromConesB

/-!
# From sheets back to cones, first part: a proper cone gives a body of leanings (part 2)

**What is proved.**

* `FromCones.exists_basis`, `FromCones.exists_coordinates`: if the rules of a list tell all, some
  of them are a basis of the rules. The sum of these comes first and then, for each of them but
  one, twice this rule less the sum. This gives a linear bijection onto rows.
* `FromCones.body_convex`, `FromCones.body_compact`, `FromCones.body_inner`,
  `FromCones.body_bound`: let there be a question, and let no entry of a member of a proper cone
  be above the first entry. Then the leanings whose rows belong to the cone are a convex and
  compact body with inner points, and no leaning is above one.
* `FromCones.mem_iff`: the cone is the cone over this body.

**The way, in plain words.** Where the first entry is nought all entries are, and the member of
the cone is nought. Any other member is a multiple of a row. The body is closed because the cone
is, and it lies in a box. At an inner point of the cone the first entry is above nought: else the
point were nought, and with some vector its opposite would be in the cone, too.
-/

namespace HalfATrade
namespace FromCones

open World_
open scoped TensorProduct

/-! ## Questions from a list of rules -/

section Coordinates

variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- If the rules of a list tell all, a basis of the rules can be taken from the list. -/
theorem exists_basis {F : Set (W →ₗ[ℝ] ℝ)} (hF : Submodule.span ℝ F = ⊤)
    (h2 : 2 ≤ Module.finrank ℝ W) :
    ∃ m : ℕ, ∃ b : Module.Basis (Option (Fin (m + 1))) ℝ (W →ₗ[ℝ] ℝ), ∀ i, b i ∈ F := by
  let b := Module.Basis.ofSpan hF.ge
  have := FiniteDimensional.fintypeBasisIndex b
  have h1 := Module.finrank_eq_card_basis b
  change Module.finrank ℝ (Module.Dual ℝ W) = _ at h1
  rw [Subspace.dual_finrank_eq] at h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
  refine ⟨m, b.reindex (Fintype.equivOfCardEq ?_), fun i => ?_⟩
  · rw [← h1, hm, Fintype.card_option, Fintype.card_fin]
    omega
  · rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hF.ge ⟨_, rfl⟩

variable {Q : Type} [Fintype Q]

/-- Coordinates from a basis of the rules: the sum of all of them comes first, and then for each
question twice its rule less this sum. -/
theorem exists_coordinates (b : Module.Basis (Option Q) ℝ (W →ₗ[ℝ] ℝ)) :
    ∃ l : W ≃ₗ[ℝ] (Option Q → ℝ), (∀ x, l x none = ∑ i, b i x) ∧
      ∀ x q, l x (some q) = 2 * b (some q) x - ∑ i, b i x := by
  let l : W →ₗ[ℝ] (Option Q → ℝ) := LinearMap.pi fun i => i.elim (∑ i, b i) fun q =>
    (2 : ℝ) • b (some q) - ∑ i, b i
  have h1 : ∀ x, l x none = ∑ i, b i x := fun x => by simp [l]
  have h2 : ∀ x q, l x (some q) = 2 * b (some q) x - ∑ i, b i x := fun x q => by simp [l]
  have hinj : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h3 : ∑ i, b i x = 0 := by rw [← h1, hx]; rfl
    have h4 : ∀ q, b (some q) x = 0 := by
      intro q
      have h5 := h2 x q
      rw [hx, h3, Pi.zero_apply] at h5
      linarith
    have h6 : ∀ i, b i x = 0 := by
      rintro (_ | q)
      · rw [Fintype.sum_option] at h3
        simpa [h4] using h3
      · exact h4 q
    refine (Module.forall_dual_apply_eq_zero_iff ℝ x).mp fun f => ?_
    rw [LinearMap.congr_fun (b.sum_repr f).symm x]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, h6, smul_zero, Finset.sum_const_zero]
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (Option Q → ℝ) := by
    rw [← Subspace.dual_finrank_eq (K := ℝ) (V := W), Module.finrank_fintype_fun_eq_card]
    exact Module.finrank_eq_card_basis b
  exact ⟨LinearMap.linearEquivOfInjective l hinj hdim, h1, h2⟩

end Coordinates

/-! ## The body of a cone -/

section Body

variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable {Q : Type}

/-- The leanings whose rows belong to members of the cone, in the coordinates `l`. -/
def body (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (C : Set W) : Set (Q → ℝ) := {X | l.symm (row X) ∈ C}

/-- In the coordinates `l` no entry of a member of `C` is above the first entry. -/
def Fits (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (C : Set W) : Prop :=
  ∀ x ∈ C, ∀ q, |l x (some q)| ≤ l x none

variable {l : W ≃ₗ[ℝ] (Option Q → ℝ)} {C : Set W}

theorem body_bound (hP : Fits l C) : ∀ X ∈ body l C, ∀ q, |X q| ≤ 1 := by
  intro X hX q
  have h := hP _ hX q
  rwa [LinearEquiv.apply_symm_apply] at h

theorem Fits.first_not_below [Nonempty Q] (hP : Fits l C) {x : W} (hx : x ∈ C) : 0 ≤ l x none :=
  (abs_nonneg _).trans (hP x hx (Classical.arbitrary Q))

theorem Fits.eq_zero (hP : Fits l C) {x : W} (hx : x ∈ C) (h : l x none = 0) : x = 0 := by
  rw [← LinearEquiv.map_eq_zero_iff l]
  funext i
  cases i with
  | none => exact h
  | some q =>
    have h1 := hP x hx q
    rw [h] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))

variable [TopologicalSpace W]

/-- A member of the cone whose first entry is not nought is a multiple of the row of a member of
the body. -/
theorem in_body (hC : JustQuantum.IsProperCone C) {x : W} (hx : x ∈ C) (h : 0 < l x none) :
    (fun q => (l x none)⁻¹ * l x (some q)) ∈ body l C ∧
      l x = l x none • row fun q => (l x none)⁻¹ * l x (some q) := by
  have h1 : l x = l x none • row fun q => (l x none)⁻¹ * l x (some q) := by
    funext i
    cases i with
    | none => simp [row]
    | some q => simp [row, mul_inv_cancel_left₀ h.ne']
  refine ⟨?_, h1⟩
  have h2 : row (fun q => (l x none)⁻¹ * l x (some q)) = (l x none)⁻¹ • l x := by
    conv_rhs => rw [h1, smul_smul]
    rw [show (l x none • row fun q => (l x none)⁻¹ * l x (some q)) none = l x none by simp [row],
      inv_mul_cancel₀ h.ne', one_smul]
  change l.symm (row _) ∈ C
  rw [h2, map_smul, LinearEquiv.symm_apply_apply]
  exact hC.smul _ (inv_nonneg.mpr h.le) x hx

theorem cone_zero (hC : JustQuantum.IsProperCone C) : (0 : W) ∈ C := by
  obtain ⟨u, hu⟩ := hC.inner
  have h := hC.smul 0 le_rfl u (interior_subset hu)
  rwa [zero_smul] at h

/-- The cone is the cone over its body. -/
theorem mem_iff [Nonempty Q] (hC : JustQuantum.IsProperCone C) (hP : Fits l C)
    (hne : (body l C).Nonempty) (x : W) : x ∈ C ↔ l x ∈ cone (body l C) := by
  constructor
  · intro hx
    rcases (hP.first_not_below hx).eq_or_lt with h | h
    · obtain ⟨X, hX⟩ := hne
      exact ⟨0, le_rfl, X, hX, by rw [hP.eq_zero hx h.symm, map_zero, zero_smul]⟩
    · obtain ⟨h1, h2⟩ := in_body hC hx h
      exact ⟨l x none, h.le, _, h1, h2⟩
  · rintro ⟨c, hc, X, hX, e⟩
    have h1 : x = c • l.symm (row X) := by
      rw [← map_smul, ← e, LinearEquiv.symm_apply_apply]
    rw [h1]
    exact hC.smul c hc _ hX

theorem body_convex (hC : JustQuantum.IsProperCone C) : Convex ℝ (body l C) := by
  intro X hX Y hY a b ha hb hab
  have h : row (a • X + b • Y) = a • row X + b • row Y := by
    funext i
    cases i with
    | none => simp [row, hab]
    | some q => simp [row]
  change l.symm (row _) ∈ C
  rw [h, map_add, map_smul, map_smul]
  exact hC.add _ (hC.smul a ha _ hX) _ (hC.smul b hb _ hY)

variable [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [Fintype Q]

theorem continuous_back (l : W ≃ₗ[ℝ] (Option Q → ℝ)) :
    Continuous fun X : Q → ℝ => l.symm (row X) :=
  l.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_row

theorem body_compact (hC : JustQuantum.IsProperCone C) (hP : Fits l C) :
    IsCompact (body l C) := by
  have h1 : IsClosed (body l C) := hC.closed.preimage (continuous_back l)
  refine (isCompact_univ_pi fun _ : Q => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    h1 fun X hX q _ => ?_
  exact abs_le.mp (body_bound hP X hX q)

omit [Fintype Q] in
/-- At an inner point of the cone the first entry is above nought. -/
theorem inner_first [Nonempty Q] (hC : JustQuantum.IsProperCone C) (hP : Fits l C) {z : W}
    (hz : z ∈ interior C) : 0 < l z none := by
  refine lt_of_le_of_ne (hP.first_not_below (interior_subset hz)) fun h => ?_
  obtain rfl : z = 0 := hP.eq_zero (interior_subset hz) h.symm
  have hC0 := mem_interior_iff_mem_nhds.mp hz
  have hv : l.symm (row 0) ≠ 0 := by
    intro h1
    have h2 := congrFun ((LinearEquiv.symm_apply_eq l).mp h1) none
    simp [row] at h2
  have h1 : ∀ᶠ t : ℝ in nhds 0, t • l.symm (row 0) ∈ C :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually hC0
  have h2 : ∀ᶠ t : ℝ in nhds 0, -(t • l.symm (row 0)) ∈ C :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually hC0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  obtain ⟨h3, h4⟩ := hball (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  rcases smul_eq_zero.mp (hC.pointed _ h3 h4) with h5 | h5
  · linarith
  · exact hv h5

theorem body_inner [Nonempty Q] (hC : JustQuantum.IsProperCone C) (hP : Fits l C) :
    (interior (body l C)).Nonempty := by
  obtain ⟨z, hz⟩ := hC.inner
  have h0 := inner_first hC hP hz
  obtain ⟨-, h1⟩ := in_body hC (interior_subset hz) h0
  refine ⟨fun q => (l z none)⁻¹ * l z (some q), mem_interior_iff_mem_nhds.mpr ?_⟩
  have h2 : l z none • l.symm (row fun q => (l z none)⁻¹ * l z (some q)) = z := by
    rw [← map_smul, ← h1, LinearEquiv.symm_apply_apply]
  have hc : Continuous fun X : Q → ℝ => l z none • l.symm (row X) :=
    continuous_const.smul (continuous_back l)
  have h3 := hc.continuousAt.preimage_mem_nhds (x := fun q => (l z none)⁻¹ * l z (some q))
    (t := C) (by
      rw [h2]
      exact mem_interior_iff_mem_nhds.mp hz)
  filter_upwards [h3] with X hX
  have h4 := hC.smul (l z none)⁻¹ (inv_nonneg.mpr h0.le) (l z none • l.symm (row X)) hX
  rwa [smul_smul, inv_mul_cancel₀ h0.ne', one_smul] at h4

end Body

end FromCones
end HalfATrade
