import TradingPlaces.Proof.JustQuantumBackToConesA

/-!
# From sheets back to cones, second part: the map of pairs as a map of sheets (part 2)

**What is proved.** `FromCones.still_on_sheets`: in the coordinates from the rules of a list, half
a trade with this list is a map of sheets after which the one is still a thing when the other has
answered yes or no to a question. No rule that is not below nought on the body goes below nought
for it.

**The way, in plain words.** In these coordinates the rule of yes to a question is twice a rule of
the list. The rule of no is twice the sum of the others of the basis. So both are sums of rules of
the list, and what holds for each of these holds for their sums. That is why it does no harm that
`CoreOfLists` does not ask for the rule of no.
-/

namespace HalfATrade
namespace FromCones

open World_
open scoped TensorProduct

variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The sheet of a pair in the coordinates `l`. -/
noncomputable def pairSheet (l : W ≃ₗ[ℝ] (Option Q → ℝ)) : W ⊗[ℝ] W ≃ₗ[ℝ] Sheet Q :=
  (TensorProduct.congr l l).trans (toSheet Q)

theorem pairSheet_tmul (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (x y : W) :
    pairSheet l (x ⊗ₜ y) = pair (l x) (l y) := by
  rw [pairSheet, LinearEquiv.trans_apply, TensorProduct.congr_tmul, toSheet_tmul]

theorem pairSheet_comm (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (w : W ⊗[ℝ] W) :
    pairSheet l (TensorProduct.comm ℝ W W w) = turn (pairSheet l w) := by
  have h : (pairSheet l).toLinearMap ∘ₗ (TensorProduct.comm ℝ W W).toLinearMap =
      turn ∘ₗ (pairSheet l).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    simp [pairSheet_tmul, turn_pair]
  exact LinearMap.congr_fun h w

/-- What two rules give for a pair, told by the sheet of the pair. -/
theorem pairing_pairSheet (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (e f : Option Q → ℝ) (w : W ⊗[ℝ] W) :
    JustQuantum.pairing (rule e ∘ₗ l.toLinearMap) (rule f ∘ₗ l.toLinearMap) w =
      ofSheet (pairSheet l w) e f := by
  have h : JustQuantum.pairing (rule e ∘ₗ l.toLinearMap) (rule f ∘ₗ l.toLinearMap) =
      ofSheetMap e f ∘ₗ (pairSheet l).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    simp [pairSheet_tmul, ofSheetMap, ofSheet_pair, JustQuantum.pairing, rule_apply]
  exact LinearMap.congr_fun h w

/-- A map of pairs as a map of sheets, in the coordinates `l`. -/
noncomputable def onSheets (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (T : W ⊗[ℝ] W →ₗ[ℝ] W ⊗[ℝ] W) :
    Sheet Q →ₗ[ℝ] Sheet Q :=
  (pairSheet l).toLinearMap ∘ₗ T ∘ₗ (pairSheet l).symm.toLinearMap

theorem onSheets_pairSheet (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (T : W ⊗[ℝ] W →ₗ[ℝ] W ⊗[ℝ] W)
    (w : W ⊗[ℝ] W) : onSheets l T (pairSheet l w) = pairSheet l (T w) := by
  simp [onSheets]

theorem pairSheet_rows (l : W ≃ₗ[ℝ] (Option Q → ℝ)) (X Y : Q → ℝ) :
    pairSheet l (l.symm (row X) ⊗ₜ l.symm (row Y)) = fun i j => row X i * row Y j := by
  rw [pairSheet_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

omit [DecidableEq Q] [Fintype Q] in
/-- What a rule and a multiple of a sum of rules give is not below nought, if this is so for each
rule of the sum and the multiple is not below nought. -/
theorem pairing_sum {ι : Type} (e : W →ₗ[ℝ] ℝ) (f : ι → W →ₗ[ℝ] ℝ) (s : Finset ι) {c : ℝ}
    (hc : 0 ≤ c) (w : W ⊗[ℝ] W) (h : ∀ i, 0 ≤ JustQuantum.pairing e (f i) w) :
    0 ≤ JustQuantum.pairing e (c • ∑ i ∈ s, f i) w := by
  have h1 : JustQuantum.pairing e (c • ∑ i ∈ s, f i) =
      c • ∑ i ∈ s, JustQuantum.pairing e (f i) := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [JustQuantum.pairing, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, LinearMap.smul_apply, LinearMap.sum_apply]
  exact mul_nonneg hc (Finset.sum_nonneg fun i _ => h i)

/-! ## What half a trade asks of the map of sheets -/

section Conditions

variable {l : W ≃ₗ[ℝ] (Option Q → ℝ)} {C : Set W} {F : Set (W →ₗ[ℝ] ℝ)}
variable {T : W ⊗[ℝ] W →ₗ[ℝ] W ⊗[ℝ] W} {b : Option Q → W →ₗ[ℝ] ℝ}

omit [DecidableEq Q] in
/-- In the coordinates from rules that are not below nought no entry is above the first. -/
theorem fits_of_rules (hb : ∀ i, ∀ x ∈ C, 0 ≤ b i x) (h1 : ∀ x, l x none = ∑ i, b i x)
    (h2 : ∀ x q, l x (some q) = 2 * b (some q) x - ∑ i, b i x) : Fits l C := by
  intro x hx q
  have h3 : b (some q) x ≤ ∑ i, b i x :=
    Finset.single_le_sum (f := fun i => b i x) (fun i _ => hb i x hx) (Finset.mem_univ _)
  have h4 := hb (some q) x hx
  rw [h1, h2, abs_le]
  constructor <;> linarith

/-- The rules of yes and of no are twice a sum of rules of the list, in such coordinates. -/
theorem answer_rule (h1 : ∀ x, l x none = ∑ i, b i x)
    (h2 : ∀ x q, l x (some q) = 2 * b (some q) x - ∑ i, b i x) (q : Q) {β : ℝ}
    (hβ : β = 1 ∨ β = -1) : ∃ s : Finset (Option Q),
      rule (twiceTheChance q β) ∘ₗ l.toLinearMap = (2 : ℝ) • ∑ i ∈ s, b i := by
  rcases hβ with rfl | rfl
  · refine ⟨{some q}, LinearMap.ext fun x => ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twiceTheChance_row, h1, h2]
    simp
  · refine ⟨Finset.univ.erase (some q), LinearMap.ext fun x => ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twiceTheChance_row, h1, h2,
      LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      ← Finset.add_sum_erase _ (fun i => b i x) (Finset.mem_univ (some q))]
    ring

variable [TopologicalSpace W]

theorem still_on_sheets [Nonempty Q] (hC : JustQuantum.IsProperCone C)
    (hT : JustQuantum.HalfTradeWithList C F T) (hb : ∀ i, b i ∈ F)
    (h1 : ∀ x, l x none = ∑ i, b i x) (h2 : ∀ x q, l x (some q) = 2 * b (some q) x - ∑ i, b i x)
    (hne : (body l C).Nonempty) : ∀ X ∈ body l C, ∀ Y ∈ body l C, ∀ e : Option Q → ℝ,
      (∀ Z ∈ body l C, 0 ≤ ofRow e (row Z)) → ∀ q, ∀ β : ℝ, β = 1 ∨ β = -1 →
        0 ≤ ofSheet (onSheets l T (fun i j => row X i * row Y j)) e (twiceTheChance q β) := by
  intro X hX Y hY e he q β hβ
  have hP : Fits l C := fits_of_rules (fun i => hT.rules _ (hb i)) h1 h2
  have he' : ∀ z ∈ C, 0 ≤ (rule e ∘ₗ l.toLinearMap) z := by
    intro z hz
    obtain ⟨c, hc, Z, hZ, e'⟩ := (mem_iff hC hP hne z).mp hz
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e', map_smul]
    exact mul_nonneg hc (he Z hZ)
  obtain ⟨s, hs⟩ := answer_rule h1 h2 q hβ
  rw [← pairSheet_rows l X Y, onSheets_pairSheet, ← pairing_pairSheet l, hs]
  refine pairing_sum (rule e ∘ₗ l.toLinearMap) b s zero_le_two _ fun i => ?_
  exact hT.still _ hX _ hY _ he' _ (hb i)

end Conditions

end FromCones
end HalfATrade
