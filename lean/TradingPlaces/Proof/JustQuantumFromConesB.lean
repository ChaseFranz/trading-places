import TradingPlaces.Proof.JustQuantumFromConesA

/-!
# From cones to sheets, second part: sheets are pairs (part 2)

**What is proved.** `FromCones.half_trade`: what `CoreOfSheets` asks of a linear map of sheets
says of the same map of pairs that it is half a trade with a list of rules, in the sense of
`JustQuantumJoint.lean`, for the cone over the body and the rules of the list of questions.

**The way, in plain words.** `x` for the one and `y` for the other give the sheet `x i * y j`.
Each sheet is a sum of such ones, and this gives a linear bijection of the pairs of rows onto the
sheets. A map of sheets is carried over by it. The members of the cone are multiples of rows, and
the multiples come out of a linear map. Each rule on rows has a row of numbers that belongs to it,
so the rules of the one joint are the rules of the other.
-/

namespace HalfATrade
namespace FromCones

open World_
open scoped TensorProduct

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-! ## Sheets are pairs -/

/-- The sheet of a pair: `x` for the one and `y` for the other give the sheet `x i * y j`. Each
sheet is made of such ones, in one way. -/
noncomputable def toSheet (Q : Type*) [Fintype Q] [DecidableEq Q] :
    (Option Q → ℝ) ⊗[ℝ] (Option Q → ℝ) ≃ₗ[ℝ] Sheet Q :=
  (TensorProduct.piScalarRight ℝ ℝ (Option Q → ℝ) (Option Q)).trans
    (LinearEquiv.ofInvolutive turn fun _ => rfl)

theorem toSheet_tmul (x y : Option Q → ℝ) : toSheet Q (x ⊗ₜ y) = pair x y := by
  have h : TensorProduct.piScalarRight ℝ ℝ (Option Q → ℝ) (Option Q) (x ⊗ₜ y) =
      fun j => y j • x := by
    simp
  funext i j
  change turn (TensorProduct.piScalarRight ℝ ℝ (Option Q → ℝ) (Option Q) (x ⊗ₜ y)) i j = _
  rw [h]
  exact mul_comm _ _

/-- A map of sheets as a map of pairs. -/
noncomputable def onPairs (T : Sheet Q →ₗ[ℝ] Sheet Q) :
    (Option Q → ℝ) ⊗[ℝ] (Option Q → ℝ) →ₗ[ℝ] (Option Q → ℝ) ⊗[ℝ] (Option Q → ℝ) :=
  (toSheet Q).symm.toLinearMap ∘ₗ T ∘ₗ (toSheet Q).toLinearMap

theorem toSheet_onPairs (T : Sheet Q →ₗ[ℝ] Sheet Q) (w : (Option Q → ℝ) ⊗[ℝ] (Option Q → ℝ)) :
    toSheet Q (onPairs T w) = T (toSheet Q w) := by
  simp [onPairs]

theorem toSheet_comm (w : (Option Q → ℝ) ⊗[ℝ] (Option Q → ℝ)) :
    toSheet Q (TensorProduct.comm ℝ _ _ w) = turn (toSheet Q w) := by
  have h : (toSheet Q).toLinearMap ∘ₗ (TensorProduct.comm ℝ _ _).toLinearMap =
      turn ∘ₗ (toSheet Q).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    simp [toSheet_tmul, turn_pair]
  exact LinearMap.congr_fun h w

/-- What two rules give for a sheet, as a linear map. -/
def ofSheetMap (e f : Option Q → ℝ) : Sheet Q →ₗ[ℝ] ℝ where
  toFun F := ofSheet F e f
  map_add' F G := ofSheet_add F G e f
  map_smul' c F := ofSheet_smul c F e f

theorem pairing_rules (e f : Option Q → ℝ) (w : (Option Q → ℝ) ⊗[ℝ] (Option Q → ℝ)) :
    JustQuantum.pairing (rule e) (rule f) w = ofSheet (toSheet Q w) e f := by
  have h : JustQuantum.pairing (rule e) (rule f) =
      ofSheetMap e f ∘ₗ (toSheet Q).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    simp [toSheet_tmul, ofSheetMap, ofSheet_pair, JustQuantum.pairing, rule_apply]
  exact LinearMap.congr_fun h w

omit [Fintype Q] [DecidableEq Q] in
theorem pair_smul (a b : ℝ) (x y : Option Q → ℝ) :
    pair (a • x) (b • y) = (a * b) • pair x y := by
  funext i j
  simp only [pair, Pi.smul_apply, smul_eq_mul]
  ring

/-- **What is asked of a map of sheets says the same of the map of pairs.** No leaning of the body
is above one. The map, done twice, trades the two; it leaves two that are alike as they are; and
after it no rule that is not below nought on the body goes below nought for the one when the other
has answered a question of the list. Then on pairs it is half a trade with the list of the
questions. -/
theorem half_trade [Nonempty Q] {S : Set (Q → ℝ)} (hb : ∀ X ∈ S, ∀ q, |X q| ≤ 1)
    {T : Sheet Q →ₗ[ℝ] Sheet Q} (h1 : ∀ F i j, T (T F) i j = F j i)
    (h2 : ∀ X ∈ S, T (fun i j => row X i * row X j) = fun i j => row X i * row X j)
    (h3 : ∀ X ∈ S, ∀ Y ∈ S, ∀ e : Option Q → ℝ, (∀ Z ∈ S, 0 ≤ ofRow e (row Z)) → ∀ q, ∀ b : ℝ,
      b = 1 ∨ b = -1 → 0 ≤ ofSheet (T (fun i j => row X i * row Y j)) e (twiceTheChance q b)) :
    JustQuantum.HalfTradeWithList (cone S) (ofList Q) (onPairs T) where
  rules := ofList_not_below hb
  tells_all := ofList_span
  twice w := by
    apply (toSheet Q).injective
    rw [toSheet_onPairs, toSheet_onPairs, toSheet_comm]
    funext i j
    exact h1 _ i j
  alike := by
    rintro _ ⟨c, hc, X, hX, rfl⟩
    apply (toSheet Q).injective
    have h : T (pair (row X) (row X)) = pair (row X) (row X) := h2 X hX
    rw [toSheet_onPairs, toSheet_tmul, pair_smul, map_smul, h]
  still := by
    rintro _ ⟨c, hc, X, hX, rfl⟩ _ ⟨d, hd, Y, hY, rfl⟩ e he _ ⟨q, b, hb', rfl⟩
    obtain ⟨e, rfl⟩ := exists_rule e
    have h : 0 ≤ ofSheet (T (pair (row X) (row Y))) e (twiceTheChance q b) :=
      h3 X hX Y hY e (fun Z hZ => he _ (row_mem hZ)) q b hb'
    rw [pairing_rules, toSheet_onPairs, toSheet_tmul, pair_smul, map_smul, ofSheet_smul]
    exact mul_nonneg (mul_nonneg hc hd) h

end FromCones
end HalfATrade
