import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Maps.Proper.Basic
import TradingPlaces.Proof.HalfATradeWorld
import TradingPlaces.Proof.JustQuantumSheets

/-!
# From cones to sheets, first part: the cone over a body, and the rules of the list (part 2)

**What is proved.**

* `FromCones.cone_proper`: if a body of leanings is convex and compact and has inner points, the
  multiples of its rows, not below nought, are a proper cone.
* `FromCones.ofList_not_below`, `FromCones.ofList_span`: twice the chance of yes and twice the
  chance of no, for each question, are rules that are not below nought on this cone, if no leaning
  of the body is above one, and together they tell all, if there is a question.

**The way, in plain words.** A row is a one and then the leanings. So the first entry of a
multiple of a row says which multiple it is. For this reason the cone has no line in it. It is
closed because the body is compact: the cone is what a closed set of couples (multiple, member of
the body) leaves if the member is forgotten. Close to the row of an inner point the first entry is
above nought, and divided by it the other entries are a member of the body still; so there are
inner points. The rule of yes and the rule of no add up to twice the first entry, and the one less
the other is twice the entry of the question. So the rules of the list tell each entry.
-/

namespace HalfATrade
namespace FromCones

open World_
open scoped TensorProduct

variable {Q : Type*}

/-! ## The cone -/

/-- The multiples, not below nought, of the rows of a body `S`. -/
def cone (S : Set (Q → ℝ)) : Set (Option Q → ℝ) :=
  {w | ∃ c : ℝ, 0 ≤ c ∧ ∃ X ∈ S, w = c • row X}

theorem row_mem {S : Set (Q → ℝ)} {X : Q → ℝ} (hX : X ∈ S) : row X ∈ cone S :=
  ⟨1, zero_le_one, X, hX, (one_smul _ _).symm⟩

/-- A member of the cone with first entry one is a row of the body. -/
theorem exists_row {S : Set (Q → ℝ)} {w : Option Q → ℝ} (h : w ∈ cone S) (h1 : w none = 1) :
    ∃ X ∈ S, w = row X := by
  obtain ⟨c, -, X, hX, rfl⟩ := h
  have : c = 1 := by simpa [row] using h1
  exact ⟨X, hX, by rw [this, one_smul]⟩

theorem cone_closed {S : Set (Q → ℝ)} (hK : IsCompact S) : IsClosed (cone S) := by
  have := isCompact_iff_compactSpace.mp hK
  have h0 : Continuous fun p : (Option Q → ℝ) × S => p.1 none :=
    (continuous_apply none).comp continuous_fst
  have h1 : IsClosed {p : (Option Q → ℝ) × S | 0 ≤ p.1 none ∧ p.1 = p.1 none • row p.2.1} :=
    (isClosed_le continuous_const h0).inter (isClosed_eq continuous_fst
      (h0.smul (continuous_row.comp (continuous_subtypeVal.comp continuous_snd))))
  convert isClosedMap_fst_of_compactSpace _ h1 using 1
  ext w
  constructor
  · rintro ⟨c, hc, X, hX, rfl⟩
    exact ⟨(c • row X, ⟨X, hX⟩), ⟨by simpa [row] using hc, by simp [row]⟩, rfl⟩
  · rintro ⟨⟨w', X, hX⟩, ⟨h0, h1⟩, rfl⟩
    exact ⟨w' none, h0, X, hX, h1⟩

theorem cone_inner {S : Set (Q → ℝ)} (hi : (interior S).Nonempty) :
    (interior (cone S)).Nonempty := by
  obtain ⟨X, hX⟩ := hi
  refine ⟨row X, mem_interior_iff_mem_nhds.mpr ?_⟩
  have h0 : Continuous fun w : Option Q → ℝ => w none := continuous_apply none
  have h1 : ContinuousAt (fun w : Option Q → ℝ => fun q => (w none)⁻¹ * w (some q)) (row X) := by
    refine continuousAt_pi.mpr fun q => ?_
    exact (h0.continuousAt.inv₀ (by simp [row])).mul (continuous_apply (some q)).continuousAt
  have h2 : (fun q => (row X none)⁻¹ * row X (some q)) = X := by
    funext q
    simp [row]
  have h3 := h1.preimage_mem_nhds (t := S) (by
    change S ∈ nhds (fun q => (row X none)⁻¹ * row X (some q))
    rw [h2]; exact mem_interior_iff_mem_nhds.mp hX)
  have h4 : {w : Option Q → ℝ | 0 < w none} ∈ nhds (row X) :=
    (isOpen_lt continuous_const h0).mem_nhds (by simp [row])
  filter_upwards [h3, h4] with w hw hw0
  refine ⟨w none, (show 0 < w none from hw0).le, _, hw, ?_⟩
  funext i
  have hne : w none ≠ 0 := (show 0 < w none from hw0).ne'
  cases i with
  | none => simp [row]
  | some q => simp [row, mul_inv_cancel_left₀ hne]

/-- **The cone over a body of leanings is a proper cone.** The body is convex and compact and has
inner points. -/
theorem cone_proper {S : Set (Q → ℝ)} (hC : Convex ℝ S) (hK : IsCompact S)
    (hi : (interior S).Nonempty) : JustQuantum.IsProperCone (cone S) where
  closed := cone_closed hK
  add := by
    rintro _ ⟨a, ha, X, hX, rfl⟩ _ ⟨b, hb, Y, hY, rfl⟩
    obtain ⟨_, ⟨Z, hZ, rfl⟩, h⟩ := add_multiples (rows_convex hC) (Set.mem_image_of_mem row hX)
      (Set.mem_image_of_mem row hY) ha hb
    exact ⟨a + b, add_nonneg ha hb, Z, hZ, h⟩
  smul := by
    rintro c hc _ ⟨a, ha, X, hX, rfl⟩
    exact ⟨c * a, mul_nonneg hc ha, X, hX, smul_smul _ _ _⟩
  pointed := by
    rintro _ ⟨a, ha, X, hX, rfl⟩ ⟨b, hb, Y, hY, h⟩
    have h1 : -a = b := by simpa [row] using congrFun h none
    have h2 : a = 0 := by linarith
    rw [h2, zero_smul]
  inner := cone_inner hi

/-! ## The rules -/

/-- What `e` gives for a row, as a linear map. -/
def rule [Fintype Q] (e : Option Q → ℝ) : (Option Q → ℝ) →ₗ[ℝ] ℝ where
  toFun := ofRow e
  map_add' x y := by simp only [ofRow, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [ofRow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rule_apply [Fintype Q] (e x : Option Q → ℝ) : rule e x = ofRow e x := rfl

/-- Each linear map of rows to numbers is what some `e` gives. -/
theorem exists_rule [Fintype Q] [DecidableEq Q] (f : (Option Q → ℝ) →ₗ[ℝ] ℝ) :
    ∃ e, f = rule e := by
  refine ⟨fun i => f (Pi.single i 1), LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_⟩
  simp [rule_apply, ofRow, Pi.single_apply]

theorem twiceTheChance_row [Fintype Q] [DecidableEq Q] (q : Q) (b : ℝ) (w : Option Q → ℝ) :
    rule (twiceTheChance q b) w = w none + b * w (some q) := by
  rw [rule_apply, ofRow, Fintype.sum_option]
  simp [twiceTheChance]

/-- The rules of the list: twice the chance of yes and of no, for each question. -/
def ofList (Q : Type*) [Fintype Q] [DecidableEq Q] : Set ((Option Q → ℝ) →ₗ[ℝ] ℝ) :=
  {f | ∃ q : Q, ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ f = rule (twiceTheChance q b)}

theorem ofList_not_below [Fintype Q] [DecidableEq Q] {S : Set (Q → ℝ)}
    (hb : ∀ X ∈ S, ∀ q, |X q| ≤ 1) : ∀ f ∈ ofList Q, ∀ z ∈ cone S, 0 ≤ f z := by
  rintro _ ⟨q, b, hb', rfl⟩ _ ⟨c, hc, X, hX, rfl⟩
  rw [map_smul, twiceTheChance_row]
  refine mul_nonneg hc ?_
  have h := abs_le.mp (hb X hX q)
  simp only [row]
  rcases hb' with rfl | rfl <;> linarith

/-- The rules of the list tell all. -/
theorem ofList_span [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    Submodule.span ℝ (ofList Q) = ⊤ := by
  have hmem : ∀ (q : Q) (b : ℝ), (b = 1 ∨ b = -1) →
      rule (twiceTheChance q b) ∈ Submodule.span ℝ (ofList Q) :=
    fun q b hb => Submodule.subset_span ⟨q, b, hb, rfl⟩
  have h0 : (LinearMap.proj none : (Option Q → ℝ) →ₗ[ℝ] ℝ) ∈ Submodule.span ℝ (ofList Q) := by
    obtain ⟨q⟩ := ‹Nonempty Q›
    have e : (LinearMap.proj none : (Option Q → ℝ) →ₗ[ℝ] ℝ) =
        (1 / 2 : ℝ) • (rule (twiceTheChance q 1) + rule (twiceTheChance q (-1))) := by
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.proj_apply, LinearMap.smul_apply, LinearMap.add_apply,
        twiceTheChance_row, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem q 1 (.inl rfl)) (hmem q _ (.inr rfl)))
  have h1 : ∀ q : Q, (LinearMap.proj (some q) : (Option Q → ℝ) →ₗ[ℝ] ℝ) ∈
      Submodule.span ℝ (ofList Q) := by
    intro q
    have e : (LinearMap.proj (some q) : (Option Q → ℝ) →ₗ[ℝ] ℝ) =
        (1 / 2 : ℝ) • (rule (twiceTheChance q 1) - rule (twiceTheChance q (-1))) := by
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.proj_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        twiceTheChance_row, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem q 1 (.inl rfl)) (hmem q _ (.inr rfl)))
  rw [eq_top_iff]
  intro f _
  obtain ⟨e, rfl⟩ := exists_rule f
  have h2 : rule e = ∑ i, e i • (LinearMap.proj i : (Option Q → ℝ) →ₗ[ℝ] ℝ) := by
    refine LinearMap.ext fun w => ?_
    simp [rule_apply, ofRow]
  rw [h2]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  cases i with
  | none => exact h0
  | some q => exact h1 q

end FromCones
end HalfATrade
