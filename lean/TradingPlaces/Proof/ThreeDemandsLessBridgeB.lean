import TradingPlaces.Proof.ThreeDemandsLessBridgeA
import TradingPlaces.Proof.JustQuantumFromCones
import TradingPlaces.Proof.HalfATradeWorld

/-!
# Three demands, asked of each alone: for one thing and two (part 5)

The weaker demands give the full ones, for a world of one thing and two. Copied in part from
`body_and_map` of part 1.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.deprecated false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace HalfATrade.Weak

open World_ FromCones
open scoped TensorProduct

variable {Q : Type*}

/-- twice the first entry: the sum rule -/
def un : Option Q → ℝ
  | none => 2
  | some _ => 0

theorem un_sum [DecidableEq Q] (q : Q) : (un : Option Q → ℝ) = twiceTheChance q 1 + twiceTheChance q (-1) := by
  funext i
  cases i with
  | none => simp [un, twiceTheChance]; norm_num
  | some p => by_cases h : p = q <;> simp [un, twiceTheChance, h]

theorem ofRow_un [Fintype Q] (w : Option Q → ℝ) : ofRow un w = 2 * w none := by
  rw [ofRow, Fintype.sum_option]; simp [un]

theorem ofSheet_un [Fintype Q] (F : Sheet Q) (e : Option Q → ℝ) : ofSheet F e un = 2 * ofRow e fun i => F i none := by
  have h : ∀ i, ∑ j, e i * un j * F i j = 2 * (e i * F i none) := by
    intro i
    rw [Fintype.sum_option]
    simp only [un, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  simp only [ofSheet, h, ofRow, Finset.mul_sum]

theorem ofSheet_un_left [Fintype Q] (F : Sheet Q) (e : Option Q → ℝ) : ofSheet F un e = 2 * ofRow e fun j => F none j := by
  simp only [ofSheet]
  rw [Fintype.sum_option]
  simp only [un, zero_mul, Finset.sum_const_zero, add_zero, ofRow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ofSheet_add_right [Fintype Q] (F : Sheet Q) (e f g : Option Q → ℝ) :
    ofSheet F e (f + g) = ofSheet F e f + ofSheet F e g := by
  simp only [ofSheet, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem ofSheet_answer [Fintype Q] [DecidableEq Q] (F : Sheet Q) (e : Option Q → ℝ) (q : Q) (b : ℝ) :
    ofSheet F e (twiceTheChance q b) = ∑ i, e i * (F i none + b * F i (some q)) := by
  have h : ∀ i, ∑ j, e i * twiceTheChance q b j * F i j = e i * (F i none + b * F i (some q)) := by
    intro i
    rw [Fintype.sum_option]
    simp only [twiceTheChance, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [ofSheet, h]

/-- after an answer of the other, no rule that is not below nought on the ways of one thing goes below nought -/
theorem answer_nonneg [Fintype Q] [DecidableEq Q] {W : World Q} {s : Both Q} (hc : ChancesOfTwo s)
    (h4 : ∀ q b, otherSays s q b ≠ 0 → onceHeard s q b ∈ W.one) {e : Option Q → ℝ}
    (he : ∀ Z ∈ leanings W, 0 ≤ ofRow e (row Z)) (q : Q) (b : Bool) :
    0 ≤ ofSheet (sheet s) e (twiceTheChance q (sign b)) := by
  have h1 : ∀ i, sheet s i none + sign b * sheet s i (some q) = 2 * otherSays s q b * row (leaning (onceHeard s q b)) i := by
    rintro (_ | p)
    · rw [show row (leaning (onceHeard s q b)) none = 1 from rfl, mul_one, show sheet s none none = 1 from rfl]
      exact told_otherSays hc q b
    · exact told_onceHeard hc p q b
  have h2 : ∑ i, e i * (2 * otherSays s q b * row (leaning (onceHeard s q b)) i)
      = 2 * otherSays s q b * ofRow e (row (leaning (onceHeard s q b))) := by
    rw [ofRow, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [ofSheet_answer]
  simp only [h1]
  rw [h2]
  have h5 : 0 ≤ otherSays s q b := add_nonneg (hc.not_below _ _ _ _) (hc.not_below _ _ _ _)
  rcases h5.eq_or_lt with h6 | h6
  · simp [← h6]
  · exact mul_nonneg (by linarith) (he _ ⟨_, h4 q b h6.ne', rfl⟩)

/-! ## To the rim -/

theorem cont [Fintype Q] (T : Sheet Q →ₗ[ℝ] Sheet Q) (e f : Option Q → ℝ) :
    Continuous fun z : (Q → ℝ) × (Q → ℝ) => ofSheet (T (pair (row z.1) (row z.2))) e f := by
  have h1 : ∀ i, Continuous fun z : (Q → ℝ) × (Q → ℝ) => row z.1 i := fun i =>
    (continuous_apply i).comp (continuous_row.comp continuous_fst)
  have h2 : ∀ i, Continuous fun z : (Q → ℝ) × (Q → ℝ) => row z.2 i := fun i =>
    (continuous_apply i).comp (continuous_row.comp continuous_snd)
  have ha : Continuous fun z : (Q → ℝ) × (Q → ℝ) => pair (row z.1) (row z.2) :=
    continuous_pi fun i => continuous_pi fun j => (h1 i).mul (h2 j)
  have hs : Continuous fun F : Sheet Q => ofSheet F e f := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul ?_
    exact (continuous_apply j).comp (continuous_apply i)
  exact hs.comp (T.continuous_of_finiteDimensional.comp ha)

theorem cont_row [Fintype Q] (e : Option Q → ℝ) : Continuous fun Z : Q → ℝ => ofRow e (row Z) := by
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact (continuous_apply i).comp continuous_row

theorem nonneg_closure {S : Set (Q → ℝ)} {g : (Q → ℝ) × (Q → ℝ) → ℝ} (hg : Continuous g)
    (h : ∀ X ∈ S, ∀ Y ∈ S, 0 ≤ g (X, Y)) : ∀ X ∈ closure S, ∀ Y ∈ closure S, 0 ≤ g (X, Y) := by
  intro X hX Y hY
  have h2 : closure (S ×ˢ S) ⊆ {z | 0 ≤ g z} :=
    closure_minimal (fun z hz => h z.1 hz.1 z.2 hz.2) (isClosed_le continuous_const hg)
  rw [closure_prod_eq] at h2
  exact h2 (Set.mk_mem_prod hX hY)

theorem eq_closure {S : Set (Q → ℝ)} {g k : (Q → ℝ) × (Q → ℝ) → ℝ} (hg : Continuous g) (hk : Continuous k)
    (h : ∀ X ∈ S, ∀ Y ∈ S, g (X, Y) = k (X, Y)) : ∀ X ∈ closure S, ∀ Y ∈ closure S, g (X, Y) = k (X, Y) := by
  intro X hX Y hY
  have h2 : closure (S ×ˢ S) ⊆ {z | g z = k z} :=
    closure_minimal (fun z hz => h z.1 hz.1 z.2 hz.2) (isClosed_eq hg hk)
  rw [closure_prod_eq] at h2
  exact h2 (Set.mk_mem_prod hX hY)

/-! ## What each of two shows alone, in the sheet -/

theorem first_alone {s : Both Q} {y : Way Q} (h : ∀ q b, otherSays (trade s) q b = y q b) :
    (fun i => sheet s i none) = row (leaning y) := by
  funext i
  cases i with
  | none => rfl
  | some p =>
    have h1 := h p true; have h2 := h p false
    simp only [otherSays, trade] at h1 h2
    simp only [sheet, row, leaning]
    linarith

theorem second_alone {s : Both Q} {x : Way Q} (h : ∀ q b, otherSays s q b = x q b) :
    (fun j => sheet s none j) = row (leaning x) := by
  funext i
  cases i with
  | none => rfl
  | some p =>
    have h1 := h p true; have h2 := h p false
    simp only [otherSays] at h1 h2
    simp only [sheet, row, leaning]
    linarith

/-- **The weaker demands give the full ones, for one thing and two.** Let a world meet the demands 0 to 5 of part 1. After two steps
of two that were each on their own let the second *alone* show what the first showed, and the first alone what the second showed. After a
step of two that are alike let the first alone show what it showed. Then two steps are the trade of two that were each on their own, and two
that are alike stay as they are. -/
theorem world_full_of_weak (Q : Type) [Fintype Q] [Nonempty Q] {W : World Q} (h0 : Demand W 0) (h1 : Demand W 1)
    (h2 : Demand W 2) (h3 : Demand W 3) (h4 : Demand W 4) (h5 : Demand W 5)
    (w6 : ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ q b, otherSays (W.step (W.step (onTheirOwn x y))) q b = x q b ∧
      otherSays (trade (W.step (W.step (onTheirOwn x y)))) q b = y q b)
    (w7 : ∀ x ∈ W.one, ∀ q b, otherSays (trade (W.step (onTheirOwn x x))) q b = x q b) :
    (∀ x ∈ W.one, ∀ y ∈ W.one, W.step (W.step (onTheirOwn x y)) = onTheirOwn y x) ∧
      ∀ x ∈ W.one, W.step (onTheirOwn x x) = onTheirOwn x x := by
  classical
  obtain ⟨T, hT⟩ := step_is_linear h0 h1
  have hbox : closure (leanings W) ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun q => (leaning_box (h0.1 x hx) q).1, fun q => (leaning_box (h0.1 x hx) q).2⟩
  set S := closure (leanings W) with hS
  have proper : JustQuantum.IsProperCone (cone S) :=
    cone_proper (leanings_convex h1).closure (isCompact_Icc.of_isClosed_subset isClosed_closure hbox)
      ((has_inner_points (leanings_nonempty h2) (leanings_own h0 h2) (leanings_convex h1)).mono (interior_mono subset_closure))
  -- one step and two, for ways that can be
  have s1 : ∀ x ∈ W.one, ∀ y ∈ W.one, T (pair (row (leaning x)) (row (leaning y))) = sheet (W.step (onTheirOwn x y)) :=
    fun x hx y hy => by rw [← sheet_onTheirOwn (h0.1 x hx) (h0.1 y hy), hT _ (h3 x hx y hy)]
  have s2 : ∀ x ∈ W.one, ∀ y ∈ W.one,
      (T ∘ₗ T) (pair (row (leaning x)) (row (leaning y))) = sheet (W.step (W.step (onTheirOwn x y))) :=
    fun x hx y hy => by rw [LinearMap.comp_apply, s1 x hx y hy, hT _ (h5 _ (h3 x hx y hy))]
  -- no chance below nought, with the rim
  have pos1 : ∀ e : Option Q → ℝ, (∀ z ∈ cone S, 0 ≤ rule e z) → ∀ q (b : ℝ), b = 1 ∨ b = -1 → ∀ X ∈ S, ∀ Y ∈ S,
      0 ≤ ofSheet (T (pair (row X) (row Y))) e (twiceTheChance q b) := by
    intro e he q b hb
    refine nonneg_closure (cont T e _) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h9 := h5 _ (h3 x hx y hy)
    have := fun b => answer_nonneg (h0.2 _ h9) (h4 _ h9) (fun Z hZ => he _ (row_mem (subset_closure hZ))) q b
    show 0 ≤ ofSheet (T (pair (row (leaning x)) (row (leaning y)))) e (twiceTheChance q b)
    rw [s1 x hx y hy]
    rcases hb with rfl | rfl
    · exact this true
    · exact this false
  have pos2 : ∀ e : Option Q → ℝ, (∀ z ∈ cone S, 0 ≤ rule e z) → ∀ q (b : ℝ), b = 1 ∨ b = -1 → ∀ X ∈ S, ∀ Y ∈ S,
      0 ≤ ofSheet ((T ∘ₗ T) (pair (row X) (row Y))) e (twiceTheChance q b) := by
    intro e he q b hb
    refine nonneg_closure (cont (T ∘ₗ T) e _) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h9 := h5 _ (h5 _ (h3 x hx y hy))
    have := fun b => answer_nonneg (h0.2 _ h9) (h4 _ h9) (fun Z hZ => he _ (row_mem (subset_closure hZ))) q b
    show 0 ≤ ofSheet ((T ∘ₗ T) (pair (row (leaning x)) (row (leaning y)))) e (twiceTheChance q b)
    rw [s2 x hx y hy]
    rcases hb with rfl | rfl
    · exact this true
    · exact this false
  -- what each shows alone, with the rim
  have two1 : ∀ e : Option Q → ℝ, ∀ X ∈ S, ∀ Y ∈ S, ofSheet ((T ∘ₗ T) (pair (row X) (row Y))) e un = 2 * ofRow e (row Y) := by
    intro e
    refine eq_closure (cont (T ∘ₗ T) e _) (continuous_const.mul ((cont_row e).comp continuous_snd)) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show ofSheet ((T ∘ₗ T) (pair (row (leaning x)) (row (leaning y)))) e un = 2 * ofRow e (row (leaning y))
    rw [s2 x hx y hy, ofSheet_un, first_alone fun q b => (w6 x hx y hy q b).2]
  have two2 : ∀ e : Option Q → ℝ, ∀ X ∈ S, ∀ Y ∈ S, ofSheet ((T ∘ₗ T) (pair (row X) (row Y))) un e = 2 * ofRow e (row X) := by
    intro e
    refine eq_closure (cont (T ∘ₗ T) _ e) (continuous_const.mul ((cont_row e).comp continuous_fst)) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show ofSheet ((T ∘ₗ T) (pair (row (leaning x)) (row (leaning y)))) un e = 2 * ofRow e (row (leaning x))
    rw [s2 x hx y hy, ofSheet_un_left, second_alone fun q b => (w6 x hx y hy q b).1]
  have ali : ∀ e : Option Q → ℝ, ∀ X ∈ S, ofSheet (T (pair (row X) (row X))) e un = 2 * ofRow e (row X) := by
    intro e X hX
    have hg : Continuous fun X : Q → ℝ => ofSheet (T (pair (row X) (row X))) e un :=
      Continuous.comp (g := fun z : (Q → ℝ) × (Q → ℝ) => ofSheet (T (pair (row z.1) (row z.2))) e un)
        (f := fun X : Q → ℝ => (X, X)) (cont T e un) (Continuous.prodMk continuous_id continuous_id)
    have hk : Continuous fun X : Q → ℝ => 2 * ofRow e (row X) := continuous_const.mul (cont_row e)
    have h9 : S ⊆ {X | ofSheet (T (pair (row X) (row X))) e un = 2 * ofRow e (row X)} := by
      refine closure_minimal ?_ (isClosed_eq hg hk)
      rintro _ ⟨x, hx, rfl⟩
      show ofSheet (T (pair (row (leaning x)) (row (leaning x)))) e un = 2 * ofRow e (row (leaning x))
      rw [s1 x hx x hx, ofSheet_un, first_alone fun q b => w7 x hx q b]
    exact h9 hX
  have step1 : ∀ (c d : ℝ) (X Y : Q → ℝ), toSheet Q (onPairs T ((c • row X) ⊗ₜ (d • row Y))) = (c * d) • T (pair (row X) (row Y)) :=
    fun c d X Y => by rw [toSheet_onPairs, toSheet_tmul, pair_smul, map_smul]
  have step2 : ∀ (c d : ℝ) (X Y : Q → ℝ), toSheet Q (onPairs T (onPairs T ((c • row X) ⊗ₜ (d • row Y))))
      = (c * d) • (T ∘ₗ T) (pair (row X) (row Y)) := fun c d X Y => by
    rw [toSheet_onPairs, step1, map_smul]; rfl
  have ru : ∀ (c : ℝ) (X : Q → ℝ), rule un (c • row X) = 2 * c := fun c X => by
    rw [rule_apply, ofRow_un]; simp [row]
  have weak : JustQuantum.Weak.WeakHalfG (cone S) (ofList Q) (rule un) (onPairs T) := by
    refine ⟨ofList_span, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨c, hc, X, hX, rfl⟩ hne
      rw [ru]
      refine mul_pos two_pos (lt_of_le_of_ne hc fun h => hne ?_)
      rw [← h, zero_smul]
    · rintro _ ⟨c, hc, X, hX, rfl⟩ _ ⟨d, hd, Y, hY, rfl⟩ e he _ ⟨q, b, hb', rfl⟩
      obtain ⟨e, rfl⟩ := exists_rule e
      have p1 := pos1 e he q 1 (.inl rfl) X hX Y hY
      have p2 := pos1 e he q (-1) (.inr rfl) X hX Y hY
      have hcd := mul_nonneg hc hd
      rw [pairing_rules, pairing_rules, step1, ofSheet_smul, ofSheet_smul, un_sum q, ofSheet_add_right]
      rcases hb' with rfl | rfl
      · exact ⟨mul_nonneg hcd p1, mul_le_mul_of_nonneg_left (by linarith) hcd⟩
      · exact ⟨mul_nonneg hcd p2, mul_le_mul_of_nonneg_left (by linarith) hcd⟩
    · rintro _ ⟨c, hc, X, hX, rfl⟩ _ ⟨d, hd, Y, hY, rfl⟩ e he _ ⟨q, b, hb', rfl⟩
      obtain ⟨e, rfl⟩ := exists_rule e
      have p1 := pos2 e he q 1 (.inl rfl) X hX Y hY
      have p2 := pos2 e he q (-1) (.inr rfl) X hX Y hY
      have hcd := mul_nonneg hc hd
      rw [pairing_rules, pairing_rules, step2, ofSheet_smul, ofSheet_smul, un_sum q, ofSheet_add_right]
      rcases hb' with rfl | rfl
      · exact ⟨mul_nonneg hcd p1, mul_le_mul_of_nonneg_left (by linarith) hcd⟩
      · exact ⟨mul_nonneg hcd p2, mul_le_mul_of_nonneg_left (by linarith) hcd⟩
    · rintro _ ⟨c, hc, X, hX, rfl⟩ _ ⟨d, hd, Y, hY, rfl⟩ e
      obtain ⟨e, rfl⟩ := exists_rule e
      rw [pairing_rules, step2, ofSheet_smul, two1 e X hX Y hY, ru, map_smul, rule_apply, smul_eq_mul]
      ring
    · rintro _ ⟨c, hc, X, hX, rfl⟩ _ ⟨d, hd, Y, hY, rfl⟩ e
      obtain ⟨e, rfl⟩ := exists_rule e
      rw [pairing_rules, step2, ofSheet_smul, two2 e X hX Y hY, ru, map_smul, rule_apply, smul_eq_mul]
      ring
    · rintro _ ⟨c, hc, X, hX, rfl⟩ e
      obtain ⟨e, rfl⟩ := exists_rule e
      rw [pairing_rules, step1, ofSheet_smul, ali e X hX, ru, map_smul, rule_apply, smul_eq_mul]
      ring
  obtain ⟨r1, r2⟩ := JustQuantum.Weak.full_of_weak proper two_entries weak
  constructor
  · intro x hx y hy
    refine same_of_sheet (h0.2 _ (h5 _ (h5 _ (h3 x hx y hy)))) (h0.2 _ (h3 y hy x hx)) ?_
    have := congrArg (toSheet Q) (r1 (row (leaning x) ⊗ₜ row (leaning y)))
    rw [toSheet_onPairs, toSheet_onPairs, toSheet_tmul, TensorProduct.comm_tmul, toSheet_tmul] at this
    rw [← s2 x hx y hy, sheet_onTheirOwn (h0.1 y hy) (h0.1 x hx), LinearMap.comp_apply, this]
  · intro x hx
    refine same_of_sheet (h0.2 _ (h5 _ (h3 x hx x hx))) (h0.2 _ (h3 x hx x hx)) ?_
    have := congrArg (toSheet Q) (r2 (row (leaning x)))
    rw [toSheet_onPairs, toSheet_tmul] at this
    rw [← s1 x hx x hx, sheet_onTheirOwn (h0.1 x hx) (h0.1 x hx), this]

end HalfATrade.Weak
