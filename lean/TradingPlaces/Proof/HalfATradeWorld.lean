import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Determinant
import TradingPlaces.Proof.HalfATradeJoint

/-!
# Two things can trade places in two equal steps: from the world to the joint (part 1)

The words are those of `HalfATradeWords.lean`; they were saved before any proof. This file holds
the first half of the proof, from a world that meets the demands to the joint, and what came out
beside it. The joint itself, the sentence `Core` in `HalfATradeJoint.lean`, is not shown here.
Where it is used, it stands as a condition in the theorem.

*What is claimed.*

* `three_at_least`: claim A. With one question or two there is no such step.
* `just_three_from_core`: claim B, given the joint.
* `any_even_number`: the same if any even number of steps is the trade, given the joint.

*What else is shown without the joint.*

* `questions_by_fours`: more than claim A asks for, from the same demands. The number of the
  questions leaves nought or three when it is divided by four. `three_at_least_any_even_number`:
  the same if any even number of steps is the trade.
* `all_but_still_a_thing`: these numbers can be, all of them, if *still a thing* is not demanded.
  `still_a_thing_cannot_go`: so this demand cannot go (one of the nine cases of claim D).
* `one_thing_follows`, `asked_of_two_alone`: *by chance* and *tosses* need be asked of two things
  only.
* `an_odd_number_tells_nothing`: with an odd number of steps in place of an even one nothing
  follows; the trade itself is such a step.
* `undone_will_do`, `the_two_differ`: with a step the step undone meets the demands, too, and it
  is another step.
* `either_way_round`: which way round half a trade goes is a matter of coordinates.
* `all_inside_can_be`: only on the rim of the ball can ways be missing.
* `more_than_two_quantum_bits`: the demands do not tell which ways of two there are.

*What else is shown, given the joint.*

* `just_three_after_one_step`: *still a thing* need be asked only of two that were each on its own
  and have taken one step.
* `three_questions_tell_all`: *each question asks for something of its own* need not be asked. It
  is enough that one thing can be in more than one way and that finitely many questions tell all.
  Then three of the questions tell all. `a_thing_that_never_varies` (needs no joint): that one
  thing can be in more than one way cannot go.
* `ways_of_one_tell_the_step`, `no_third_step`: for one and the same thing there is the step, the
  same step undone, and no third.

*The way, in plain words.*

1. A table of chances is told by its sheet: a one, the leanings of the one and of the other, and
   the matches (`told_by_sheet`). A toss of two tables is the same toss of their sheets.
2. The step goes along with tosses, and each sheet has a one in its corner. So one linear map of
   all sheets does what the step does (`one_linear_map`, `step_is_linear`). The reason: what a
   convex set spans is always a multiple of one member less a multiple of another; and if the two
   multiples have the same corner, they are the same multiple.
3. Each question asks for something of its own, and any way can go with any way. So the sheets of
   two, each on its own, span all sheets (`same_on_all`), and the linear map, done twice, makes
   the two things change places on all sheets (`twice_is_turn`).
4. A sheet is odd if it changes its signs in a trade. On odd sheets the map, done twice, gives the
   opposite. A space with such a map has an even number of dimensions (`even_dimension`). With `d`
   questions the odd sheets have `d (d + 1) / 2` dimensions (`dimension_of_oddOnes`). This is
   claim A.
5. Two that are alike are left as they are. So all that two have in common stays (`common_stays`).
   Once the other has answered, the one is still a thing; so no rule that is not below nought for
   one thing goes below nought then (`not_below_after`), and by limits this holds for the rim,
   too. This is what the joint asks for (`body_and_map`).
6. What the joint gives is said in the words again (`ball_and_step`, `just_three_from_core`).
-/

namespace HalfATrade

namespace World_

variable {Q : Type*}

/-! ### Sheets -/

/-- A sheet, whether it belongs to a table of chances or not. -/
abbrev Sheet (Q : Type*) := Option Q → Option Q → ℝ

/-- `1` for yes and `-1` for no. -/
def sign : Bool → ℝ
  | true => 1
  | false => -1

/-- `u` for the one and `v` for the other. -/
def pair (u v : Option Q → ℝ) : Sheet Q := fun i j => u i * v j

/-- The two things of a sheet change places. -/
def turn : Sheet Q →ₗ[ℝ] Sheet Q where
  toFun F := fun i j => F j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem turn_apply (F : Sheet Q) (i j : Option Q) : turn F i j = F j i := rfl

theorem turn_pair (u v : Option Q → ℝ) : turn (pair u v) = pair v u := by
  funext i j
  exact mul_comm _ _

/-! ### One thing -/

theorem leaning_toss (c : ℝ) (x y : Way Q) :
    leaning (tossOne c x y) = c • leaning x + (1 - c) • leaning y := by
  funext q
  simp only [leaning, tossOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem leaning_otherNames (x : Way Q) : leaning (otherNames x) = -leaning x := by
  funext q
  simp only [leaning, otherNames, Pi.neg_apply, Bool.not_true, Bool.not_false]
  ring

theorem leaning_box {x : Way Q} (hx : ChancesOfOne x) (q : Q) :
    -1 ≤ leaning x q ∧ leaning x q ≤ 1 := by
  have h1 := hx.not_below q true
  have h2 := hx.not_below q false
  have h3 := hx.add_up q
  unfold leaning
  constructor <;> linarith

/-- Two ways that lean alike on a question answer it alike. -/
theorem same_of_leaning {x y : Way Q} (hx : ChancesOfOne x) (hy : ChancesOfOne y) {q : Q}
    (h : leaning x q = leaning y q) : x q = y q := by
  have h1 := hx.add_up q
  have h2 := hy.add_up q
  unfold leaning at h
  funext a
  cases a <;> linarith

/-! ### Two things -/

theorem sheet_toss (c : ℝ) (s t : Both Q) :
    sheet (toss c s t) = c • sheet s + (1 - c) • sheet t := by
  funext i j
  cases i <;> cases j <;>
    (simp only [sheet, toss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

theorem sheet_trade (s : Both Q) : sheet (trade s) = turn (sheet s) := by
  funext i j
  cases i <;> cases j <;> simp only [sheet, trade, turn_apply]
  ring

theorem sheet_onTheirOwn {x y : Way Q} (hx : ChancesOfOne x) (hy : ChancesOfOne y) :
    sheet (onTheirOwn x y) = pair (row (leaning x)) (row (leaning y)) := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => simp [sheet, pair, row]
    | some q =>
      have h := hx.add_up q
      simp only [sheet, onTheirOwn, pair, row, leaning, one_mul]
      linear_combination (y q true - y q false) * h
  | some p =>
    cases j with
    | none =>
      have h := hy.add_up p
      simp only [sheet, onTheirOwn, pair, row, leaning, mul_one]
      linear_combination (x p true - x p false) * h
    | some q =>
      simp only [sheet, onTheirOwn, pair, row, leaning]
      ring

/-- A table of chances is told by its sheet. -/
theorem told_by_sheet {s : Both Q} (hs : ChancesOfTwo s) (p : Q) (a : Bool) (q : Q) (b : Bool) :
    s p a q b = (1 + sign a * sheet s (some p) none + sign b * sheet s none (some q) +
      sign a * sign b * sheet s (some p) (some q)) / 4 := by
  have h1 := hs.add_up p q
  have h2 := hs.one_by_itself p true p q
  have h3 := hs.one_by_itself p false p q
  have h4 := hs.other_by_itself q true q p
  have h5 := hs.other_by_itself q false q p
  cases a <;> cases b <;> simp only [sheet, sign] <;> linarith

/-- Two tables of chances with the same sheet are the same. -/
theorem same_of_sheet {s t : Both Q} (hs : ChancesOfTwo s) (ht : ChancesOfTwo t)
    (h : sheet s = sheet t) : s = t := by
  funext p a q b
  rw [told_by_sheet hs, told_by_sheet ht, h]

/-! ### From tosses to a linear map -/

section Linear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Two multiples, not below nought, of members of a convex set add up to one such multiple. -/
theorem add_multiples {C : Set E} (hC : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ z ∈ C, a • x + b • y = (a + b) • z := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    exact ⟨x, hx, by simp [h1, h2]⟩
  · refine ⟨(a / (a + b)) • x + (b / (a + b)) • y,
      hC hx hy (by positivity) (by positivity) (by field_simp), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']

/-- Whatever a convex set spans is a multiple of one member less a multiple of another. -/
theorem in_span_of_convex {C : Set E} (hC : Convex ℝ C) {x0 : E} (h0 : x0 ∈ C) {z : E}
    (hz : z ∈ Submodule.span ℝ C) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • x - b • y := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨x, hx, x, hx, 1, 0, zero_le_one, le_rfl, by simp⟩
  | zero => exact ⟨x0, h0, x0, h0, 0, 0, le_rfl, le_rfl, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨x, hx, y, hy, a, b, ha, hb, rfl⟩ := hu
    obtain ⟨x', hx', y', hy', a', b', ha', hb', rfl⟩ := hv
    obtain ⟨p, hp, h1⟩ := add_multiples hC hx hx' ha ha'
    obtain ⟨q, hq, h2⟩ := add_multiples hC hy hy' hb hb'
    refine ⟨p, hp, q, hq, a + a', b + b', add_nonneg ha ha', add_nonneg hb hb', ?_⟩
    rw [← h1, ← h2]
    abel
  | smul c u _ hu =>
    obtain ⟨x, hx, y, hy, a, b, ha, hb, rfl⟩ := hu
    rcases le_total 0 c with hc | hc
    · refine ⟨x, hx, y, hy, c * a, c * b, mul_nonneg hc ha, mul_nonneg hc hb, ?_⟩
      module
    · refine ⟨y, hy, x, hx, -c * b, -c * a, mul_nonneg (neg_nonneg.2 hc) hb,
        mul_nonneg (neg_nonneg.2 hc) ha, ?_⟩
      module

/-- **A map that goes along with tosses is linear.** Let `C` be a convex set of couples, let the
first of each couple have the weight one, and let the first tell the second. Then one linear map
leads from the first to the second, for all couples in `C`. -/
theorem one_linear_map {C : Set (E × F)} (hC : Convex ℝ C) (weight : E →ₗ[ℝ] ℝ)
    (hw : ∀ z ∈ C, weight z.1 = 1) (hone : ∀ z ∈ C, ∀ w ∈ C, z.1 = w.1 → z.2 = w.2) :
    ∃ T : E →ₗ[ℝ] F, ∀ z ∈ C, T z.1 = z.2 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨z0, h0⟩
  · exact ⟨0, by simp⟩
  let G := Submodule.span ℝ C
  let π : G →ₗ[ℝ] E := (LinearMap.fst ℝ E F).comp G.subtype
  have hπ : LinearMap.ker π = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ h
    obtain ⟨x, hx, y, hy, a, b, ha, hb, rfl⟩ := in_span_of_convex hC h0 hz
    have h1 : a • x.1 - b • y.1 = 0 := h
    have h2 : a = b := by
      have h3 := congrArg weight h1
      rw [map_sub, map_smul, map_smul, hw x hx, hw y hy, map_zero] at h3
      simpa [sub_eq_zero] using h3
    subst h2
    rw [← smul_sub, smul_eq_zero, sub_eq_zero] at h1
    apply Subtype.ext
    change a • x - a • y = 0
    rcases h1 with h1 | h1
    · simp [h1]
    · have h3 : x = y := Prod.ext h1 (hone x hx y hy h1)
      rw [h3, sub_self]
  obtain ⟨back, hback⟩ := π.exists_leftInverse_of_injective hπ
  refine ⟨((LinearMap.snd ℝ E F).comp G.subtype).comp back, fun z hz => ?_⟩
  have h : back z.1 = ⟨z, Submodule.subset_span hz⟩ :=
    LinearMap.congr_fun hback ⟨z, Submodule.subset_span hz⟩
  simp [h]

/-- **An even number.** If a linear map of a real space, done twice, gives the opposite of each
member, the dimension of the space is even. -/
theorem even_dimension (J : E →ₗ[ℝ] E) (h : ∀ x, J (J x) = -x) : Even (Module.finrank ℝ E) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h1 : J.comp J = (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [h]
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, hodd.neg_one_pow] at h2
  nlinarith [mul_self_nonneg (LinearMap.det J)]

end Linear

/-! ### Enough ways -/

/-- Each question asks for something of its own: two members differ in this question alone. -/
def EachItsOwn (S : Set (Q → ℝ)) : Prop :=
  ∀ q, ∃ X ∈ S, ∃ Y ∈ S, X q ≠ Y q ∧ ∀ p, p ≠ q → X p = Y p

theorem own_direction [DecidableEq Q] {X Y : Q → ℝ} {q : Q} (h : X q ≠ Y q)
    (h' : ∀ p, p ≠ q → X p = Y p) : (Pi.single q (1 : ℝ) : Q → ℝ) = (X q - Y q)⁻¹ • (X - Y) := by
  funext p
  by_cases hp : p = q
  · subst hp
    simp [inv_mul_cancel₀ (sub_ne_zero.2 h)]
  · simp [hp, h' p hp]

/-- The rows of such a set span all rows. -/
theorem rows_span [Finite Q] {S : Set (Q → ℝ)} (hne : S.Nonempty) (hS : EachItsOwn S) :
    Submodule.span ℝ (row '' S) = ⊤ := by
  classical
  have := Fintype.ofFinite Q
  have h1 : ∀ q, (Pi.single (some q) (1 : ℝ) : Option Q → ℝ) ∈ Submodule.span ℝ (row '' S) := by
    intro q
    obtain ⟨X, hX, Y, hY, hd, he⟩ := hS q
    have h2 : (Pi.single (some q) (1 : ℝ) : Option Q → ℝ) = (X q - Y q)⁻¹ • (row X - row Y) := by
      funext i
      cases i with
      | none => simp [row]
      | some p =>
        by_cases hp : p = q
        · subst hp
          simp [row, inv_mul_cancel₀ (sub_ne_zero.2 hd)]
        · simp [row, hp, he p hp]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨X, hX, rfl⟩)
      (Submodule.subset_span ⟨Y, hY, rfl⟩))
  have h3 : (Pi.single none (1 : ℝ) : Option Q → ℝ) ∈ Submodule.span ℝ (row '' S) := by
    obtain ⟨X, hX⟩ := hne
    have h4 : (Pi.single none (1 : ℝ) : Option Q → ℝ) =
        row X - ∑ q, X q • (Pi.single (some q) (1 : ℝ) : Option Q → ℝ) := by
      funext i
      cases i with
      | none => simp [row]
      | some p => simp [row, Pi.single_apply]
    rw [h4]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨X, hX, rfl⟩)
      (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (h1 q))
  rw [eq_top_iff]
  intro v _
  have h5 : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Option Q → ℝ) := by
    funext i
    simp [Pi.single_apply]
  rw [h5]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  cases i with
  | none => exact h3
  | some q => exact h1 q

/-- Two linear maps of sheets that agree on all pairs of such rows are the same. -/
theorem same_on_all [Finite Q] {S : Set (Q → ℝ)} (hne : S.Nonempty) (hS : EachItsOwn S)
    {F : Type*} [AddCommGroup F] [Module ℝ F] {A B : Sheet Q →ₗ[ℝ] F}
    (h : ∀ X ∈ S, ∀ Y ∈ S, A (pair (row X) (row Y)) = B (pair (row X) (row Y))) : A = B := by
  classical
  have := Fintype.ofFinite Q
  have h1 : ∀ X ∈ S, ∀ v, A (pair (row X) v) = B (pair (row X) v) := by
    intro X hX v
    have hv : v ∈ Submodule.span ℝ (row '' S) := by rw [rows_span hne hS]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨Y, hY, rfl⟩ := hv
      exact h X hX Y hY
    | zero =>
      have h2 : pair (row X) (0 : Option Q → ℝ) = 0 := by funext i j; simp [pair]
      rw [h2, map_zero, map_zero]
    | add v w _ _ hv hw =>
      have h2 : pair (row X) (v + w) = pair (row X) v + pair (row X) w := by
        funext i j
        simp only [pair, Pi.add_apply]
        ring
      rw [h2, map_add, map_add, hv, hw]
    | smul c v _ hv =>
      have h2 : pair (row X) (c • v) = c • pair (row X) v := by
        funext i j
        simp only [pair, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h2, map_smul, map_smul, hv]
  have h3 : ∀ u v, A (pair u v) = B (pair u v) := by
    intro u v
    have hu : u ∈ Submodule.span ℝ (row '' S) := by rw [rows_span hne hS]; trivial
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨X, hX, rfl⟩ := hu
      exact h1 X hX v
    | zero =>
      have h2 : pair (0 : Option Q → ℝ) v = 0 := by funext i j; simp [pair]
      rw [h2, map_zero, map_zero]
    | add u w _ _ hu hw =>
      have h2 : pair (u + w) v = pair u v + pair w v := by
        funext i j
        simp only [pair, Pi.add_apply]
        ring
      rw [h2, map_add, map_add, hu, hw]
    | smul c u _ hu =>
      have h2 : pair (c • u) v = c • pair u v := by
        funext i j
        simp only [pair, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h2, map_smul, map_smul, hu]
  apply LinearMap.ext
  intro G
  have h4 : G = ∑ i, pair (Pi.single i (1 : ℝ)) (G i) := by
    funext i j
    rw [Finset.sum_apply, Finset.sum_apply]
    simp [pair, Pi.single_apply]
  rw [h4, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h3 _ _

/-- A convex set in which each question asks for something of its own has inner points. -/
theorem has_inner_points [Finite Q] {S : Set (Q → ℝ)} (hne : S.Nonempty) (hS : EachItsOwn S)
    (hC : Convex ℝ S) : (interior S).Nonempty := by
  classical
  have := Fintype.ofFinite Q
  rw [hC.interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne),
    direction_affineSpan, eq_top_iff]
  intro v _
  have h5 : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Q → ℝ) := by
    funext i
    simp [Pi.single_apply]
  rw [h5]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  obtain ⟨X, hX, Y, hY, hd, he⟩ := hS q
  rw [own_direction hd he]
  exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hX hY)

/-! ### The odd sheets, and how many numbers tell one -/

/-- The odd sheets as a space. -/
def oddOnes (I : Type*) : Submodule ℝ (I → I → ℝ) where
  carrier := {F | ∀ i j, F i j = -F j i}
  add_mem' := by
    intro F G hF hG i j
    simp only [Pi.add_apply]
    rw [hF i j, hG i j]
    ring
  zero_mem' := by
    intro i j
    simp
  smul_mem' := by
    intro c F hF i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hF i j]
    ring

/-- An odd sheet is told by the entries on one side. -/
def oneSide (I : Type*) [LinearOrder I] :
    oddOnes I ≃ₗ[ℝ] ({p : I × I // p.1 < p.2} → ℝ) where
  toFun F p := F.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i j => if h : i < j then f ⟨(i, j), h⟩ else
      if h : j < i then -f ⟨(j, i), h⟩ else 0, by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h
      simp
    · simp [h, h.not_gt]⟩
  left_inv := by
    rintro ⟨F, hF⟩
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h
      have h1 := hF i i
      simp only [lt_irrefl, dite_false]
      linarith
    · have h1 := hF i j
      simp only [h, h.not_gt, dite_true, dite_false]
      linarith
  right_inv := by
    intro f
    funext ⟨p, hp⟩
    simp [hp]

/-- With `n` rows it takes as many numbers to tell an odd sheet as there are pairs of rows. -/
theorem dimension_of_oddOnes (I : Type*) [Fintype I] :
    Module.finrank ℝ (oddOnes I) = (Fintype.card I).choose 2 := by
  classical
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  rw [(oneSide I).finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  exact Finset.card_product_filter_lt (s := (Finset.univ : Finset I))

/-- If a linear map of sheets, done twice, makes the two things change places, the number of the
questions leaves nought or three when it is divided by four. -/
theorem nought_or_three_over [Fintype Q] {T : Sheet Q →ₗ[ℝ] Sheet Q}
    (hT : ∀ F, T (T F) = turn F) : Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 3 := by
  have h1 : ∀ F ∈ oddOnes (Option Q), T F ∈ oddOnes (Option Q) := by
    intro F hF i j
    have h2 : turn F = -F := by
      funext i j
      exact hF j i
    have h3 : turn (T F) = -T F := by rw [← hT (T F), hT F, h2, map_neg]
    simpa using congrFun (congrFun h3 j) i
  have h5 : Even (Module.finrank ℝ (oddOnes (Option Q))) := by
    refine even_dimension (T.restrict h1) fun F => ?_
    apply Subtype.ext
    change T (T F.val) = -F.val
    rw [hT]
    funext i j
    exact F.property j i
  rw [dimension_of_oddOnes, Fintype.card_option] at h5
  have h6 : (Fintype.card Q + 1) * Fintype.card Q % 4 = 0 := by
    obtain ⟨k, hk⟩ := h5
    have h7 : 2 ∣ (Fintype.card Q + 1) * Fintype.card Q := by
      rw [mul_comm]
      exact (Nat.even_mul_succ_self _).two_dvd
    have h8 : (Fintype.card Q + 1).choose 2 * 2 = (Fintype.card Q + 1) * Fintype.card Q := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel h7]
    omega
  have h9 := Nat.mod_lt (Fintype.card Q) (show 4 > 0 by norm_num)
  rw [Nat.mul_mod, Nat.add_mod] at h6
  interval_cases h : Fintype.card Q % 4 <;> simp_all

/-! ### The step is one linear map -/

/-- The leanings of the ways in which one thing can be. -/
def leanings (W : World Q) : Set (Q → ℝ) := leaning '' W.one

theorem leanings_convex {W : World Q} (h1 : Demand W 1) : Convex ℝ (leanings W) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  exact ⟨tossOne a x y, h1.1 x hx y hy a ha (by linarith), leaning_toss a x y⟩

theorem leanings_own {W : World Q} (h0 : Demand W 0) (h2 : Demand W 2) :
    EachItsOwn (leanings W) := by
  intro q
  obtain ⟨x, hx, y, hy, hne, he⟩ := h2 q
  refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩,
    fun h => hne (same_of_leaning (h0.1 x hx) (h0.1 y hy) h), fun p hp => ?_⟩
  simp only [leaning, he p hp]

theorem leanings_nonempty [Nonempty Q] {W : World Q} (h2 : Demand W 2) :
    (leanings W).Nonempty := by
  obtain ⟨x, hx, _⟩ := h2 (Classical.arbitrary Q)
  exact ⟨_, x, hx, rfl⟩

/-- **The step is linear.** If all answers come by chance and a step goes along with tosses, one
linear map of all sheets does what the step does. -/
theorem step_is_linear {W : World Q} (h0 : Demand W 0) (h1 : Demand W 1) :
    ∃ T : Sheet Q →ₗ[ℝ] Sheet Q, ∀ s ∈ W.two, T (sheet s) = sheet (W.step s) := by
  let C : Set (Sheet Q × Sheet Q) := (fun s => (sheet s, sheet (W.step s))) '' W.two
  have hC : Convex ℝ C := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    obtain ⟨h3, h4⟩ := h1.2 s hs t ht a ha (by linarith)
    refine ⟨toss a s t, h3, ?_⟩
    simp only [h4, sheet_toss]
    rfl
  let weight : Sheet Q →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Option Q => ℝ) none).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Option Q => Option Q → ℝ) none)
  obtain ⟨T, hT⟩ := one_linear_map hC weight (by rintro _ ⟨s, _, rfl⟩; rfl) (by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
    have h' : s = t := same_of_sheet (h0.2 s hs) (h0.2 t ht) h
    rw [h'])
  exact ⟨T, fun s hs => hT _ ⟨s, hs, rfl⟩⟩

/-- Done twice, the linear map makes the two things change places, on all sheets. -/
theorem twice_is_turn [Finite Q] [Nonempty Q] {W : World Q} (h0 : Demand W 0) (h2 : Demand W 2)
    (h3 : Demand W 3) (h5 : Demand W 5) (h6 : Demand W 6) {T : Sheet Q →ₗ[ℝ] Sheet Q}
    (hT : ∀ s ∈ W.two, T (sheet s) = sheet (W.step s)) (F : Sheet Q) : T (T F) = turn F := by
  have h : T.comp T = turn := by
    refine same_on_all (leanings_nonempty h2) (leanings_own h0 h2) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h4 := h3 x hx y hy
    rw [← sheet_onTheirOwn (h0.1 x hx) (h0.1 y hy), LinearMap.comp_apply, hT _ h4,
      hT _ (h5 _ h4), h6 _ h4, sheet_trade]
  exact LinearMap.congr_fun h F

end World_

/-! ## A. Three at least -/

open World_ in
/-- **Nought or three over.** Let a world with a finite list of questions, not empty, meet these
six demands: all answers come by chance; a coin toss between two ways is a way, too, and a step
goes along with it; each question asks for something of its own; each thing can be in any way
whatever the other is; a step leads from a way in which the two can be to such a way; and two
steps are the trade. Then the number of the questions leaves nought or three when it is divided by
four. -/
theorem questions_by_fours (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q)
    (h : ∀ i, i ∉ ({4, 7, 8} : Set (Fin 9)) → Demand W i) :
    Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 3 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  obtain ⟨T, hT⟩ := step_is_linear h0 h1
  exact nought_or_three_over (twice_is_turn h0 h2 h3 h5 h6 hT)

/-- **A. Three at least.** Let a world with a finite list of questions, not empty, meet these six
demands: all answers come by chance; a coin toss between two ways is a way, too, and a step goes
along with it; each question asks for something of its own; each thing can be in any way whatever
the other is; a step leads from a way in which the two can be to such a way; and two steps are the
trade. Then there are three questions at least. -/
theorem three_at_least : ThreeAtLeast := by
  intro Q _ _ W h
  have h1 := questions_by_fours Q W h
  have h2 : 0 < Fintype.card Q := Fintype.card_pos
  omega

namespace World_

/-! ### What two have in common stays -/

theorem row_toss (c : ℝ) (X Y : Q → ℝ) :
    row (c • X + (1 - c) • Y) = c • row X + (1 - c) • row Y := by
  funext i
  cases i with
  | none =>
    simp only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | some q => simp only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- What two ways have in common stays as it is. -/
theorem common_stays {W : World Q} (h0 : Demand W 0) (h1 : Demand W 1) (h3 : Demand W 3)
    (h7 : Demand W 7) {T : Sheet Q →ₗ[ℝ] Sheet Q} (hT : ∀ s ∈ W.two, T (sheet s) = sheet (W.step s))
    {X Y : Q → ℝ} (hX : X ∈ leanings W) (hY : Y ∈ leanings W) :
    T (pair (row X) (row Y) + pair (row Y) (row X)) =
      pair (row X) (row Y) + pair (row Y) (row X) := by
  have key : ∀ Z ∈ leanings W, T (pair (row Z) (row Z)) = pair (row Z) (row Z) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← sheet_onTheirOwn (h0.1 z hz) (h0.1 z hz), hT _ (h3 z hz z hz), h7 z hz]
  have hZ : (1 / 2 : ℝ) • X + (1 - 1 / 2 : ℝ) • Y ∈ leanings W :=
    leanings_convex h1 hX hY (by norm_num) (by norm_num) (by norm_num)
  have h : pair (row X) (row Y) + pair (row Y) (row X) =
      (4 : ℝ) • pair (row ((1 / 2 : ℝ) • X + (1 - 1 / 2 : ℝ) • Y))
        (row ((1 / 2 : ℝ) • X + (1 - 1 / 2 : ℝ) • Y)) -
      pair (row X) (row X) - pair (row Y) (row Y) := by
    rw [row_toss]
    funext i j
    simp only [pair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, map_sub, map_sub, map_smul, key _ hZ, key _ hX, key _ hY]

/-- What any two have in common stays as it is. -/
theorem even_part_stays [Finite Q] [Nonempty Q] {W : World Q} (h0 : Demand W 0) (h1 : Demand W 1)
    (h2 : Demand W 2) (h3 : Demand W 3) (h7 : Demand W 7) {T : Sheet Q →ₗ[ℝ] Sheet Q}
    (hT : ∀ s ∈ W.two, T (sheet s) = sheet (W.step s)) (F : Sheet Q) :
    T (F + turn F) = F + turn F := by
  have h : T.comp (LinearMap.id + turn) = LinearMap.id + turn :=
    same_on_all (leanings_nonempty h2) (leanings_own h0 h2) fun X hX Y hY => by
      simpa [turn_pair] using common_stays h0 h1 h3 h7 hT hX hY
  simpa using LinearMap.congr_fun h F

theorem pair_split (x y : Option Q → ℝ) :
    pair x y = (1 / 2 : ℝ) • (pair x y + pair y x + apart x y) := by
  funext i j
  simp only [pair, apart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Rules -/

theorem ofSheet_add [Fintype Q] (F G : Sheet Q) (e f : Option Q → ℝ) :
    ofSheet (F + G) e f = ofSheet F e f + ofSheet G e f := by
  simp only [ofSheet, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ofSheet_smul [Fintype Q] (c : ℝ) (F : Sheet Q) (e f : Option Q → ℝ) :
    ofSheet (c • F) e f = c * ofSheet F e f := by
  simp only [ofSheet, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ofSheet_pair [Fintype Q] (x y e f : Option Q → ℝ) :
    ofSheet (pair x y) e f = ofRow e x * ofRow f y := by
  simp only [ofSheet, ofRow, pair, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- What the two rules of the joint give for a sheet, written out. -/
theorem ofSheet_rules [Fintype Q] [DecidableEq Q] (F : Sheet Q) (n : Q → ℝ) (q : Q) (b : ℝ) :
    ofSheet F (lessThan n) (twiceTheChance q b) = F none none + b * F none (some q) -
      ∑ p, n p * (F (some p) none + b * F (some p) (some q)) := by
  have h : ∀ i, ∑ j, lessThan n i * twiceTheChance q b j * F i j =
      lessThan n i * (F i none + b * F i (some q)) := by
    intro i
    rw [Fintype.sum_option]
    simp only [twiceTheChance, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  simp only [ofSheet, h]
  rw [Fintype.sum_option]
  simp only [lessThan, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The sheet tells how likely the other gives an answer. -/
theorem told_otherSays {s : Both Q} (hs : ChancesOfTwo s) (q : Q) (b : Bool) :
    (1 : ℝ) + sign b * sheet s none (some q) = 2 * otherSays s q b := by
  rw [otherSays, told_by_sheet hs, told_by_sheet hs]
  simp only [sign]
  ring

/-- The sheet tells how the one leans once the other has answered. (If the answer has the chance
nought, both sides are nought.) -/
theorem told_onceHeard {s : Both Q} (hs : ChancesOfTwo s) (p q : Q) (b : Bool) :
    sheet s (some p) none + sign b * sheet s (some p) (some q) =
      2 * otherSays s q b * leaning (onceHeard s q b) p := by
  have h1 : sheet s (some p) none + sign b * sheet s (some p) (some q) =
      2 * (s p true q b - s p false q b) := by
    rw [told_by_sheet hs, told_by_sheet hs]
    simp only [sign]
    ring
  have h2 : s p true q b + s p false q b = otherSays s q b := hs.other_by_itself q b p q
  have h3 := hs.not_below p true q b
  have h4 := hs.not_below p false q b
  rw [h1]
  rcases (h2 ▸ add_nonneg h3 h4 : 0 ≤ otherSays s q b).eq_or_lt with h6 | h6
  · rw [← h6, mul_zero, zero_mul]
    linarith
  · simp only [leaning, onceHeard]
    field_simp

/-- **After an answer.** Let a rule be not below nought on the ways of one thing, and let the one
still be a thing once the other has answered. Then the rule does not go below nought for the one
when the other has answered. -/
theorem not_below_after [Fintype Q] [DecidableEq Q] {W : World Q} {s : Both Q} (hc : ChancesOfTwo s)
    (h4 : ∀ q b, otherSays s q b ≠ 0 → onceHeard s q b ∈ W.one) {n : Q → ℝ}
    (hn : ∀ Z ∈ leanings W, ∑ q, n q * Z q ≤ 1) (q : Q) (b : Bool) :
    0 ≤ ofSheet (sheet s) (lessThan n) (twiceTheChance q (sign b)) := by
  have h1 : ∑ p, n p * (2 * otherSays s q b * leaning (onceHeard s q b) p) =
      2 * otherSays s q b * ∑ p, n p * leaning (onceHeard s q b) p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [ofSheet_rules, show sheet s none none = 1 from rfl, told_otherSays hc]
  simp only [told_onceHeard hc]
  rw [h1]
  have h5 : 0 ≤ otherSays s q b := add_nonneg (hc.not_below _ _ _ _) (hc.not_below _ _ _ _)
  rcases h5.eq_or_lt with h6 | h6
  · simp [← h6]
  · have h7 := hn _ ⟨_, h4 q b h6.ne', rfl⟩
    nlinarith

/-- **Still a thing, after one step only.** Two were each on its own and have taken one step. When
the other has answered, the one is in one of the ways in which a thing can be. -/
def StillAfterOneStep (W : World Q) : Prop :=
  ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ q b, otherSays (W.step (onTheirOwn x y)) q b ≠ 0 →
    onceHeard (W.step (onTheirOwn x y)) q b ∈ W.one

theorem still_after_one_step {W : World Q} (h3 : Demand W 3) (h4 : Demand W 4) (h5 : Demand W 5) :
    StillAfterOneStep W :=
  fun x hx y hy => h4 _ (h5 _ (h3 x hx y hy))

/-! ### To the rim -/

theorem continuous_row : Continuous (row : (Q → ℝ) → Option Q → ℝ) := by
  refine continuous_pi fun i => ?_
  cases i with
  | none => exact continuous_const
  | some q => exact continuous_apply q

/-- The left side of the inequality of the joint. -/
def side [Fintype Q] (T : Sheet Q →ₗ[ℝ] Sheet Q) (e f : Option Q → ℝ)
    (z : (Q → ℝ) × (Q → ℝ)) : ℝ :=
  ofRow e (row z.1) * ofRow f (row z.2) + ofRow e (row z.2) * ofRow f (row z.1) +
    ofSheet (T (apart (row z.1) (row z.2))) e f

/-- The inequality of the joint, for ways that can be. -/
theorem inequality_inside [Fintype Q] [DecidableEq Q] {W : World Q} (h0 : Demand W 0)
    (h1 : Demand W 1) (h3 : Demand W 3) (h4 : StillAfterOneStep W) (h5 : Demand W 5)
    (h7 : Demand W 7) {T : Sheet Q →ₗ[ℝ] Sheet Q}
    (hT : ∀ s ∈ W.two, T (sheet s) = sheet (W.step s)) {n : Q → ℝ}
    (hn : ∀ Z ∈ leanings W, ∑ q, n q * Z q ≤ 1) (q : Q) (b : Bool) {X Y : Q → ℝ}
    (hX : X ∈ leanings W) (hY : Y ∈ leanings W) :
    0 ≤ side T (lessThan n) (twiceTheChance q (sign b)) (X, Y) := by
  have hE := common_stays h0 h1 h3 h7 hT hX hY
  obtain ⟨x, hx, rfl⟩ := hX
  obtain ⟨y, hy, rfl⟩ := hY
  have h8 := h3 x hx y hy
  have h9 := not_below_after (h0.2 _ (h5 _ h8)) (h4 x hx y hy) hn q b
  rw [← hT _ h8, sheet_onTheirOwn (h0.1 x hx) (h0.1 y hy), pair_split, map_smul, map_add, hE,
    ofSheet_smul, ofSheet_add, ofSheet_add, ofSheet_pair, ofSheet_pair] at h9
  unfold side
  linarith

theorem continuous_side [Fintype Q] (T : Sheet Q →ₗ[ℝ] Sheet Q) (e f : Option Q → ℝ) :
    Continuous (side T e f) := by
  have hr : ∀ e : Option Q → ℝ, Continuous fun Z : Q → ℝ => ofRow e (row Z) := by
    intro e
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (continuous_apply i).comp continuous_row
  have h1 : ∀ i, Continuous fun z : (Q → ℝ) × (Q → ℝ) => row z.1 i := fun i =>
    (continuous_apply i).comp (continuous_row.comp continuous_fst)
  have h2 : ∀ i, Continuous fun z : (Q → ℝ) × (Q → ℝ) => row z.2 i := fun i =>
    (continuous_apply i).comp (continuous_row.comp continuous_snd)
  have ha : Continuous fun z : (Q → ℝ) × (Q → ℝ) => apart (row z.1) (row z.2) :=
    continuous_pi fun i => continuous_pi fun j =>
      ((h1 i).mul (h2 j)).sub ((h2 i).mul (h1 j))
  have hs : Continuous fun F : Sheet Q => ofSheet F e f := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ?_
    exact (continuous_apply j).comp (continuous_apply i)
  have hT : Continuous T := T.continuous_of_finiteDimensional
  exact ((((hr e).comp continuous_fst).mul ((hr f).comp continuous_snd)).add
    (((hr e).comp continuous_snd).mul ((hr f).comp continuous_fst))).add (hs.comp (hT.comp ha))

/-- What does not go below nought for two members of a set does not go below nought for two
members of its closure. -/
theorem side_on_closure [Fintype Q] (T : Sheet Q →ₗ[ℝ] Sheet Q) (e f : Option Q → ℝ)
    {S : Set (Q → ℝ)} (h : ∀ X ∈ S, ∀ Y ∈ S, 0 ≤ side T e f (X, Y)) {X Y : Q → ℝ}
    (hX : X ∈ closure S) (hY : Y ∈ closure S) : 0 ≤ side T e f (X, Y) := by
  have h1 : IsClosed {z | 0 ≤ side T e f z} :=
    isClosed_le continuous_const (continuous_side T e f)
  have h2 : closure (S ×ˢ S) ⊆ {z | 0 ≤ side T e f z} :=
    closure_minimal (fun z hz => h z.1 hz.1 z.2 hz.2) h1
  rw [closure_prod_eq] at h2
  exact h2 (Set.mk_mem_prod hX hY)

/-! ### Other coordinates -/

theorem inCoordinates_add [Fintype Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (F G : Sheet Q) :
    inCoordinates g (F + G) = inCoordinates g F + inCoordinates g G := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      exact congrFun (g.map_add (fun q => F none (some q)) (fun q => G none (some q))) j
  | some i =>
    cases j with
    | none => exact congrFun (g.map_add (fun p => F (some p) none) (fun p => G (some p) none)) i
    | some j =>
      have h : (fun p => g (fun q => (F + G) (some p) (some q)) j) =
          (fun p => g (fun q => F (some p) (some q)) j) +
            fun p => g (fun q => G (some p) (some q)) j := by
        funext p
        exact congrFun (g.map_add (fun q => F (some p) (some q)) (fun q => G (some p) (some q))) j
      change g (fun p => g (fun q => (F + G) (some p) (some q)) j) i = _
      rw [h, map_add]
      rfl

theorem inCoordinates_smul [Fintype Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (c : ℝ) (F : Sheet Q) :
    inCoordinates g (c • F) = c • inCoordinates g F := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact congrFun (g.map_smul c (fun q => F none (some q))) j
  | some i =>
    cases j with
    | none => exact congrFun (g.map_smul c (fun p => F (some p) none)) i
    | some j =>
      have h : (fun p => g (fun q => (c • F) (some p) (some q)) j) =
          c • fun p => g (fun q => F (some p) (some q)) j := by
        funext p
        exact congrFun (g.map_smul c (fun q => F (some p) (some q))) j
      change g (fun p => g (fun q => (c • F) (some p) (some q)) j) i = _
      rw [h, map_smul]
      rfl

/-- What a linear map gives, added up from what it gives for the entries one by one. -/
theorem by_entries {A I : Type*} [Fintype A] [DecidableEq A] (φ : (A → ℝ) →ₗ[ℝ] (I → ℝ))
    (v : A → ℝ) (i : I) : φ v i = ∑ a, v a * φ (Pi.single a 1) i := by
  have h : v = ∑ a, v a • (Pi.single a (1 : ℝ) : A → ℝ) := by
    funext a
    simp [Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  simp

/-- Two linear maps, one for each place, can be done in either order. -/
theorem either_order {A B I J : Type*} [Finite A] [Finite B] (φ : (A → ℝ) →ₗ[ℝ] (I → ℝ))
    (ψ : (B → ℝ) →ₗ[ℝ] (J → ℝ)) (f : A → B → ℝ) (i : I) (j : J) :
    ψ (fun b => φ (fun a => f a b) i) j = φ (fun a => ψ (fun b => f a b) j) i := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [by_entries ψ, by_entries φ]
  have h1 : ∀ b, φ (fun a => f a b) i = ∑ a, f a b * φ (Pi.single a 1) i := fun b =>
    by_entries φ _ i
  have h2 : ∀ a, ψ (fun b => f a b) j = ∑ b, f a b * ψ (Pi.single b 1) j := fun a =>
    by_entries ψ _ j
  simp only [h1, h2, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem inCoordinates_turn [Fintype Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (F : Sheet Q) :
    inCoordinates g (turn F) = turn (inCoordinates g F) := by
  funext i j
  cases i with
  | none => cases j <;> rfl
  | some i =>
    cases j with
    | none => rfl
    | some j => exact either_order g g (fun q p => F (some q) (some p)) j i

/-- What is crossed over comes from the odd part of a sheet alone. -/
theorem crossed_of_odd_part (G : Sheet (Fin 3)) (i j : Option (Fin 3)) :
    crossed (G - turn G) i j = 2 * crossed G i j := by
  cases i with
  | none =>
    cases j with
    | none => simp [crossed]
    | some j =>
      simp only [crossed, Pi.sub_apply, turn_apply]
      ring
  | some i =>
    cases j with
    | none =>
      simp only [crossed, Pi.sub_apply, turn_apply]
      ring
    | some j =>
      simp only [crossed, Pi.sub_apply, turn_apply]
      split_ifs <;> ring

/-- If a map of sheets leaves what two have in common as it is, and crosses over what sets them
apart, it is half a trade. -/
theorem half_trade_of_parts [Fintype Q] {T : Sheet Q →ₗ[ℝ] Sheet Q}
    (hE : ∀ F, T (F + turn F) = F + turn F) {g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {way : ℝ}
    (hO : ∀ F, Odd F → inCoordinates g (T F) =
      fun i j => way * crossed (inCoordinates g F) i j / 2) (F : Sheet Q) :
    inCoordinates g (T F) = halfTrade way (inCoordinates g F) := by
  have h1 : F = (1 / 2 : ℝ) • ((F + turn F) + (F - turn F)) := by module
  have h2 : Odd (F - turn F) := by
    intro i j
    simp only [Pi.sub_apply, turn_apply]
    ring
  have h3 : T F = (1 / 2 : ℝ) • ((F + turn F) + T (F - turn F)) := by
    conv_lhs => rw [h1, map_smul, map_add, hE]
  have h4 : inCoordinates g (F - turn F) = inCoordinates g F - turn (inCoordinates g F) := by
    have h5 : F - turn F = F + (-1 : ℝ) • turn F := by module
    rw [h5, inCoordinates_add, inCoordinates_smul, inCoordinates_turn]
    module
  rw [h3, inCoordinates_smul, inCoordinates_add, inCoordinates_add, hO _ h2, inCoordinates_turn, h4]
  funext i j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, turn_apply, crossed_of_odd_part, halfTrade]
  ring

/-! ### The two halves of the proof meet -/

/-- **From a world to a body and a map.** Let a world with a finite list of questions, not empty,
meet all demands but the names of yes and no, where *still a thing* need be met only after one
step of two that were each on its own. Then the leanings of the ways of one thing, with the rim,
are a convex and compact body with inner points. And one linear map of all sheets does what the
step does. Done twice, it makes the two things change places. It leaves what two have in common as
it is. It takes odd sheets to odd ones, and done twice it gives the opposite of each odd one. And
no rule that is not below nought on the body goes below nought for the one when the other has
answered. -/
theorem body_and_map [Fintype Q] [DecidableEq Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, i ≠ 4 → i ≠ 8 → Demand W i) (h4 : StillAfterOneStep W) :
    Convex ℝ (closure (leanings W)) ∧ IsCompact (closure (leanings W)) ∧
      (interior (closure (leanings W))).Nonempty ∧
      ∃ T : Sheet Q →ₗ[ℝ] Sheet Q, (∀ s ∈ W.two, T (sheet s) = sheet (W.step s)) ∧
        (∀ F, T (T F) = turn F) ∧ (∀ F, T (F + turn F) = F + turn F) ∧
        (∀ F, Odd F → Odd (T F)) ∧ (∀ F, Odd F → T (T F) = -F) ∧
        ∀ X ∈ closure (leanings W), ∀ Y ∈ closure (leanings W), ∀ n : Q → ℝ,
          (∀ Z ∈ closure (leanings W), ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ, b = 1 ∨ b = -1 →
          0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
            ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
            ofSheet (T (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b) := by
  have h0 := h 0 (by decide) (by decide)
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  obtain ⟨T, hT⟩ := step_is_linear h0 h1
  have htwice := twice_is_turn h0 h2 h3 h5 h6 hT
  have hturn : ∀ F : Sheet Q, Odd F → turn F = -F := fun F hF => by
    funext i j
    exact hF j i
  have hbox : closure (leanings W) ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun q => (leaning_box (h0.1 x hx) q).1, fun q => (leaning_box (h0.1 x hx) q).2⟩
  refine ⟨(leanings_convex h1).closure, isCompact_Icc.of_isClosed_subset isClosed_closure hbox,
    (has_inner_points (leanings_nonempty h2) (leanings_own h0 h2) (leanings_convex h1)).mono
      (interior_mono subset_closure),
    T, hT, htwice, even_part_stays h0 h1 h2 h3 h7 hT, fun F hF i j => ?_, fun F hF => ?_,
    fun X hX Y hY n hn q b hb => ?_⟩
  · have h9 : turn (T F) = -T F := by rw [← htwice (T F), htwice F, hturn F hF, map_neg]
    exact congrFun (congrFun h9 j) i
  · rw [htwice, hturn F hF]
  · have hn' : ∀ Z ∈ leanings W, ∑ q, n q * Z q ≤ 1 := fun Z hZ => hn Z (subset_closure hZ)
    have key : ∀ b, 0 ≤ side T (lessThan n) (twiceTheChance q (sign b)) (X, Y) := fun b =>
      side_on_closure T _ _
        (fun _ hX' _ hY' => inequality_inside h0 h1 h3 h4 h5 h7 hT hn' q b hX' hY') hX hY
    rcases hb with rfl | rfl
    · exact key true
    · exact key false

/-- What the joint gives for a world that meets the demands: three questions, a ball, and half a
trade on all sheets. -/
theorem ball_and_step (core : Core) {Q : Type} [Fintype Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, i ≠ 4 → Demand W i) (h4 : StillAfterOneStep W) :
    Fintype.card Q = 3 ∧ ∃ T : Sheet Q →ₗ[ℝ] Sheet Q,
      (∀ s ∈ W.two, T (sheet s) = sheet (W.step s)) ∧ (∀ F, T (T F) = turn F) ∧
      ∃ g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), closure (leanings W) = {X | ∑ i, g X i ^ 2 ≤ 1} ∧
        ∃ way : ℝ, (way = 1 ∨ way = -1) ∧ ∀ F, inCoordinates g.toLinearMap (T F) =
          halfTrade way (inCoordinates g.toLinearMap F) := by
  classical
  obtain ⟨hconv, hcomp, hint, T, hT, htwice, hE, hodd, hodd', hineq⟩ :=
    body_and_map (fun i hi _ => h i hi) h4
  obtain ⟨hcard, g, hg, way, hway, hO⟩ := core Q (closure (leanings W)) T hconv hcomp hint
    (fun X hX => map_mem_closure continuous_neg hX (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, h 8 (by decide) x hx, leaning_otherNames x⟩)) hodd hodd' hineq
  exact ⟨hcard, T, hT, htwice, g, hg, way, hway, half_trade_of_parts hE hO⟩

/-- The leanings of the ways of one thing, in other coordinates. -/
theorem image_of_leanings {n : Type*} [Finite Q] (W : World Q) (g : (Q → ℝ) ≃ₗ[ℝ] (n → ℝ))
    [Finite n] : (fun x => g (leaning x)) '' W.one = g.toContinuousLinearEquiv '' leanings W := by
  rw [leanings, Set.image_image]
  rfl

end World_

/-! ## B. Just three, given the joint -/

open World_ in
/-- **B, with *still a thing* after one step only, given the joint.** Let the joint (`Core`) hold.
Let a world with a finite list of questions, not empty, meet all demands but *still a thing*, and
let this one be met at least for two that were each on its own and have taken one step: when the
other has answered, the one is in one of the ways in which a thing can be. Then there are three
questions, one thing is a quantum bit, and a step is half a trade, one way round or the other. -/
theorem just_three_after_one_step (core : Core) (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q)
    (h : ∀ i, i ≠ 4 → Demand W i)
    (h4 : ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ q b, otherSays (W.step (onTheirOwn x y)) q b ≠ 0 →
      onceHeard (W.step (onTheirOwn x y)) q b ∈ W.one) :
    Fintype.card Q = 3 ∧ QuantumBitsHalfTraded W := by
  obtain ⟨hcard, T, hT, -, g, hg, way, hway, hstep⟩ := ball_and_step core h h4
  refine ⟨hcard, g, ?_, way, hway, fun s hs => ?_⟩
  · rw [image_of_leanings, ← ContinuousLinearEquiv.image_closure, hg]
    ext v
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact hX
    · intro hv
      refine ⟨g.symm v, ?_, g.apply_symm_apply v⟩
      change ∑ i, g (g.symm v) i ^ 2 ≤ 1
      rw [g.apply_symm_apply]
      exact hv
  · rw [← hT s hs]
    exact hstep (sheet s)

open World_ in
/-- **B. Just three, and one step, given the joint.** Let the joint (`Core`) hold. Then each world
with a finite list of questions, not empty, that meets all nine demands has three questions; and
there are coordinates for the leanings in which the ways of one thing, with the rim, fill the ball
of radius 1 in three dimensions and a step is half a trade, one way round or the other. -/
theorem just_three_from_core (core : Core) : JustThree := fun Q _ _ W h =>
  just_three_after_one_step core Q W (fun i _ => h i) (still_after_one_step (h 3) (h 4) (h 5))

namespace World_

/-! ### Many steps taken for one -/

theorem many_lead {W : World Q} (h5 : Demand W 5) (k : ℕ) :
    ∀ s ∈ W.two, W.step^[k] s ∈ W.two := by
  induction k with
  | zero => exact fun s hs => hs
  | succ k ih =>
    intro s hs
    rw [Function.iterate_succ_apply']
    exact h5 _ (ih s hs)

theorem many_toss {W : World Q} (h1 : Demand W 1) (h5 : Demand W 5) (k : ℕ) :
    ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 →
      W.step^[k] (toss c s t) = toss c (W.step^[k] s) (W.step^[k] t) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ => rfl
  | succ k ih =>
    intro s hs t ht c hc hc'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih s hs t ht c hc hc']
    exact (h1.2 _ (many_lead h5 k s hs) _ (many_lead h5 k t ht) c hc hc').2

/-- If many steps are taken for one step, each demand but the sixth goes over, given that *tosses*
and *a step* are met. -/
theorem many_steps {W : World Q} (h1 : Demand W 1) (h5 : Demand W 5) (m : ℕ) (i : Fin 9)
    (hi : i ≠ 6) (h : Demand W i) : Demand (⟨W.one, W.two, W.step^[m]⟩ : World Q) i := by
  match i with
  | 0 => exact h
  | 1 => exact ⟨h1.1, fun s hs t ht c hc hc' =>
      ⟨(h1.2 s hs t ht c hc hc').1, many_toss h1 h5 m s hs t ht c hc hc'⟩⟩
  | 2 => exact h
  | 3 => exact h
  | 4 => exact h
  | 5 => exact many_lead h5 m
  | 6 => exact absurd rfl hi
  | 7 => exact fun x hx => Function.iterate_fixed (h x hx) m
  | 8 => exact h

/-- If `2 m` steps are the trade, then `m` steps, done twice, are the trade. -/
theorem twice_many {W : World Q} {m : ℕ} (h6 : ∀ s ∈ W.two, (W.step^[2 * m]) s = trade s) :
    Demand (⟨W.one, W.two, W.step^[m]⟩ : World Q) 6 := by
  intro s hs
  change W.step^[m] (W.step^[m] s) = trade s
  rw [← Function.iterate_add_apply, ← two_mul]
  exact h6 s hs

end World_

/-! ## Any even number of steps -/

open World_ in
/-- **A, for any even number of steps.** Let a world with a finite list of questions, not empty,
meet these five demands: all answers come by chance; a coin toss between two ways is a way, too,
and a step goes along with it; each question asks for something of its own; each thing can be in
any way whatever the other is; and a step leads from a way in which the two can be to such a way.
Let some even number of steps be the trade. Then the number of the questions leaves nought or
three when it is divided by four, and so it is three at least. -/
theorem three_at_least_any_even_number (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q) (m : ℕ)
    (h : ∀ i, i ∉ ({4, 6, 7, 8} : Set (Fin 9)) → Demand W i)
    (h6 : ∀ s ∈ W.two, (W.step^[2 * m]) s = trade s) :
    (Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 3) ∧ 3 ≤ Fintype.card Q := by
  have h' : ∀ i, i ∉ ({4, 7, 8} : Set (Fin 9)) →
      Demand (⟨W.one, W.two, W.step^[m]⟩ : World Q) i := by
    intro i hi
    by_cases h7 : i = 6
    · subst h7
      exact twice_many h6
    · refine many_steps (h 1 (by decide)) (h 5 (by decide)) m i h7 (h i ?_)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi ⊢
      exact ⟨hi.1, h7, hi.2⟩
  exact ⟨questions_by_fours Q _ h', three_at_least Q _ h'⟩

open World_ in
/-- **B, for any even number of steps, given the joint.** Let the joint (`Core`) hold. Let a world
with a finite list of questions, not empty, meet all demands but *two steps are the trade*, and
let some even number of steps, `2 m` with `m` above nought, be the trade. Then there are three
questions, one thing is a quantum bit, and `m` steps together are half a trade, one way round or
the other. -/
theorem any_even_number (core : Core) (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q) (m : ℕ)
    (hm : 0 < m) (h : ∀ i, i ≠ 6 → Demand W i)
    (h6 : ∀ s ∈ W.two, (W.step^[2 * m]) s = trade s) :
    Fintype.card Q = 3 ∧ QuantumBitsHalfTraded ⟨W.one, W.two, W.step^[m]⟩ := by
  -- that `m` is above nought is not needed: no steps at all are never the trade
  have _ := hm
  refine just_three_from_core core Q ⟨W.one, W.two, W.step^[m]⟩ fun i => ?_
  by_cases hi : i = 6
  · subst hi
    exact twice_many h6
  · exact many_steps (h 1 (by decide)) (h 5 (by decide)) m i hi (h i hi)

/-! ## Beyond: a shorter list of demands -/

namespace World_

/-- A coin toss between two ways of the one, whatever way the other is in, is one of the ways once
the other has answered. -/
theorem toss_heard {x y : Way Q} (hx : ∀ q, x q true + x q false = 1)
    (hy : ∀ q, y q true + y q false = 1) (c : ℝ) {q : Q} {b : Bool} (hb : x q b ≠ 0) :
    otherSays (toss c (onTheirOwn x x) (onTheirOwn y x)) q b ≠ 0 ∧
      onceHeard (toss c (onTheirOwn x x) (onTheirOwn y x)) q b = tossOne c x y := by
  have h1 : otherSays (toss c (onTheirOwn x x) (onTheirOwn y x)) q b = x q b := by
    simp only [otherSays, toss, onTheirOwn]
    linear_combination (c * x q b) * hx q + ((1 - c) * x q b) * hy q
  refine ⟨by rwa [h1], ?_⟩
  funext p a
  simp only [onceHeard, h1, toss, onTheirOwn, tossOne]
  field_simp

end World_

open World_ in
/-- **What is asked of one thing alone follows.** Let there be a question at least. Let the
answers of two things come by chance, let tosses of two be ways of two, let each thing be able to
be in any way whatever the other is, and let the one still be a thing once the other has answered.
Then the answers of one thing come by chance, too, and a coin toss between two ways of one thing
is a way of one thing. -/
theorem one_thing_follows {Q : Type*} [Nonempty Q] (W : World Q)
    (h0 : ∀ s ∈ W.two, ChancesOfTwo s)
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 → toss c s t ∈ W.two)
    (h3 : Demand W 3) (h4 : Demand W 4) :
    (∀ x ∈ W.one, ChancesOfOne x) ∧
      ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ W.one := by
  have hprod : ∀ x ∈ W.one, ∀ y ∈ W.one, ∀ p q,
      (x p true + x p false) * (y q true + y q false) = 1 := by
    intro x hx y hy p q
    have h := (h0 _ (h3 x hx y hy)).add_up p q
    simp only [onTheirOwn] at h
    linarith
  -- the chances of yes and no add up to one: else the opposite of the way would be a way, too
  have hsum : ∀ x ∈ W.one, ∀ q, x q true + x q false = 1 := by
    intro x hx q
    have h5 := hprod x hx x hx q q
    have h6 : (x q true + x q false - 1) * (x q true + x q false + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · exfalso
      have h8 : x q true + x q false = -1 := by linarith
      obtain ⟨b, hb⟩ : ∃ b, x q b ≠ 0 := by
        by_contra hno
        push Not at hno
        rw [hno true, hno false] at h8
        norm_num at h8
      have h9 : otherSays (onTheirOwn x x) q b = -x q b := by
        simp only [otherSays, onTheirOwn]
        linear_combination x q b * h8
      have h10 := h4 _ (h3 x hx x hx) q b (by rw [h9]; exact neg_ne_zero.2 hb)
      have h11 : onceHeard (onTheirOwn x x) q b = fun p a => -x p a := by
        funext p a
        simp only [onceHeard, h9, onTheirOwn]
        field_simp
      rw [h11] at h10
      have h12 := hprod x hx _ h10 q q
      nlinarith
  have hone : ∀ x ∈ W.one, ChancesOfOne x := by
    intro x hx
    refine ⟨fun q a => ?_, hsum x hx⟩
    have h5 := (h0 _ (h3 x hx x hx)).not_below q true q a
    have h6 := (h0 _ (h3 x hx x hx)).not_below q false q a
    simp only [onTheirOwn] at h5 h6
    have h7 := hsum x hx q
    have h8 : x q a = x q true * x q a + x q false * x q a := by linear_combination -x q a * h7
    linarith
  refine ⟨hone, fun x hx y hy c hc hc' => ?_⟩
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨b, hb⟩ : ∃ b, x q b ≠ 0 := by
    by_contra hno
    push Not at hno
    have h5 := hsum x hx q
    rw [hno true, hno false] at h5
    norm_num at h5
  obtain ⟨h6, h7⟩ := toss_heard (hsum x hx) (hsum y hy) c hb
  rw [← h7]
  exact h4 _ (h1 _ (h3 x hx x hx) _ (h3 y hy x hx) c hc hc') q b h6

/-- ***By chance* and *tosses* need be asked of two things only.** Let there be a question at
least. If the answers of two things come by chance, if tosses of two are ways of two and the step
goes along with them, and if the other seven demands are met, then all nine demands are met. -/
theorem asked_of_two_alone {Q : Type*} [Nonempty Q] (W : World Q)
    (h0 : ∀ s ∈ W.two, ChancesOfTwo s)
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 →
      toss c s t ∈ W.two ∧ W.step (toss c s t) = toss c (W.step s) (W.step t))
    (h : ∀ i, i ≠ 0 → i ≠ 1 → Demand W i) : ∀ i, Demand W i := by
  obtain ⟨h5, h6⟩ := one_thing_follows W h0
    (fun s hs t ht c hc hc' => (h1 s hs t ht c hc hc').1) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide))
  intro i
  by_cases hi : i = 0
  · subst hi
    exact ⟨h5, h0⟩
  · by_cases hi' : i = 1
    · subst hi'
      exact ⟨h6, h1⟩
    · exact h i hi hi'

namespace World_

/-! ### Seen through some of the questions only -/

/-- A way of one thing, seen through some of the questions only. -/
def seenOne {P : Type*} (f : P → Q) (x : Way Q) : Way P := fun p a => x (f p) a

/-- A way of two things, seen through some of the questions only. -/
def seenTwo {P : Type*} (f : P → Q) (s : Both Q) : Both P := fun p a q b => s (f p) a (f q) b

theorem sheet_seenTwo {P : Type*} (f : P → Q) (s : Both Q) (i j : Option P) :
    sheet (seenTwo f s) i j = sheet s (i.map f) (j.map f) := by
  cases i <;> cases j <;> rfl

/-- All rows that can be put together from the rows of the ways of one thing. -/
def rows (W : World Q) : Submodule ℝ (Option Q → ℝ) := Submodule.span ℝ (row '' leanings W)

/-- Some of the questions tell all: a row that is nought on *not asked* and on these is nought. -/
def TellAll (W : World Q) {P : Type*} (f : P → Q) : Prop :=
  ∀ v ∈ rows W, v none = 0 → (∀ i, v (some (f i)) = 0) → v = 0

/-- No rule binds the leanings: no weighted sum of a one and the leanings is nought for all
members, but for the one with no weights at all. -/
def NoRule [Fintype Q] (S : Set (Q → ℝ)) : Prop :=
  ∀ c : Option Q → ℝ, (∀ X ∈ S, ofRow c (row X) = 0) → c = 0

theorem rows_convex {S : Set (Q → ℝ)} (hC : Convex ℝ S) : Convex ℝ (row '' S) := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  exact ⟨_, hC hX hY ha hb hab, row_toss a X Y⟩

/-- In a convex set with no such rule each question asks for something of its own. -/
theorem own_of_noRule [Fintype Q] {S : Set (Q → ℝ)} (hC : Convex ℝ S) (hne : S.Nonempty)
    (h : NoRule S) : EachItsOwn S := by
  classical
  have htop : Submodule.span ℝ (row '' S) = ⊤ := by
    by_contra hno
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hno)
    have h1 : (fun i => φ fun j => if i = j then 1 else 0) = 0 := by
      refine h _ fun X hX => ?_
      have h2 : φ (row X) = 0 := hker (Submodule.subset_span ⟨X, hX, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h2
      exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _) h2
    apply hφ
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (φ fun j => if i = j then 1 else 0) = 0 from congrFun h1 i, smul_zero]
  intro q
  obtain ⟨X0, hX0⟩ := hne
  obtain ⟨_, ⟨X, hX, rfl⟩, _, ⟨Y, hY, rfl⟩, a, b, -, -, he⟩ :=
    in_span_of_convex (rows_convex hC) ⟨X0, hX0, rfl⟩
      (z := (Pi.single (some q) (1 : ℝ) : Option Q → ℝ)) (by rw [htop]; trivial)
  have h1 : (0 : ℝ) = a * 1 - b * 1 := by simpa [row] using congrFun he none
  have h2 : (1 : ℝ) = a * X q - b * Y q := by simpa [row] using congrFun he (some q)
  have h3 : ∀ p, p ≠ q → (0 : ℝ) = a * X p - b * Y p := fun p hp => by
    simpa [row, hp] using congrFun he (some p)
  obtain rfl : a = b := by linarith
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at h2
  refine ⟨X, hX, Y, hY, fun h4 => ?_, fun p hp => ?_⟩
  · rw [h4, sub_self] at h2
    norm_num at h2
  · have h4 : a * (X p - Y p) = 0 := by linarith [h3 p hp]
    linarith [(mul_eq_zero.1 h4).resolve_left ha]

/-- If two ways of one thing that answer some questions alike are always the same way, then, given
tosses, these questions tell all. -/
theorem tellAll_of_apart {W : World Q} (h0 : ∀ x ∈ W.one, ChancesOfOne x) (h1 : Demand W 1)
    {P : Type*} {f : P → Q}
    (h : ∀ x ∈ W.one, ∀ y ∈ W.one, (∀ i, x (f i) = y (f i)) → x = y) : TellAll W f := by
  intro v hv hv0 hvf
  rcases W.one.eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · have h2 : rows W = ⊥ := by simp [rows, leanings, he]
    rw [h2] at hv
    exact (Submodule.mem_bot ℝ).1 hv
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, a, b, -, -, rfl⟩ :=
    in_span_of_convex (rows_convex (leanings_convex h1)) ⟨_, ⟨x0, hx0, rfl⟩, rfl⟩ hv
  have h2 : a * 1 - b * 1 = 0 := hv0
  obtain rfl : a = b := by linarith
  by_cases ha : a = 0
  · simp [ha]
  · have h3 : x = y := by
      refine h x hx y hy fun i => same_of_leaning (h0 x hx) (h0 y hy) ?_
      have h4 : a * leaning x (f i) - a * leaning y (f i) = 0 := hvf i
      have h5 : a * (leaning x (f i) - leaning y (f i)) = 0 := by linarith
      linarith [(mul_eq_zero.1 h5).resolve_left ha]
    rw [h3, sub_self]

/-- **A shortest list.** Let finitely many questions tell all. Then there is a list of questions
that tells all, on which no question is twice, and no rule binds the leanings on it. -/
theorem shortest_list {W : World Q} (hne : (leanings W).Nonempty)
    (hex : ∃ (n : ℕ) (f : Fin n → Q), TellAll W f) :
    ∃ (n : ℕ) (f : Fin n → Q), Function.Injective f ∧ TellAll W f ∧
      NoRule ((fun (X : Q → ℝ) i => X (f i)) '' leanings W) := by
  classical
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬∃ f : Fin m → Q, TellAll W f := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at f hf hmin
  have hno : NoRule ((fun (X : Q → ℝ) i => X (f i)) '' leanings W) := by
    intro c hc
    -- the rule holds for all rows
    have h1 : ∀ v ∈ rows W, c none * v none + ∑ i, c (some i) * v (some (f i)) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨X, hX, rfl⟩ := hv
        have h2 := hc _ ⟨X, hX, rfl⟩
        rwa [ofRow, Fintype.sum_option] at h2
      | zero => simp
      | add v w _ _ hv hw =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        linarith
      | smul a v _ hv =>
        have h2 : ∑ i, c (some i) * (a • v) (some (f i)) =
            a * ∑ i, c (some i) * v (some (f i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [h2, Pi.smul_apply, smul_eq_mul]
        linear_combination a * hv
    have h3 : ∀ k, c (some k) = 0 := by
      intro k
      by_contra hk
      -- else the question `k` could be left out, and the list would be shorter
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
      refine hmin m (Nat.lt_succ_self m) ⟨fun i => f (k.succAbove i), fun v hv h4 h5 => ?_⟩
      have h6 := h1 v hv
      rw [h4, mul_zero, zero_add, Fin.sum_univ_succAbove _ k] at h6
      simp only [h5, mul_zero, Finset.sum_const_zero, add_zero] at h6
      refine hf v hv h4 fun i => ?_
      by_cases hi : i = k
      · rw [hi]
        exact (mul_eq_zero.1 h6).resolve_left hk
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact h5 j
    obtain ⟨X, hX⟩ := hne
    have h7 := h1 _ (Submodule.subset_span ⟨X, hX, rfl⟩)
    simp only [h3, zero_mul, Finset.sum_const_zero, add_zero] at h7
    funext i
    cases i with
    | none => simpa [row] using h7
    | some k => exact h3 k
  refine ⟨n, f, fun i j hij => ?_, hf, hno⟩
  by_contra hne'
  have h1 := hno (fun o => (if o = some i then 1 else 0) - if o = some j then 1 else 0) (by
    rintro _ ⟨X, hX, rfl⟩
    simp [ofRow, sub_mul, Finset.sum_sub_distrib, row, hij])
  have h2 := congrFun h1 (some i)
  simp [hne'] at h2

/-- Whatever the other is asked: each column of a sheet of two is put together from ways of one.
-/
theorem columns_in_rows [Nonempty Q] {W : World Q} (h0 : Demand W 0) (h4 : Demand W 4)
    {s : Both Q} (hs : s ∈ W.two) (j : Option Q) : (fun i => sheet s i j) ∈ rows W := by
  have hc := h0.2 s hs
  have h1 : ∀ q b, (fun i => sheet s i none + sign b * sheet s i (some q)) ∈ rows W := by
    intro q b
    have h2 : (fun i => sheet s i none + sign b * sheet s i (some q)) =
        (2 * otherSays s q b) • row (leaning (onceHeard s q b)) := by
      funext i
      cases i with
      | none =>
        change 1 + sign b * sheet s none (some q) = 2 * otherSays s q b * 1
        rw [told_otherSays hc, mul_one]
      | some p => exact told_onceHeard hc p q b
    rw [h2]
    by_cases h3 : otherSays s q b = 0
    · rw [h3, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, h4 s hs q b h3, rfl⟩, rfl⟩)
  cases j with
  | none =>
    obtain ⟨q⟩ := ‹Nonempty Q›
    have h2 : (fun i => sheet s i none) = (1 / 2 : ℝ) •
        ((fun i => sheet s i none + sign true * sheet s i (some q)) +
          fun i => sheet s i none + sign false * sheet s i (some q)) := by
      funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, sign]
      ring
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h1 q true) (h1 q false))
  | some q =>
    have h2 : (fun i => sheet s i (some q)) = (1 / 2 : ℝ) •
        ((fun i => sheet s i none + sign true * sheet s i (some q)) -
          fun i => sheet s i none + sign false * sheet s i (some q)) := by
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sign]
      ring
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h1 q true) (h1 q false))

/-- Questions that tell all of one thing, asked of both, tell all of two. -/
theorem tell_all_of_two [Nonempty Q] {W : World Q} (h0 : Demand W 0) (h4 : Demand W 4)
    (h5 : Demand W 5) (h6 : Demand W 6) {P : Type*} {f : P → Q} (hf : TellAll W f) :
    Set.InjOn (seenTwo f) W.two := by
  intro s hs t ht hst
  have hrow : ∀ s ∈ W.two, ∀ i, (fun j => sheet s i j) ∈ rows W := by
    intro s hs i
    have h1 : trade s ∈ W.two := by
      rw [← h6 s hs]
      exact h5 _ (h5 s hs)
    have h2 := columns_in_rows h0 h4 h1 i
    rwa [sheet_trade] at h2
  have hsame : ∀ i j : Option P,
      sheet s (i.map f) (j.map f) = sheet t (i.map f) (j.map f) := fun i j => by
    rw [← sheet_seenTwo, ← sheet_seenTwo, hst]
  have h1 : ∀ j : Option P,
      ((fun i => sheet s i (j.map f)) - fun i => sheet t i (j.map f)) = 0 := fun j =>
    hf _ (Submodule.sub_mem _ (columns_in_rows h0 h4 hs _) (columns_in_rows h0 h4 ht _))
      (sub_eq_zero.2 (hsame none j)) fun i => sub_eq_zero.2 (hsame (some i) j)
  have h2 : ∀ i, ((fun j => sheet s i j) - fun j => sheet t i j) = 0 := fun i =>
    hf _ (Submodule.sub_mem _ (hrow s hs i) (hrow t ht i)) (congrFun (h1 none) i)
      fun j => congrFun (h1 (some j)) i
  apply same_of_sheet (h0.2 s hs) (h0.2 t ht)
  funext i j
  exact sub_eq_zero.1 (congrFun (h2 i) j)

/-- A world, seen through some of the questions only. -/
noncomputable def seenWorld (W : World Q) {P : Type*} (f : P → Q) : World P where
  one := seenOne f '' W.one
  two := seenTwo f '' W.two
  step t := seenTwo f (W.step (Function.invFunOn (seenTwo f) W.two t))

theorem step_seen {W : World Q} {P : Type*} {f : P → Q} (h : Set.InjOn (seenTwo f) W.two)
    {s : Both Q} (hs : s ∈ W.two) :
    (seenWorld W f).step (seenTwo f s) = seenTwo f (W.step s) := by
  change seenTwo f (W.step (Function.invFunOn (seenTwo f) W.two (seenTwo f s))) = _
  rw [h.leftInvOn_invFunOn hs]

/-- If a world meets all demands but the second, then so does the world seen through some of the
questions, if these tell all of two; and it meets the second, too, if no rule binds the leanings.
-/
theorem seenWorld_demands {W : World Q} (h : ∀ i, i ≠ 2 → Demand W i) {P : Type*} [Fintype P]
    {f : P → Q} (hinj : Set.InjOn (seenTwo f) W.two) (hne : (leanings W).Nonempty)
    (hno : NoRule ((fun (X : Q → ℝ) i => X (f i)) '' leanings W)) :
    ∀ i, Demand (seenWorld W f) i := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have hone : ∀ x ∈ W.one, ChancesOfOne (seenOne f x) := fun x hx =>
    ⟨fun q a => (h0.1 x hx).not_below (f q) a, fun q => (h0.1 x hx).add_up (f q)⟩
  intro i
  match i with
  | 0 =>
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hone x hx
    · rintro _ ⟨s, hs, rfl⟩
      have h9 := h0.2 s hs
      exact ⟨fun p a q b => h9.not_below (f p) a (f q) b, fun p q => h9.add_up (f p) (f q),
        fun p a q r => h9.one_by_itself (f p) a (f q) (f r),
        fun q b p r => h9.other_by_itself (f q) b (f p) (f r)⟩
  | 1 =>
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c hc hc'
      exact ⟨tossOne c x y, h1.1 x hx y hy c hc hc', rfl⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ c hc hc'
      obtain ⟨h9, h10⟩ := h1.2 s hs t ht c hc hc'
      refine ⟨⟨toss c s t, h9, rfl⟩, ?_⟩
      have h11 : toss c (seenTwo f s) (seenTwo f t) = seenTwo f (toss c s t) := rfl
      rw [h11, step_seen hinj h9, step_seen hinj hs, step_seen hinj ht, h10]
      rfl
  | 2 =>
    have h9 : EachItsOwn ((fun (X : Q → ℝ) i => X (f i)) '' leanings W) := by
      refine own_of_noRule ?_ (hne.image _) hno
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab
      exact ⟨a • X + b • Y, leanings_convex h1 hX hY ha hb hab, rfl⟩
    intro q
    obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, h10, h11⟩ := h9 q
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, fun h12 => h10 ?_, fun p hp => ?_⟩
    · change leaning x (f q) = leaning y (f q)
      have h13 : x (f q) = y (f q) := h12
      simp only [leaning, h13]
    · exact same_of_leaning (hone x hx) (hone y hy) (h11 p hp)
  | 3 =>
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨onTheirOwn x y, h3 x hx y hy, rfl⟩
  | 4 =>
    rintro _ ⟨s, hs, rfl⟩ q b hb
    exact ⟨onceHeard s (f q) b, h4 s hs (f q) b hb, rfl⟩
  | 5 =>
    rintro _ ⟨s, hs, rfl⟩
    rw [step_seen hinj hs]
    exact ⟨W.step s, h5 s hs, rfl⟩
  | 6 =>
    rintro _ ⟨s, hs, rfl⟩
    rw [step_seen hinj hs, step_seen hinj (h5 s hs), h6 s hs]
    rfl
  | 7 =>
    rintro _ ⟨x, hx, rfl⟩
    have h9 : onTheirOwn (seenOne f x) (seenOne f x) = seenTwo f (onTheirOwn x x) := rfl
    rw [h9, step_seen hinj (h3 x hx x hx), h7 x hx]
  | 8 =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨otherNames x, h8 x hx, rfl⟩

/-- If some questions tell all, then one rule for all ways tells from the leanings on these the
leaning on any other. -/
theorem told_by_rule {W : World Q} {n : ℕ} {f : Fin n → Q} (hf : TellAll W f) (q : Q) :
    ∃ c : Option (Fin n) → ℝ, ∀ x ∈ W.one,
      leaning x q = c none + ∑ i, c (some i) * leaning x (f i) := by
  classical
  let ρ : rows W →ₗ[ℝ] (Option (Fin n) → ℝ) :=
    { toFun := fun v i => v.val (i.map f), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hρ : LinearMap.ker ρ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ h
    apply Subtype.ext
    exact hf v hv (congrFun h none) fun i => congrFun h (some i)
  obtain ⟨back, hback⟩ := ρ.exists_leftInverse_of_injective hρ
  let φ : (Option (Fin n) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (some q)).comp ((rows W).subtype.comp back)
  refine ⟨fun i => φ fun j => if i = j then 1 else 0, fun x hx => ?_⟩
  have h1 : row (leaning x) ∈ rows W := Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have h2 : back (ρ ⟨_, h1⟩) = ⟨_, h1⟩ := LinearMap.congr_fun hback ⟨_, h1⟩
  have h3 : leaning x q = φ (ρ ⟨_, h1⟩) := by
    change row (leaning x) (some q) = (back (ρ ⟨_, h1⟩)).val (some q)
    rw [h2]
  rw [h3, LinearMap.pi_apply_eq_sum_univ φ, Fintype.sum_option]
  have h4 : (ρ ⟨_, h1⟩) none = 1 := rfl
  rw [h4, one_smul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact mul_comm _ _

end World_

open World_ in
/-- **Three of the questions tell all, given the joint.** Here the list of questions may be finite
or not, and *each question asks for something of its own* is not demanded. Let the joint (`Core`)
hold. Let one thing be able to be in more than one way, and let there be finitely many questions
such that two ways of one thing that answer these alike are the same way. Let the answers of two
things come by chance, let tosses of two be ways of two, let the step go along with these tosses,
and let the other six demands be met: each thing can be in any way whatever the other is; once the
other has answered, the one is still a thing; a step leads from a way in which the two can be to
such a way; two steps are the trade; two that are alike, each on its own, are left as they are;
and yes and no are only names. Then there are three different questions such that one rule for all
ways tells from the leanings on these three the leaning on any other; asked of both, the three
tell all of two things; and the world seen through these three questions is a quantum bit, and its
step half a trade. -/
theorem three_questions_tell_all (core : Core) {Q : Type*} (W : World Q)
    (hvary : ∃ x ∈ W.one, ∃ y ∈ W.one, x ≠ y)
    (hfin : ∃ (n : ℕ) (e : Fin n → Q), ∀ x ∈ W.one, ∀ y ∈ W.one,
      (∀ i, x (e i) = y (e i)) → x = y)
    (h0 : ∀ s ∈ W.two, ChancesOfTwo s)
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 →
      toss c s t ∈ W.two ∧ W.step (toss c s t) = toss c (W.step s) (W.step t))
    (h : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → Demand W i) :
    ∃ (f : Fin 3 → Q) (step' : Both (Fin 3) → Both (Fin 3)), Function.Injective f ∧
      (∀ q, ∃ c : Option (Fin 3) → ℝ, ∀ x ∈ W.one,
        leaning x q = c none + ∑ i, c (some i) * leaning x (f i)) ∧
      (∀ s ∈ W.two, ∀ t ∈ W.two,
        (∀ i a j b, s (f i) a (f j) b = t (f i) a (f j) b) → s = t) ∧
      (∀ s ∈ W.two, step' (fun i a j b => s (f i) a (f j) b) =
        fun i a j b => W.step s (f i) a (f j) b) ∧
      QuantumBitsHalfTraded ⟨(fun x i a => x (f i) a) '' W.one,
        (fun s i a j b => s (f i) a (f j) b) '' W.two, step'⟩ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hvary
  have : Nonempty Q := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    exact hxy (funext fun q => (hno.false q).elim)
  have h' : ∀ i, i ≠ 2 → Demand W i := by
    obtain ⟨h5, h6⟩ := one_thing_follows W h0
      (fun s hs t ht c hc hc' => (h1 s hs t ht c hc hc').1)
      (h 3 (by decide) (by decide) (by decide)) (h 4 (by decide) (by decide) (by decide))
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      exact ⟨h5, h0⟩
    · by_cases hi1 : i = 1
      · subst hi1
        exact ⟨h6, h1⟩
      · exact h i hi0 hi1 hi
  have hc := h' 0 (by decide)
  have hne : (leanings W).Nonempty := ⟨_, x, hx, rfl⟩
  obtain ⟨m, e, he⟩ := hfin
  obtain ⟨n, f, hinj, hf, hno⟩ :=
    shortest_list hne ⟨m, e, tellAll_of_apart hc.1 (h' 1 (by decide)) he⟩
  have hinj2 := tell_all_of_two hc (h' 4 (by decide)) (h' 5 (by decide)) (h' 6 (by decide)) hf
  have hW := seenWorld_demands h' hinj2 hne hno
  have : Nonempty (Fin n) := by
    by_contra hno'
    rw [not_nonempty_iff] at hno'
    have h2 := hf (row (leaning x) - row (leaning y))
      (Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
        (Submodule.subset_span ⟨_, ⟨y, hy, rfl⟩, rfl⟩)) (sub_self 1)
      fun i => (hno'.false i).elim
    refine hxy (funext fun q => same_of_leaning (hc.1 x hx) (hc.1 y hy) ?_)
    exact sub_eq_zero.1 (congrFun h2 (some q))
  obtain ⟨hcard, hquantum⟩ := just_three_from_core core (Fin n) (seenWorld W f) hW
  rw [Fintype.card_fin] at hcard
  subst hcard
  exact ⟨f, (seenWorld W f).step, hinj, told_by_rule hf,
    fun s hs t ht hst => hinj2 hs ht (funext fun i => funext fun a => funext fun j =>
      funext fun b => hst i a j b), fun s hs => step_seen hinj2 hs, hquantum⟩

/-- **That a thing can be in more than one way cannot go.** Whatever the list of questions is,
there is a world that meets all demands but *each question asks for something of its own*, and in
which one thing can be in one way only: it says yes to each question as likely as no, and a step
does nothing. -/
theorem a_thing_that_never_varies (Q : Type*) :
    ∃ W : World Q, (∀ i, i ≠ 2 → Demand W i) ∧ ∃ x, W.one = {x} := by
  let e : Way Q := fun _ _ => 1 / 2
  refine ⟨⟨{e}, {onTheirOwn e e}, id⟩, fun i hi => ?_, e, rfl⟩
  match i with
  | 0 =>
    refine ⟨?_, ?_⟩
    · rintro _ rfl
      exact ⟨fun _ _ => by norm_num [e], fun _ => by norm_num [e]⟩
    · rintro _ rfl
      exact ⟨fun _ _ _ _ => by norm_num [e, onTheirOwn], fun _ _ => by norm_num [e, onTheirOwn],
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | 1 =>
    refine ⟨?_, ?_⟩
    · rintro _ rfl _ rfl c _ _
      change tossOne c e e = e
      funext q a
      simp only [tossOne]
      ring
    · rintro _ rfl _ rfl c _ _
      refine ⟨?_, rfl⟩
      change toss c (onTheirOwn e e) (onTheirOwn e e) = onTheirOwn e e
      funext p a q b
      simp only [toss]
      ring
  | 2 => exact absurd rfl hi
  | 3 =>
    rintro _ rfl _ rfl
    rfl
  | 4 =>
    rintro _ rfl q b _
    change onceHeard (onTheirOwn e e) q b = e
    funext p a
    norm_num [onceHeard, otherSays, onTheirOwn, e]
  | 5 => exact fun s hs => hs
  | 6 =>
    rintro _ rfl
    rfl
  | 7 => exact fun _ _ => rfl
  | 8 =>
    rintro _ rfl
    rfl
/-! ## Beyond: a step, the same step undone, and no third -/

namespace World_

/-! ### Two systems of coordinates for one ball -/

theorem inCoordinates_twice [Fintype Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (r : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (F : Sheet Q) :
    inCoordinates (r.comp g) F = inCoordinates r (inCoordinates g F) := by
  funext i j
  cases i with
  | none => cases j <;> rfl
  | some i =>
    cases j with
    | none => rfl
    | some j =>
      change r (g fun p => r (g fun q => F (some p) (some q)) j) i =
        r (fun k => r (fun l => g (fun p => g (fun q => F (some p) (some q)) l) k) j) i
      have h : (fun k => r (fun l => g (fun p => g (fun q => F (some p) (some q)) l) k) j) =
          g fun p => r (g fun q => F (some p) (some q)) j := by
        funext k
        exact either_order g r (fun p l => g (fun q => F (some p) (some q)) l) k j
      rw [h]

/-- A sheet is told by its form in other coordinates. -/
theorem told_in_coordinates [Fintype Q] (g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) {F G : Sheet Q}
    (h : inCoordinates g.toLinearMap F = inCoordinates g.toLinearMap G) : F = G := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => exact congrFun (congrFun h none) none
    | some q =>
      have h1 : g (fun q => F none (some q)) = g fun q => G none (some q) :=
        funext fun j => congrFun (congrFun h none) (some j)
      exact congrFun (g.injective h1) q
  | some p =>
    cases j with
    | none =>
      have h1 : g (fun p => F (some p) none) = g fun p => G (some p) none :=
        funext fun i => congrFun (congrFun h (some i)) none
      exact congrFun (g.injective h1) p
    | some q =>
      have h1 : ∀ j, (fun p => g (fun q => F (some p) (some q)) j) =
          fun p => g (fun q => G (some p) (some q)) j := fun j =>
        g.injective (funext fun i => congrFun (congrFun h (some i)) (some j))
      have h2 : g (fun q => F (some p) (some q)) = g fun q => G (some p) (some q) :=
        funext fun j => congrFun (h1 j) p
      exact congrFun (g.injective h2) q

/-- If one ball lies in the other, the lengths by the other are not longer. -/
theorem not_longer {E : Type*} [AddCommGroup E] [Module ℝ E] (g g' : E →ₗ[ℝ] (Fin 3 → ℝ))
    (h : ∀ X, ∑ i, g X i ^ 2 ≤ 1 → ∑ i, g' X i ^ 2 ≤ 1) (X : E) :
    ∑ i, g' X i ^ 2 ≤ ∑ i, g X i ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h0 : 0 ≤ ∑ i, g X i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ i, g X i ^ 2 + ε := ⟨_, rfl⟩
  have ht0 : 0 < t := by linarith
  have hs : ∀ f : E →ₗ[ℝ] (Fin 3 → ℝ),
      ∑ i, f ((√t)⁻¹ • X) i ^ 2 = (∑ i, f X i ^ 2) / t := by
    intro f
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht0.le]
    ring
  have h1 := h ((√t)⁻¹ • X) (by rw [hs, div_le_one ht0]; linarith)
  rw [hs, div_le_one ht0] at h1
  linarith

/-- A change of coordinates that keeps all lengths: its table of numbers. -/
theorem minors_of_turning (r : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hr : ∀ v, ∑ i, r v i ^ 2 = ∑ i, v i ^ 2) :
    ∃ (M : Fin 3 → Fin 3 → ℝ) (d : ℝ), (d = 1 ∨ d = -1) ∧
      (∀ v i, r v i = ∑ p, M i p * v p) ∧
      ∀ i k, M (i + 1) (k + 1) * M (i + 2) (k + 2) - M (i + 1) (k + 2) * M (i + 2) (k + 1) =
        d * M i k := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i p => r (Pi.single p 1) i
  have hM : ∀ v i, r v i = ∑ p, M i p * v p := fun v i => by
    rw [by_entries r]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hpol : ∀ v w, ∑ i, r v i * r w i = ∑ i, v i * w i := by
    intro v w
    have h1 := hr (v + w)
    have h2 := hr v
    have h3 := hr w
    simp only [Fin.sum_univ_three, map_add, Pi.add_apply] at *
    linarith
  have horth : M.transpose * M = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := hpol (Pi.single p 1) (Pi.single q 1)
    simp only [Matrix.transpose_apply]
    rw [h1]
    simp [Pi.single_apply, eq_comm]
  have hdet : M.det * M.det = 1 := by
    have h1 := congrArg Matrix.det horth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have hadj : M.adjugate = M.det • M.transpose := by
    have h1 : M.transpose * (M * M.adjugate) = M.transpose * (M.det • 1) := by
      rw [Matrix.mul_adjugate]
    rwa [← Matrix.mul_assoc, horth, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
  have hent : ∀ i k, M.adjugate k i = M.det * M i k := by
    intro i k
    rw [hadj]
    rfl
  refine ⟨M, M.det, mul_self_eq_one_iff.1 hdet, hM, fun i k => ?_⟩
  rw [← hent i k, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases k <;> simp <;> ring

/-- Going round three. -/
theorem round_three : (∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2) ∧ ∀ i : Fin 3, i ≠ i + 1 ∧
    i ≠ i + 2 ∧ i + 2 ≠ i + 1 ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧
    i + 2 + 2 = i + 1 := by decide

/-- To cross over goes along with a change of coordinates that keeps all lengths, but for the
sign. -/
theorem crossed_turned {r : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {M : Fin 3 → Fin 3 → ℝ} {d : ℝ}
    (hd : d = 1 ∨ d = -1) (hr : ∀ v i, r v i = ∑ p, M i p * v p)
    (hM : ∀ i k, M (i + 1) (k + 1) * M (i + 2) (k + 2) - M (i + 1) (k + 2) * M (i + 2) (k + 1) =
      d * M i k) (G : Sheet (Fin 3)) (i j : Option (Fin 3)) :
    crossed (inCoordinates r G) i j = d * inCoordinates r (crossed G) i j := by
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  cases i with
  | none =>
    cases j with
    | none => simp [crossed, inCoordinates]
    | some i =>
      have h0 := hM i 0
      have h1 := hM i 1
      have h2 := hM i 2
      simp only [crossed, inCoordinates, hr, Fin.sum_univ_three]
      simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2 ⊢
      linear_combination (G (some 1) (some 2) - G (some 2) (some 1)) * h0 +
        (G (some 2) (some 0) - G (some 0) (some 2)) * h1 +
        (G (some 0) (some 1) - G (some 1) (some 0)) * h2
  | some i =>
    cases j with
    | none =>
      have h0 := hM i 0
      have h1 := hM i 1
      have h2 := hM i 2
      simp only [crossed, inCoordinates, hr, Fin.sum_univ_three]
      simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2 ⊢
      linear_combination (G (some 2) (some 1) - G (some 1) (some 2)) * h0 +
        (G (some 0) (some 2) - G (some 2) (some 0)) * h1 +
        (G (some 1) (some 0) - G (some 0) (some 1)) * h2
    | some j =>
      have hR : inCoordinates r (crossed G) (some i) (some j) =
          ∑ k, (M i (k + 1) * M j (k + 2) - M i (k + 2) * M j (k + 1)) *
            (G (some k) none - G none (some k)) := by
        simp only [inCoordinates, hr, crossed, Fin.sum_univ_three]
        simp
        ring
      have hD : ∀ i, inCoordinates r G (some i) none - inCoordinates r G none (some i) =
          ∑ k, M i k * (G (some k) none - G none (some k)) := by
        intro i
        simp only [inCoordinates, hr, Fin.sum_univ_three]
        ring
      have hj := round_three.1 i j
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := round_three.2 i
      rw [hR]
      rcases hj with rfl | rfl | rfl
      · have h1 : crossed (inCoordinates r G) (some j) (some j) = 0 := by
          simp only [crossed, r1, r2, ite_false]
        rw [h1]
        simp only [mul_comm (M j (_ + 1)), sub_self, zero_mul, Finset.sum_const_zero, mul_zero]
      · have h1 : crossed (inCoordinates r G) (some i) (some (i + 1)) =
            inCoordinates r G (some (i + 2)) none - inCoordinates r G none (some (i + 2)) := by
          simp only [crossed, ite_true]
        have h2 : ∀ k, M i (k + 1) * M (i + 1) (k + 2) - M i (k + 2) * M (i + 1) (k + 1) =
            d * M (i + 2) k := by
          intro k
          have h3 := hM (i + 2) k
          rwa [r6, r7] at h3
        rw [h1, hD]
        simp only [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination -(M (i + 2) k * (G (some k) none - G none (some k))) * hd2
      · have h1 : crossed (inCoordinates r G) (some i) (some (i + 2)) =
            -(inCoordinates r G (some (i + 1)) none - inCoordinates r G none (some (i + 1))) := by
          simp only [crossed, r3, ite_false, ite_true]
          ring
        have h2 : ∀ k, M i (k + 1) * M (i + 2) (k + 2) - M i (k + 2) * M (i + 2) (k + 1) =
            -(d * M (i + 1) k) := by
          intro k
          have h3 := hM (i + 1) k
          rw [r4, r5] at h3
          linarith
        rw [h1, hD]
        simp only [h2, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination (M (i + 1) k * (G (some k) none - G none (some k))) * hd2

/-- What is crossed over changes its sign when the two things change places. -/
theorem crossed_is_odd (G : Sheet (Fin 3)) (i j : Option (Fin 3)) :
    crossed G j i = -crossed G i j := by
  cases i with
  | none =>
    cases j with
    | none => simp [crossed]
    | some j =>
      simp only [crossed]
      ring
  | some i =>
    cases j with
    | none =>
      simp only [crossed]
      ring
    | some j => fin_cases i <;> fin_cases j <;> simp [crossed]

/-- Half a trade the other way round is half a trade, and then the trade. -/
theorem other_way_round (way : ℝ) (G : Sheet (Fin 3)) :
    halfTrade (-way) G = turn (halfTrade way G) := by
  funext i j
  simp only [halfTrade, turn_apply]
  rw [crossed_is_odd G i j]
  ring

/-- Half a trade goes along with a change of coordinates that keeps all lengths, but a mirror
makes of the one way round the other. -/
theorem half_trade_turned {r : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {M : Fin 3 → Fin 3 → ℝ} {d : ℝ}
    (hd : d = 1 ∨ d = -1) (hr : ∀ v i, r v i = ∑ p, M i p * v p)
    (hM : ∀ i k, M (i + 1) (k + 1) * M (i + 2) (k + 2) - M (i + 1) (k + 2) * M (i + 2) (k + 1) =
      d * M i k) (way : ℝ) (G : Sheet (Fin 3)) :
    inCoordinates r (halfTrade way G) = halfTrade (way * d) (inCoordinates r G) := by
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have h1 : halfTrade way G = (1 / 2 : ℝ) • (G + turn G) + (way / 2) • crossed G := by
    funext i j
    simp only [halfTrade, Pi.add_apply, Pi.smul_apply, smul_eq_mul, turn_apply]
    ring
  rw [h1, inCoordinates_add, inCoordinates_smul, inCoordinates_smul, inCoordinates_add,
    inCoordinates_turn]
  funext i j
  simp only [halfTrade, Pi.add_apply, Pi.smul_apply, smul_eq_mul, turn_apply]
  rw [crossed_turned hd hr hM]
  linear_combination -(way / 2 * inCoordinates r (crossed G) i j) * hd2

/-- Two maps of sheets that are half a trade, each in its own coordinates, for one and the same
ball: they are the same, or the one is the other and then the trade. -/
theorem same_or_undone [Fintype Q] {T T' : Sheet Q →ₗ[ℝ] Sheet Q}
    {g g' : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)} {way way' : ℝ} (hw : way = 1 ∨ way = -1)
    (hw' : way' = 1 ∨ way' = -1)
    (hS : {X | ∑ i, g X i ^ 2 ≤ 1} = {X | ∑ i, g' X i ^ 2 ≤ 1})
    (hT : ∀ F, inCoordinates g.toLinearMap (T F) = halfTrade way (inCoordinates g.toLinearMap F))
    (hT' : ∀ F, inCoordinates g'.toLinearMap (T' F) =
      halfTrade way' (inCoordinates g'.toLinearMap F)) :
    (∀ F, T' F = T F) ∨ ∀ F, T' F = turn (T F) := by
  let r : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := g.symm.trans g'
  have hrg : r.toLinearMap.comp g.toLinearMap = g'.toLinearMap := by
    refine LinearMap.ext fun X => ?_
    change g' (g.symm (g X)) = g' X
    rw [g.symm_apply_apply]
  have hlen : ∀ v, ∑ i, r.toLinearMap v i ^ 2 = ∑ i, v i ^ 2 := by
    intro v
    have h1 := not_longer g.toLinearMap g'.toLinearMap
      (fun X hX => (Set.ext_iff.1 hS X).1 hX) (g.symm v)
    have h2 := not_longer g'.toLinearMap g.toLinearMap
      (fun X hX => (Set.ext_iff.1 hS X).2 hX) (g.symm v)
    have h3 : g.toLinearMap (g.symm v) = v := g.apply_symm_apply v
    rw [h3] at h1 h2
    exact le_antisymm h1 h2
  obtain ⟨M, d, hd, hr, hM⟩ := minors_of_turning r.toLinearMap hlen
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have key : ∀ F, inCoordinates g.toLinearMap (T' F) =
      halfTrade (way' * d) (inCoordinates g.toLinearMap F) := by
    intro F
    have h1 := hT' F
    rw [← hrg, inCoordinates_twice, inCoordinates_twice] at h1
    apply told_in_coordinates r
    rw [h1, half_trade_turned hd hr hM, mul_assoc, hd2, mul_one]
  have hcase : way' * d = way ∨ way' * d = -way := by
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
  rcases hcase with h1 | h1
  · left
    intro F
    apply told_in_coordinates g
    rw [key, hT, h1]
  · right
    intro F
    apply told_in_coordinates g
    rw [key, inCoordinates_turn, hT, h1, other_way_round]

theorem trade_trade (s : Both Q) : trade (trade s) = s := rfl

/-- Whether a step meets the demands hangs only on what it does to the ways in which the two can
be. -/
theorem only_on_two {W : World Q} (h : ∀ i, Demand W i) {step' : Both Q → Both Q}
    (hs : ∀ s ∈ W.two, step' s = W.step s) : ∀ i, Demand ⟨W.one, W.two, step'⟩ i := by
  intro i
  match i with
  | 0 => exact h 0
  | 1 =>
    refine ⟨(h 1).1, fun s h1 t h2 c hc hc' => ?_⟩
    obtain ⟨h3, h4⟩ := (h 1).2 s h1 t h2 c hc hc'
    refine ⟨h3, ?_⟩
    change step' (toss c s t) = toss c (step' s) (step' t)
    rw [hs _ h3, hs _ h1, hs _ h2, h4]
  | 2 => exact h 2
  | 3 => exact h 3
  | 4 => exact h 4
  | 5 =>
    intro s h1
    change step' s ∈ W.two
    rw [hs s h1]
    exact h 5 s h1
  | 6 =>
    intro s h1
    change step' (step' s) = trade s
    rw [hs s h1, hs _ (h 5 s h1)]
    exact h 6 s h1
  | 7 =>
    intro x hx
    change step' (onTheirOwn x x) = onTheirOwn x x
    rw [hs _ (h 3 x hx x hx)]
    exact h 7 x hx
  | 8 => exact h 8

/-- To do a step undone is to do the step three times. -/
theorem undone_is_three {W : World Q} (h5 : Demand W 5) (h6 : Demand W 6) {s : Both Q}
    (hs : s ∈ W.two) : trade (W.step s) = W.step (W.step (W.step s)) :=
  (h6 _ (h5 s hs)).symm

end World_

open World_ in
/-- **The step undone will do as well.** If a world meets all nine demands, so does the world with
the same ways and the step undone, that is, a step and then the trade. To do the one and then the
other changes nothing, in either order, for each way in which the two can be. -/
theorem undone_will_do {Q : Type*} {W : World Q} (h : ∀ i, Demand W i) :
    (∀ i, Demand ⟨W.one, W.two, fun s => trade (W.step s)⟩ i) ∧
      ∀ s ∈ W.two, trade (W.step (W.step s)) = s ∧ W.step (trade (W.step s)) = s := by
  have h5 := h 5
  have h6 := h 6
  have h7 : ∀ s ∈ W.two, W.step (trade (W.step s)) = s := by
    intro s hs
    rw [undone_is_three h5 h6 hs, h6 _ (h5 _ (h5 s hs)), h6 s hs, trade_trade]
  refine ⟨fun i => ?_, fun s hs => ⟨by rw [h6 s hs, trade_trade], h7 s hs⟩⟩
  by_cases hi : i = 6
  · subst hi
    intro s hs
    change trade (W.step (trade (W.step s))) = trade s
    rw [h7 s hs]
  · have h9 : ∀ i, Demand (⟨W.one, W.two, W.step^[3]⟩ : World Q) i := by
      intro j
      by_cases hj : j = 6
      · subst hj
        intro s hs
        change W.step (W.step (W.step (W.step (W.step (W.step s))))) = trade s
        have h10 := h5 _ (h5 s hs)
        rw [h6 _ (h5 _ (h5 _ h10)), h6 _ h10, h6 s hs, trade_trade]
      · exact many_steps (h 1) h5 3 j hj (h j)
    exact only_on_two (W := ⟨W.one, W.two, W.step^[3]⟩) h9
      (fun s hs => undone_is_three h5 h6 hs) i

open World_ in
/-- **The two are not the same.** Let there be a question at least, and let a world meet these
demands: all answers come by chance; each question asks for something of its own; each thing can
be in any way whatever the other is; a step leads from a way in which the two can be to such a
way; and two steps are the trade. Then there is a way of two to which the step and the step undone
do not do the same. -/
theorem the_two_differ {Q : Type*} [Nonempty Q] {W : World Q} (h0 : Demand W 0) (h2 : Demand W 2)
    (h3 : Demand W 3) (h5 : Demand W 5) (h6 : Demand W 6) :
    ∃ s ∈ W.two, trade (W.step s) ≠ W.step s := by
  by_contra hno
  push Not at hno
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, y, hy, hne, -⟩ := h2 q
  have hs := h3 x hx y hy
  have h7 := hno _ (h5 _ hs)
  rw [h6 _ hs, trade_trade] at h7
  apply hne
  funext a
  have h8 := congrFun (congrFun (congrFun (congrFun h7 q) a) q) true
  have h9 := congrFun (congrFun (congrFun (congrFun h7 q) a) q) false
  simp only [onTheirOwn, trade] at h8 h9
  have h10 := (h0.1 x hx).add_up q
  have h11 := (h0.1 y hy).add_up q
  linear_combination h8 + h9 + y q a * h10 - x q a * h11

open World_ in
/-- **The ways of one thing tell the step, given the joint.** Let the joint (`Core`) hold. Let two
worlds with the same finite list of questions, not empty, both meet all nine demands, and let one
thing be able to be in the same ways in both. Then the two steps do the same to each way of two
that is in both worlds, or the second does to each of these what the first one undone does (that
is, the first step and then the trade). -/
theorem ways_of_one_tell_the_step (core : Core) {Q : Type} [Finite Q] [Nonempty Q] {W W' : World Q}
    (h : ∀ i, Demand W i) (h' : ∀ i, Demand W' i) (hone : W'.one = W.one) :
    (∀ s ∈ W.two, s ∈ W'.two → W'.step s = W.step s) ∨
      ∀ s ∈ W.two, s ∈ W'.two → W'.step s = trade (W.step s) := by
  have := Fintype.ofFinite Q
  obtain ⟨-, T, hT, -, g, hg, way, hw, hstep⟩ :=
    ball_and_step core (fun i _ => h i) (still_after_one_step (h 3) (h 4) (h 5))
  obtain ⟨-, T', hT', -, g', hg', way', hw', hstep'⟩ :=
    ball_and_step core (fun i _ => h' i) (still_after_one_step (h' 3) (h' 4) (h' 5))
  have hS : closure (leanings W') = closure (leanings W) := by rw [leanings, hone, leanings]
  rcases same_or_undone hw hw' (hg.symm.trans (hS.symm.trans hg')) hstep hstep' with h1 | h1
  · left
    intro s hs hs'
    apply same_of_sheet ((h' 0).2 _ (h' 5 s hs')) ((h 0).2 _ (h 5 s hs))
    rw [← hT' s hs', h1, hT s hs]
  · right
    intro s hs hs'
    have h2 : trade (W.step s) ∈ W.two := by
      rw [undone_is_three (h 5) (h 6) hs]
      exact h 5 _ (h 5 _ (h 5 s hs))
    apply same_of_sheet ((h' 0).2 _ (h' 5 s hs')) ((h 0).2 _ h2)
    rw [← hT' s hs', h1, hT s hs, sheet_trade]

open World_ in
/-- **A step, the same step undone, and no third, given the joint.** Let the joint (`Core`) hold,
and let a world with a finite list of questions, not empty, meet all nine demands. Keep its ways
of one thing and its ways of two things. Then another step meets all nine demands with them
exactly when it does to each way of two what the step does, or does to each way of two what the
step undone does (that is, a step and then the trade). -/
theorem no_third_step (core : Core) {Q : Type} [Finite Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, Demand W i) (step' : Both Q → Both Q) :
    (∀ i, Demand ⟨W.one, W.two, step'⟩ i) ↔
      (∀ s ∈ W.two, step' s = W.step s) ∨ ∀ s ∈ W.two, step' s = trade (W.step s) := by
  constructor
  · intro h'
    rcases ways_of_one_tell_the_step core h h' rfl with h1 | h1
    · exact Or.inl fun s hs => h1 s hs hs
    · exact Or.inr fun s hs => h1 s hs hs
  · rintro (h1 | h1)
    · exact only_on_two h h1
    · exact only_on_two (undone_will_do h).1 h1

open World_ in
/-- **Which way round is a matter of coordinates.** If a world is a quantum bit with half a trade
in the sense of claim B, then there are such coordinates in which the step goes the one way round,
and there are such coordinates in which it goes the other way round. So *one way round or the
other* says nothing of a single step; it sets apart two steps of one and the same thing. -/
theorem either_way_round {Q : Type*} [Fintype Q] {W : World Q} (h : QuantumBitsHalfTraded W)
    {way : ℝ} (hw : way = 1 ∨ way = -1) :
    ∃ g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      closure ((fun x => g (leaning x)) '' W.one) = {v | ∑ i, v i ^ 2 ≤ 1} ∧
      ∀ s ∈ W.two, inCoordinates g.toLinearMap (sheet (W.step s)) =
        halfTrade way (inCoordinates g.toLinearMap (sheet s)) := by
  obtain ⟨g, hg, way', hw', hs⟩ := h
  by_cases hsame : way' = way
  · subst hsame
    exact ⟨g, hg, hs⟩
  have hother : way' * -1 = way := by
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;>
      first | exact absurd rfl hsame | norm_num
  let r : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.neg ℝ
  refine ⟨g.trans r, ?_, fun s h1 => ?_⟩
  · have h1 : (fun x => (g.trans r) (leaning x)) '' W.one =
        (Homeomorph.neg (Fin 3 → ℝ)) '' ((fun x => g (leaning x)) '' W.one) := by
      rw [Set.image_image]
      rfl
    rw [h1, ← Homeomorph.image_closure, hg]
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      change ∑ i, (-w) i ^ 2 ≤ 1
      simpa using hw
    · intro hv
      refine ⟨-v, ?_, neg_neg v⟩
      change ∑ i, (-v) i ^ 2 ≤ 1
      simpa using hv
  · have h2 : (g.trans r).toLinearMap = r.toLinearMap.comp g.toLinearMap := rfl
    rw [h2, inCoordinates_twice, inCoordinates_twice, hs s h1, ← hother]
    refine half_trade_turned (M := fun i p => if i = p then -1 else 0) (Or.inr rfl)
      (fun v i => ?_) (fun i k => ?_) way' _
    · change -v i = _
      simp
    · fin_cases i <;> fin_cases k <;> simp

open World_ in
/-- **All that is inside the ball can be.** Let a world with a finite list of questions, not
empty, meet the demands *by chance*, *tosses* and *questions*, and let there be coordinates for
the leanings in which the ways of one thing, with the rim, fill the ball of radius 1. Then each
point nearer to the middle than 1 belongs to a way in which the thing can be. So only on the rim
can ways be missing. -/
theorem all_inside_can_be {Q : Type*} [Finite Q] [Nonempty Q] {W : World Q} (h0 : Demand W 0)
    (h1 : Demand W 1) (h2 : Demand W 2) {g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)}
    (hg : closure ((fun x => g (leaning x)) '' W.one) = {v | ∑ i, v i ^ 2 ≤ 1}) {v : Fin 3 → ℝ}
    (hv : ∑ i, v i ^ 2 < 1) : ∃ x ∈ W.one, g (leaning x) = v := by
  rw [image_of_leanings] at hg
  have hconv : Convex ℝ (g.toContinuousLinearEquiv '' leanings W) :=
    (leanings_convex h1).linear_image g.toLinearMap
  have hint : (interior (g.toContinuousLinearEquiv '' leanings W)).Nonempty := by
    have h4 := has_inner_points (leanings_nonempty h2) (leanings_own h0 h2) (leanings_convex h1)
    have h5 := g.toContinuousLinearEquiv.toHomeomorph.image_interior (leanings W)
    have h6 : (g.toContinuousLinearEquiv.toHomeomorph '' interior (leanings W)).Nonempty :=
      h4.image _
    rw [h5] at h6
    exact h6
  have hopen : IsOpen {v : Fin 3 → ℝ | ∑ i, v i ^ 2 < 1} :=
    isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
  have h7 : {v : Fin 3 → ℝ | ∑ i, v i ^ 2 < 1} ⊆
      interior (closure (g.toContinuousLinearEquiv '' leanings W)) := by
    refine interior_maximal ?_ hopen
    rw [hg]
    exact fun w (hw : ∑ i, w i ^ 2 < 1) => hw.le
  rw [hconv.interior_closure_eq_interior_of_nonempty_interior hint] at h7
  obtain ⟨_, ⟨x, hx, rfl⟩, h8⟩ := interior_subset (h7 hv)
  exact ⟨x, hx, h8⟩

/-! ## Beyond: what is left without *still a thing* -/

namespace World_

/-! ### Worlds in which all is met but *still a thing* -/

/-- With an even number of entries there is a linear map that gives the opposite when it is done
twice, and that makes no entry larger than the largest was. -/
theorem quarter_turn (P : Type*) [Fintype P] (h : Even (Fintype.card P)) :
    ∃ J : (P → ℝ) →ₗ[ℝ] (P → ℝ), (∀ f, J (J f) = -f) ∧
      ∀ f M, (∀ p, |f p| ≤ M) → ∀ p, |J f p| ≤ M := by
  classical
  obtain ⟨k, hk⟩ := h
  have e : P ≃ Fin k ⊕ Fin k := Fintype.equivOfCardEq (by simp [hk])
  let ε : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have h1 : ∀ x, ε x * ε x.swap = -1 := by
    rintro (x | x) <;> simp [ε]
  have h2 : ∀ x, |ε x| = 1 := by
    rintro (x | x) <;> simp [ε]
  refine ⟨{ toFun := fun f p => ε (e p) * f (e.symm (e p).swap), map_add' := ?_, map_smul' := ?_ },
    ?_, ?_⟩
  · intro f g
    funext p
    simp only [Pi.add_apply]
    ring
  · intro c f
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  · intro f
    funext p
    change ε (e p) * (ε (e (e.symm (e p).swap)) * f (e.symm (e (e.symm (e p).swap)).swap)) = -f p
    rw [e.apply_symm_apply, Sum.swap_swap, e.symm_apply_apply]
    linear_combination f p * h1 (e p)
  · intro f M hf p
    change |ε (e p) * f (e.symm (e p).swap)| ≤ M
    rw [abs_mul, h2, one_mul]
    exact hf _

/-- What sets the two things of a sheet apart. -/
def oddPart (I : Type*) : (I → I → ℝ) →ₗ[ℝ] oddOnes I where
  toFun F := ⟨fun i j => F i j - F j i, fun i j => by ring⟩
  map_add' F G := by
    apply Subtype.ext
    funext i j
    change F i j + G i j - (F j i + G j i) = F i j - F j i + (G i j - G j i)
    ring
  map_smul' c F := by
    apply Subtype.ext
    funext i j
    change c * F i j - c * F j i = c * (F i j - F j i)
    ring

/-- If the number of the questions leaves nought or three when it is divided by four, there is a
linear map of sheets that, done twice, makes the two things change places, that leaves what is the
same for both as it is, and that makes nothing large. -/
theorem map_by_fours (Q : Type*) [Fintype Q]
    (h : Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 3) :
    ∃ T : Sheet Q →ₗ[ℝ] Sheet Q, (∀ F, T (T F) = turn F) ∧ (∀ F, turn F = F → T F = F) ∧
      (∀ F, T F none none = F none none) ∧
      ∀ F M, (∀ i j, |F i j - F j i| ≤ M) → ∀ i j, |T F i j - (F i j + F j i) / 2| ≤ M / 2 := by
  classical
  let _ : LinearOrder (Option Q) :=
    LinearOrder.lift' (Fintype.equivFin (Option Q)) (Fintype.equivFin (Option Q)).injective
  have heven : Even (Fintype.card {p : Option Q × Option Q // p.1 < p.2}) := by
    have h1 : Fintype.card {p : Option Q × Option Q // p.1 < p.2} =
        (Fintype.card Q + 1).choose 2 := by
      rw [Fintype.card_subtype, ← Fintype.card_option]
      exact Finset.card_product_filter_lt (s := (Finset.univ : Finset (Option Q)))
    rw [h1, Nat.choose_two_right, Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card Q = 4 * k ∨ Fintype.card Q = 4 * k + 3 :=
      ⟨Fintype.card Q / 4, by omega⟩
    rcases hk with hk | hk
    · refine ⟨k * (4 * k + 1), ?_⟩
      rw [hk, show (4 * k + 1) * (4 * k) = 2 * (k * (4 * k + 1) + k * (4 * k + 1)) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    · refine ⟨(k + 1) * (4 * k + 3), ?_⟩
      rw [hk, show (4 * k + 3 + 1) * (4 * k + 3) =
        2 * ((k + 1) * (4 * k + 3) + (k + 1) * (4 * k + 3)) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
  obtain ⟨J, hJ, hJb⟩ := quarter_turn _ heven
  let e := oneSide (Option Q)
  let K : Sheet Q →ₗ[ℝ] oddOnes (Option Q) :=
    e.symm.toLinearMap.comp (J.comp (e.toLinearMap.comp (oddPart (Option Q))))
  let T : Sheet Q →ₗ[ℝ] Sheet Q :=
    (1 / 2 : ℝ) • (LinearMap.id + turn + (oddOnes (Option Q)).subtype.comp K)
  have hT : ∀ F i j, T F i j = (F i j + F j i + (K F).val i j) / 2 := by
    intro F i j
    change (1 / 2 : ℝ) * (F i j + F j i + (K F).val i j) = _
    ring
  have hodd : ∀ F i j, (K F).val i j = -(K F).val j i := fun F => (K F).property
  have hK : ∀ F, K (T F) = -oddPart (Option Q) F := by
    intro F
    have h1 : oddPart (Option Q) (T F) = K F := by
      apply Subtype.ext
      funext i j
      change T F i j - T F j i = (K F).val i j
      rw [hT, hT, hodd F j i]
      ring
    change e.symm (J (e (oddPart (Option Q) (T F)))) = _
    rw [h1]
    change e.symm (J (e (e.symm (J (e (oddPart (Option Q) F)))))) = _
    rw [e.apply_symm_apply, hJ, map_neg, e.symm_apply_apply]
  refine ⟨T, fun F => ?_, fun F hF => ?_, fun F => ?_, fun F M hM i j => ?_⟩
  · funext i j
    rw [hT, hK, hT, hT, hodd F j i]
    change ((F i j + F j i + (K F).val i j) / 2 + (F j i + F i j + -(K F).val i j) / 2 +
      -(F i j - F j i)) / 2 = F j i
    ring
  · have h1 : oddPart (Option Q) F = 0 := by
      apply Subtype.ext
      funext i j
      have h3 : F j i = F i j := congrFun (congrFun hF i) j
      change F i j - F j i = 0
      rw [h3, sub_self]
    have h2 : K F = 0 := by
      change e.symm (J (e (oddPart (Option Q) F))) = 0
      rw [h1, map_zero, map_zero, map_zero]
    funext i j
    rw [hT, h2]
    have h3 := congrFun (congrFun hF i) j
    rw [turn_apply] at h3
    change (F i j + F j i + 0) / 2 = F i j
    rw [h3]
    ring
  · have h1 := hodd F none none
    rw [hT]
    linarith
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM none none)
    have h1 : ∀ p, |J (e (oddPart (Option Q) F)) p| ≤ M := hJb _ _ fun p => hM p.val.1 p.val.2
    have h2 : |(K F).val i j| ≤ M := by
      change |if h : i < j then J (e (oddPart (Option Q) F)) ⟨(i, j), h⟩ else
        if h : j < i then -J (e (oddPart (Option Q) F)) ⟨(j, i), h⟩ else 0| ≤ M
      split_ifs with h3 h4
      · exact h1 _
      · rw [abs_neg]
        exact h1 _
      · rwa [abs_zero]
    have h3 : (F i j + F j i + (K F).val i j) / 2 - (F i j + F j i) / 2 = (K F).val i j / 2 := by
      ring
    rw [hT, h3, abs_div, abs_two]
    linarith

/-- The table of chances that belongs to a sheet. -/
noncomputable def table (F : Sheet Q) : Both Q := fun p a q b =>
  (1 + sign a * F (some p) none + sign b * F none (some q) +
    sign a * sign b * F (some p) (some q)) / 4

theorem table_sheet {s : Both Q} (hs : ChancesOfTwo s) : table (sheet s) = s := by
  funext p a q b
  exact (told_by_sheet hs p a q b).symm

theorem sheet_table {F : Sheet Q} (h : F none none = 1) : sheet (table F) = F := by
  funext i j
  cases i <;> cases j <;> simp only [sheet, table, sign]
  · exact h.symm
  · ring
  · ring
  · ring

theorem table_toss (c : ℝ) (F G : Sheet Q) :
    table (c • F + (1 - c) • G) = toss c (table F) (table G) := by
  funext p a q b
  simp only [table, toss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- No leaning and no match is larger than a third. -/
def Small (F : Sheet Q) : Prop := ∀ i j, i ≠ none ∨ j ≠ none → |F i j| ≤ 1 / 3

theorem chances_of_small {F : Sheet Q} (h : Small F) : ChancesOfTwo (table F) := by
  refine ⟨fun p a q b => ?_, fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩
  · have h1 := abs_le.1 (h (some p) none (Or.inl (by simp)))
    have h2 := abs_le.1 (h none (some q) (Or.inr (by simp)))
    have h3 := abs_le.1 (h (some p) (some q) (Or.inl (by simp)))
    cases a <;> cases b <;> simp only [table, sign] <;> linarith
  · simp only [table, sign]
    ring
  · simp only [table, sign]
    ring
  · simp only [table, sign]
    ring

theorem small_toss {F G : Sheet Q} (hF : Small F) (hG : Small G) {c : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ 1) : Small (c • F + (1 - c) • G) := by
  intro i j hij
  have h1 := abs_le.1 (hF i j hij)
  have h2 := abs_le.1 (hG i j hij)
  change |c * F i j + (1 - c) * G i j| ≤ 1 / 3
  rw [abs_le]
  constructor <;> nlinarith

theorem chances_toss_one {x y : Way Q} (hx : ChancesOfOne x) (hy : ChancesOfOne y) {c : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) : ChancesOfOne (tossOne c x y) := by
  refine ⟨fun q a => ?_, fun q => ?_⟩
  · exact add_nonneg (mul_nonneg hc (hx.not_below q a))
      (mul_nonneg (by linarith) (hy.not_below q a))
  · simp only [tossOne]
    linear_combination c * hx.add_up q + (1 - c) * hy.add_up q

theorem chances_toss_two {s t : Both Q} (hs : ChancesOfTwo s) (ht : ChancesOfTwo t) {c : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) : ChancesOfTwo (toss c s t) := by
  refine ⟨fun p a q b => ?_, fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩
  · exact add_nonneg (mul_nonneg hc (hs.not_below p a q b))
      (mul_nonneg (by linarith) (ht.not_below p a q b))
  · simp only [toss]
    linear_combination c * hs.add_up p q + (1 - c) * ht.add_up p q
  · simp only [toss]
    linear_combination c * hs.one_by_itself p a q r + (1 - c) * ht.one_by_itself p a q r
  · simp only [toss]
    linear_combination c * hs.other_by_itself q b p r + (1 - c) * ht.other_by_itself q b p r

theorem chances_onTheirOwn {x y : Way Q} (hx : ChancesOfOne x) (hy : ChancesOfOne y) :
    ChancesOfTwo (onTheirOwn x y) := by
  refine ⟨fun p a q b => mul_nonneg (hx.not_below p a) (hy.not_below q b), fun p q => ?_,
    fun p a q r => ?_, fun q b p r => ?_⟩
  · simp only [onTheirOwn]
    linear_combination (y q true + y q false) * hx.add_up p + hy.add_up q
  · simp only [onTheirOwn]
    linear_combination x p a * hy.add_up q - x p a * hy.add_up r
  · simp only [onTheirOwn]
    linear_combination y q b * hx.add_up p - y q b * hx.add_up r

theorem chances_trade {s : Both Q} (hs : ChancesOfTwo s) : ChancesOfTwo (trade s) := by
  refine ⟨fun p a q b => hs.not_below q b p a, fun p q => ?_, fun p a q r => ?_,
    fun q b p r => ?_⟩
  · have h1 := hs.add_up q p
    simp only [trade]
    linarith
  · exact hs.other_by_itself p a q r
  · exact hs.one_by_itself q b p r

/-- **The world of small leanings.** One thing can be in each way in which no leaning is larger
than a sixth. Two can be in each way in which no leaning and no match is larger than a third,
neither before the step nor after it. The step does with the sheets what `T` does. -/
noncomputable def smallWorld (T : Sheet Q →ₗ[ℝ] Sheet Q) : World Q where
  one := {x | ChancesOfOne x ∧ ∀ q, |leaning x q| ≤ 1 / 6}
  two := {s | ChancesOfTwo s ∧ Small (sheet s) ∧ Small (T (sheet s))}
  step s := table (T (sheet s))

theorem smallWorld_demands {T : Sheet Q →ₗ[ℝ] Sheet Q} (h1 : ∀ F, T (T F) = turn F)
    (h2 : ∀ F, turn F = F → T F = F) (h3 : ∀ F, T F none none = F none none)
    (h4 : ∀ F M, (∀ i j, |F i j - F j i| ≤ M) → ∀ i j, |T F i j - (F i j + F j i) / 2| ≤ M / 2) :
    ∀ i, i ≠ 4 → Demand (smallWorld T) i := by
  have hpair : ∀ x ∈ (smallWorld T).one, ∀ y ∈ (smallWorld T).one, ∀ i j, i ≠ none ∨ j ≠ none →
      |pair (row (leaning x)) (row (leaning y)) i j| ≤ 1 / 6 := by
    intro x hx y hy i j hij
    cases i with
    | none =>
      cases j with
      | none => simp at hij
      | some q => simpa [pair, row] using hy.2 q
    | some p =>
      cases j with
      | none => simpa [pair, row] using hx.2 p
      | some q =>
        simp only [pair, row, abs_mul]
        have h5 := hx.2 p
        have h6 := hy.2 q
        have h7 := abs_nonneg (leaning x p)
        have h8 := abs_nonneg (leaning y q)
        nlinarith
  have hown : Demand (smallWorld T) 3 := by
    intro x hx y hy
    have h5 := hpair x hx y hy
    refine ⟨chances_onTheirOwn hx.1 hy.1, ?_, ?_⟩
    · rw [sheet_onTheirOwn hx.1 hy.1]
      exact fun i j hij => (h5 i j hij).trans (by norm_num)
    · rw [sheet_onTheirOwn hx.1 hy.1]
      intro i j hij
      have h6 := h4 (pair (row (leaning x)) (row (leaning y))) (1 / 3) (fun i j => by
        by_cases h7 : i ≠ none ∨ j ≠ none
        · have h8 := abs_le.1 (h5 i j h7)
          have h9 := abs_le.1 (h5 j i h7.symm)
          rw [abs_le]
          constructor <;> linarith
        · rw [not_or, not_not, not_not] at h7
          rw [h7.1, h7.2, sub_self, abs_zero]
          norm_num) i j
      have h8 := abs_le.1 (h5 i j hij)
      have h9 := abs_le.1 (h5 j i hij.symm)
      have h10 := abs_le.1 h6
      rw [abs_le]
      constructor <;> linarith
  have hnone : ∀ s : Both Q, T (sheet s) none none = 1 := fun s => h3 (sheet s)
  intro i hi
  match i with
  | 0 => exact ⟨fun x hx => hx.1, fun s hs => hs.1⟩
  | 1 =>
    refine ⟨fun x hx y hy c hc hc' => ⟨chances_toss_one hx.1 hy.1 hc hc', fun q => ?_⟩,
      fun s hs t ht c hc hc' => ⟨⟨chances_toss_two hs.1 ht.1 hc hc', ?_, ?_⟩, ?_⟩⟩
    · have h5 := abs_le.1 (hx.2 q)
      have h6 := abs_le.1 (hy.2 q)
      rw [leaning_toss]
      change |c * leaning x q + (1 - c) * leaning y q| ≤ 1 / 6
      rw [abs_le]
      constructor <;> nlinarith
    · rw [sheet_toss]
      exact small_toss hs.2.1 ht.2.1 hc hc'
    · rw [sheet_toss, map_add, map_smul, map_smul]
      exact small_toss hs.2.2 ht.2.2 hc hc'
    · change table (T (sheet (toss c s t))) = _
      rw [sheet_toss, map_add, map_smul, map_smul, table_toss]
      rfl
  | 2 =>
    classical
    intro q
    let x : Way Q := fun p a => if p = q then (if a = true then 7 / 12 else 5 / 12) else 1 / 2
    let y : Way Q := fun _ _ => 1 / 2
    refine ⟨x, ⟨⟨fun p a => ?_, fun p => ?_⟩, fun p => ?_⟩, y, ⟨⟨fun p a => ?_, fun p => ?_⟩,
      fun p => ?_⟩, fun h => ?_, fun p hp => ?_⟩
    · simp only [x]
      split_ifs <;> norm_num
    · by_cases hp : p = q <;> simp [x, hp] <;> norm_num
    · by_cases hp : p = q
      · simp only [leaning, x, hp]
        norm_num [abs_le]
      · simp only [leaning, x, hp]
        norm_num
    · simp only [y]
      norm_num
    · simp only [y]
      norm_num
    · simp only [leaning, y]
      norm_num
    · have h5 := congrFun h true
      simp only [x, y] at h5
      norm_num at h5
    · funext a
      simp only [x, y, hp, ite_false]
  | 3 => exact hown
  | 4 => exact absurd rfl hi
  | 5 =>
    intro s hs
    have h5 : sheet ((smallWorld T).step s) = T (sheet s) := sheet_table (hnone s)
    refine ⟨chances_of_small hs.2.2, ?_, ?_⟩
    · rw [h5]
      exact hs.2.2
    · rw [h5, h1]
      exact fun i j hij => hs.2.1 j i hij.symm
  | 6 =>
    intro s hs
    change table (T (sheet (table (T (sheet s))))) = trade s
    rw [sheet_table (hnone s), h1, ← sheet_trade, table_sheet (chances_trade hs.1)]
  | 7 =>
    intro x hx
    change table (T (sheet (onTheirOwn x x))) = onTheirOwn x x
    rw [h2, table_sheet (chances_onTheirOwn hx.1 hx.1)]
    rw [sheet_onTheirOwn hx.1 hx.1]
    funext i j
    simp only [turn_apply, pair]
    ring
  | 8 =>
    intro x hx
    refine ⟨⟨fun q a => hx.1.not_below q (!a), fun q => ?_⟩, fun q => ?_⟩
    · have h5 := hx.1.add_up q
      simp only [otherNames, Bool.not_true, Bool.not_false]
      linarith
    · rw [leaning_otherNames, Pi.neg_apply, abs_neg]
      exact hx.2 q

end World_

open World_ in
/-- **What is left without *still a thing*.** Take a finite list of questions, not empty. There is
a world with these questions that meets all demands but *still a thing* exactly when the number of
the questions leaves nought or three when it is divided by four. So without this demand there can
be three questions, four, seven, eight, eleven, twelve and so on, and no other number. -/
theorem all_but_still_a_thing (Q : Type) [Fintype Q] [Nonempty Q] :
    (∃ W : World Q, ∀ i, i ≠ 4 → Demand W i) ↔
      (Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 3) := by
  constructor
  · rintro ⟨W, h⟩
    refine questions_by_fours Q W fun i hi => h i ?_
    rintro rfl
    exact hi (by simp)
  · intro h
    obtain ⟨T, h1, h2, h3, h4⟩ := map_by_fours Q h
    exact ⟨smallWorld T, smallWorld_demands h1 h2 h3 h4⟩

/-- **One of the nine cases of claim D.** There is a world with four questions that meets all
demands but *still a thing*. So it is not as in B, and this demand cannot go. -/
theorem still_a_thing_cannot_go : ∃ (n : ℕ) (W : World (Fin (n + 1))),
    (∀ j, j ≠ 4 → Demand W j) ∧ ¬(n + 1 = 3 ∧ QuantumBitsHalfTraded W) := by
  obtain ⟨W, h⟩ := (all_but_still_a_thing (Fin 4)).2 (Or.inl (by simp))
  exact ⟨3, W, h, fun h1 => by simp at h1⟩

/-! ## Beyond: why the number of steps has to be even -/

open World_ in
/-- **An odd number of steps tells nothing.** Whatever the list of questions is, there is a world
that meets all demands but *two steps are the trade*, and in which each odd number of steps is the
trade. In it one thing can be in each way in which its answers come by chance, two can be in each
way in which theirs do, and a step is the trade itself. So in `any_even_number` the word *even*
cannot go. -/
theorem an_odd_number_tells_nothing (Q : Type*) :
    ∃ W : World Q, (∀ i, i ≠ 6 → Demand W i) ∧
      ∀ k, ∀ s ∈ W.two, (W.step^[2 * k + 1]) s = trade s := by
  classical
  refine ⟨⟨{x | ChancesOfOne x}, {s | ChancesOfTwo s}, trade⟩, fun i hi => ?_, fun k s _ => ?_⟩
  · match i with
    | 0 => exact ⟨fun _ hx => hx, fun _ hs => hs⟩
    | 1 =>
      exact ⟨fun x hx y hy c hc hc' => chances_toss_one hx hy hc hc',
        fun s hs t ht c hc hc' => ⟨chances_toss_two hs ht hc hc', rfl⟩⟩
    | 2 =>
      intro q
      refine ⟨fun _ _ => 1 / 2, ⟨fun _ _ => by norm_num, fun _ => by norm_num⟩,
        fun p a => if p = q then (if a then 1 else 0) else 1 / 2, ⟨fun p a => ?_, fun p => ?_⟩,
        fun h => ?_, fun p hp => ?_⟩
      · split_ifs <;> norm_num
      · by_cases hp : p = q <;> norm_num [hp]
      · have h1 := congrFun h true
        norm_num at h1
      · funext a
        simp [hp]
    | 3 => exact fun x hx y hy => chances_onTheirOwn hx hy
    | 4 =>
      intro s hs q b hb
      have h1 : 0 ≤ otherSays s q b := add_nonneg (hs.not_below _ _ _ _) (hs.not_below _ _ _ _)
      refine ⟨fun p a => div_nonneg (hs.not_below p a q b) h1, fun p => ?_⟩
      have h2 : s p true q b + s p false q b = otherSays s q b := hs.other_by_itself q b p q
      simp only [onceHeard]
      rw [← add_div, h2, div_self hb]
    | 5 => exact fun s hs => chances_trade hs
    | 6 => exact absurd rfl hi
    | 7 =>
      intro x _
      funext p a q b
      exact mul_comm _ _
    | 8 =>
      exact fun x hx => ⟨fun q a => hx.not_below q (!a), fun q =>
        (add_comm _ _).trans (hx.add_up q)⟩
  · have h1 : Function.Involutive (trade : Both Q → Both Q) := fun _ => rfl
    exact congrFun (h1.iterate_two_mul_add_one k) s
/-! ## Beyond: the demands do not tell which ways of two there are -/

namespace World_

/-! ### A world that meets all nine demands, with more ways of two than two quantum bits have -/

/-- Half a trade, the one way round, as a linear map of sheets. -/
noncomputable def halfMap : Sheet (Fin 3) →ₗ[ℝ] Sheet (Fin 3) where
  toFun F := halfTrade 1 F
  map_add' F G := by
    funext i j
    cases i <;> cases j <;> simp only [halfTrade, crossed, Pi.add_apply]
    · ring
    · ring
    · ring
    · split_ifs <;> ring
  map_smul' c F := by
    funext i j
    cases i <;> cases j <;>
      simp only [halfTrade, crossed, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · ring
    · ring
    · ring
    · split_ifs <;> ring

theorem halfMap_apply (F : Sheet (Fin 3)) : halfMap F = halfTrade 1 F := rfl

theorem halfMap_twice (F : Sheet (Fin 3)) : halfMap (halfMap F) = turn F := by
  funext i j
  rw [halfMap_apply, halfMap_apply, turn_apply]
  cases i with
  | none =>
    cases j with
    | none => simp [halfTrade, crossed]
    | some j => fin_cases j <;> simp [halfTrade, crossed] <;> ring
  | some i =>
    cases j with
    | none => fin_cases i <;> simp [halfTrade, crossed] <;> ring
    | some j => fin_cases i <;> fin_cases j <;> simp [halfTrade, crossed] <;> ring

theorem halfMap_turn (F : Sheet (Fin 3)) : halfMap (turn F) = turn (halfMap F) := by
  rw [← halfMap_twice, ← halfMap_twice]

theorem halfMap_of_same {F : Sheet (Fin 3)} (h : turn F = F) : halfMap F = F := by
  funext i j
  have h1 := crossed_of_odd_part F i j
  have h2 : crossed (F - turn F) i j = 0 := by
    rw [h, sub_self]
    cases i <;> cases j <;> simp [crossed]
  have h3 : F j i = F i j := congrFun (congrFun h i) j
  change (F i j + F j i) / 2 + 1 * crossed F i j / 2 = F i j
  rw [h3]
  linarith

/-- After each answer of the other, the one is in the ball. -/
def InBall (F : Sheet (Fin 3)) : Prop :=
  ∀ q b, 0 ≤ 1 + sign b * F none (some q) ∧
    ∑ p, (F (some p) none + sign b * F (some p) (some q)) ^ 2 ≤
      (1 + sign b * F none (some q)) ^ 2

/-- Two vectors are given, each not longer than a number. Then no mixture of them is longer than
the mixture of the numbers. -/
theorem mixture_not_longer {u w : Fin 3 → ℝ} {t r c d : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hu : ∑ p, u p ^ 2 ≤ t ^ 2) (hw : ∑ p, w p ^ 2 ≤ r ^ 2) :
    ∑ p, (c * u p + d * w p) ^ 2 ≤ (c * t + d * r) ^ 2 := by
  have h1 : ∑ p, u p * w p ≤ t * r := by
    have h2 : (∑ p, u p * w p) ^ 2 ≤ (t * r) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [mul_pow]
      exact mul_le_mul hu hw (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' h2 (mul_nonneg ht hr)).2
  have h3 : ∑ p, (c * u p + d * w p) ^ 2 =
      c ^ 2 * ∑ p, u p ^ 2 + 2 * (c * d) * ∑ p, u p * w p + d ^ 2 * ∑ p, w p ^ 2 := by
    simp only [Fin.sum_univ_three]
    ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left hu (sq_nonneg c)
  have h5 := mul_le_mul_of_nonneg_left hw (sq_nonneg d)
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hd)
  linarith

theorem inBall_toss {F G : Sheet (Fin 3)} (hF : InBall F) (hG : InBall G) {c : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ 1) : InBall (c • F + (1 - c) • G) := by
  intro q b
  obtain ⟨h1, h2⟩ := hF q b
  obtain ⟨h3, h4⟩ := hG q b
  have hc2 : 0 ≤ 1 - c := by linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : 1 + sign b * (c * F none (some q) + (1 - c) * G none (some q)) =
      c * (1 + sign b * F none (some q)) + (1 - c) * (1 + sign b * G none (some q)) := by ring
  have e2 : ∀ p, c * F (some p) none + (1 - c) * G (some p) none +
      sign b * (c * F (some p) (some q) + (1 - c) * G (some p) (some q)) =
      c * (F (some p) none + sign b * F (some p) (some q)) +
        (1 - c) * (G (some p) none + sign b * G (some p) (some q)) := fun p => by ring
  rw [e1]
  simp only [e2]
  exact ⟨add_nonneg (mul_nonneg hc h1) (mul_nonneg hc2 h3),
    mixture_not_longer h1 h3 hc hc2 h2 h4⟩

theorem inBall_pair {X Y : Fin 3 → ℝ} (hX : ∑ i, X i ^ 2 ≤ 1) (hY : ∑ i, Y i ^ 2 ≤ 1) :
    InBall (pair (row X) (row Y)) := by
  intro q b
  have h1 : Y q ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg (Y i)) (Finset.mem_univ q)).trans hY
  have h2 := abs_le_of_sq_le_sq' (show Y q ^ 2 ≤ 1 ^ 2 by linarith) zero_le_one
  simp only [pair, row, one_mul, mul_one]
  constructor
  · cases b <;> simp only [sign] <;> linarith
  · have h3 : ∑ p, (X p + sign b * (X p * Y q)) ^ 2 = (1 + sign b * Y q) ^ 2 * ∑ p, X p ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h3]
    exact mul_le_of_le_one_right (sq_nonneg _) hX

/-- **The inequality behind it.** Two things, each on its own and each in the ball, take half a
trade. If then the other has answered, the one is in the ball. -/
theorem inBall_half {X Y : Fin 3 → ℝ} (hX : ∑ i, X i ^ 2 ≤ 1) (hY : ∑ i, Y i ^ 2 ≤ 1) :
    InBall (halfMap (pair (row X) (row Y))) := by
  rw [Fin.sum_univ_three] at hX hY
  intro q b
  rw [halfMap_apply]
  -- three numbers of each, in the order beginning with the question asked
  have key : ∀ β a a1 a2 c c1 c2 : ℝ, β * β = 1 → a ^ 2 + a1 ^ 2 + a2 ^ 2 ≤ 1 →
      c ^ 2 + c1 ^ 2 + c2 ^ 2 ≤ 1 →
      0 ≤ 1 + β * ((c + a) / 2 + (a1 * c2 - a2 * c1) / 2) ∧
        ((a + c) / 2 + (a2 * c1 - a1 * c2) / 2 + β * (a * c)) ^ 2 +
          ((a1 + c1) / 2 + (a * c2 - a2 * c) / 2 +
            β * ((a1 * c + a * c1) / 2 + (c2 - a2) / 2)) ^ 2 +
          ((a2 + c2) / 2 + (a1 * c - a * c1) / 2 +
            β * ((a2 * c + a * c2) / 2 + (a1 - c1) / 2)) ^ 2 ≤
        (1 + β * ((c + a) / 2 + (a1 * c2 - a2 * c1) / 2)) ^ 2 := by
    intro β a a1 a2 c c1 c2 hβ h1 h2
    have h3 := mul_nonneg (sq_nonneg (1 + β * c)) (sub_nonneg.2 h1)
    have h4 := mul_nonneg (sq_nonneg (1 + β * a)) (sub_nonneg.2 h2)
    constructor
    · nlinarith [sq_nonneg (1 + β * a), sq_nonneg (1 + β * c), sq_nonneg (a1 + β * c2),
        sq_nonneg (a2 - β * c1)]
    · rcases mul_self_eq_one_iff.1 hβ with rfl | rfl <;> nlinarith
  have hβ : sign b * sign b = 1 := by cases b <;> simp [sign]
  generalize sign b = β at hβ
  fin_cases q
  · obtain ⟨h1, h2⟩ := key β (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2) hβ hX hY
    constructor
    · convert h1 using 1
      simp [halfTrade, crossed, pair, row]
    · rw [Fin.sum_univ_three]
      convert h2 using 1
      · simp [halfTrade, crossed, pair, row]
      · simp [halfTrade, crossed, pair, row]
  · obtain ⟨h1, h2⟩ := key β (X 1) (X 2) (X 0) (Y 1) (Y 2) (Y 0) hβ (by linarith) (by linarith)
    constructor
    · convert h1 using 1
      simp [halfTrade, crossed, pair, row]
    · rw [Fin.sum_univ_three]
      convert h2 using 1
      · simp [halfTrade, crossed, pair, row]
        ring
      · simp [halfTrade, crossed, pair, row]
  · obtain ⟨h1, h2⟩ := key β (X 2) (X 0) (X 1) (Y 2) (Y 0) (Y 1) hβ (by linarith) (by linarith)
    constructor
    · convert h1 using 1
      simp [halfTrade, crossed, pair, row]
    · rw [Fin.sum_univ_three]
      convert h2 using 1
      · simp [halfTrade, crossed, pair, row]
        ring
      · simp [halfTrade, crossed, pair, row]

theorem chances_of_inBall {F : Sheet (Fin 3)} (h : InBall F) : ChancesOfTwo (table F) := by
  refine ⟨fun p a q b => ?_, fun p q => ?_, fun p a q r => ?_, fun q b p r => ?_⟩
  · obtain ⟨h1, h2⟩ := h q b
    have h3 : (F (some p) none + sign b * F (some p) (some q)) ^ 2 ≤
        (1 + sign b * F none (some q)) ^ 2 :=
      (Finset.single_le_sum (f := fun p => (F (some p) none + sign b * F (some p) (some q)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ p)).trans h2
    have h4 := abs_le_of_sq_le_sq' h3 h1
    have h5 : table F p a q b = ((1 + sign b * F none (some q)) +
        sign a * (F (some p) none + sign b * F (some p) (some q))) / 4 := by
      simp only [table]
      ring
    rw [h5]
    generalize 1 + sign b * F none (some q) = t at h1 h4 ⊢
    generalize F (some p) none + sign b * F (some p) (some q) = u at h4 ⊢
    cases a <;> simp only [sign] <;> linarith
  · simp only [table, sign]
    ring
  · simp only [table, sign]
    ring
  · simp only [table, sign]
    ring

/-- After each answer the one is in the ball, whatever steps have been done before. -/
def Roomy (F : Sheet (Fin 3)) : Prop :=
  InBall F ∧ InBall (halfMap F) ∧ InBall (turn F) ∧ InBall (turn (halfMap F))

/-- **A roomy world.** One thing can be in each way in the ball of radius 1. Two can be in each
way in which, whatever steps are done and whatever the other then answers, the one is in the ball.
A step is half a trade. -/
noncomputable def roomyWorld : World (Fin 3) where
  one := {x | ChancesOfOne x ∧ ∑ q, leaning x q ^ 2 ≤ 1}
  two := {s | ChancesOfTwo s ∧ Roomy (sheet s)}
  step s := table (halfMap (sheet s))

theorem roomyWorld_demands : ∀ i, Demand roomyWorld i := by
  have hnone : ∀ s : Both (Fin 3), halfMap (sheet s) none none = 1 := fun s => by
    simp [halfMap_apply, halfTrade, crossed, sheet]
  have hstep : ∀ s : Both (Fin 3), sheet (table (halfMap (sheet s))) = halfMap (sheet s) :=
    fun s => sheet_table (hnone s)
  intro i
  match i with
  | 0 => exact ⟨fun x hx => hx.1, fun s hs => hs.1⟩
  | 1 =>
    refine ⟨fun x hx y hy c hc hc' => ⟨chances_toss_one hx.1 hy.1 hc hc', ?_⟩,
      fun s hs t ht c hc hc' => ⟨⟨chances_toss_two hs.1 ht.1 hc hc', ?_⟩, ?_⟩⟩
    · have h1 := mixture_not_longer zero_le_one zero_le_one hc (sub_nonneg.2 hc')
        (show ∑ q, leaning x q ^ 2 ≤ 1 ^ 2 by simpa using hx.2)
        (show ∑ q, leaning y q ^ 2 ≤ 1 ^ 2 by simpa using hy.2)
      rw [leaning_toss]
      change ∑ q, (c * leaning x q + (1 - c) * leaning y q) ^ 2 ≤ 1
      refine h1.trans (le_of_eq ?_)
      ring
    · obtain ⟨-, a1, a2, a3, a4⟩ := hs
      obtain ⟨-, b1, b2, b3, b4⟩ := ht
      rw [sheet_toss]
      refine ⟨inBall_toss a1 b1 hc hc', ?_, ?_, ?_⟩
      · rw [map_add, map_smul, map_smul]
        exact inBall_toss a2 b2 hc hc'
      · rw [map_add, map_smul, map_smul]
        exact inBall_toss a3 b3 hc hc'
      · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        exact inBall_toss a4 b4 hc hc'
    · change table (halfMap (sheet (toss c s t))) = _
      rw [sheet_toss, map_add, map_smul, map_smul, table_toss]
      rfl
  | 2 =>
    intro q
    let x : Way (Fin 3) := fun p a => if p = q then (if a = true then 1 else 0) else 1 / 2
    let y : Way (Fin 3) := fun _ _ => 1 / 2
    refine ⟨x, ⟨⟨fun p a => ?_, fun p => ?_⟩, ?_⟩, y, ⟨⟨fun p a => ?_, fun p => ?_⟩, ?_⟩,
      fun h => ?_, fun p hp => ?_⟩
    · simp only [x]
      split_ifs <;> norm_num
    · by_cases hp : p = q
      · simp [x, hp]
      · simp only [x, hp, ite_false]
        norm_num
    · have h1 : ∀ p, leaning x p ^ 2 = if p = q then 1 else 0 := by
        intro p
        by_cases hp : p = q <;> simp [leaning, x, hp]
      simp [h1]
    · simp only [y]
      norm_num
    · simp only [y]
      norm_num
    · simp [leaning, y]
    · have h5 := congrFun h true
      simp only [x, y] at h5
      norm_num at h5
    · funext a
      simp only [x, y, hp, ite_false]
  | 3 =>
    intro x hx y hy
    refine ⟨chances_onTheirOwn hx.1 hy.1, ?_⟩
    have h1 : turn (pair (row (leaning x)) (row (leaning y))) =
        pair (row (leaning y)) (row (leaning x)) := by
      funext i j
      simp only [turn_apply, pair]
      ring
    rw [sheet_onTheirOwn hx.1 hy.1]
    refine ⟨inBall_pair hx.2 hy.2, inBall_half hx.2 hy.2, ?_, ?_⟩
    · rw [h1]
      exact inBall_pair hy.2 hx.2
    · rw [← halfMap_turn, h1]
      exact inBall_half hy.2 hx.2
  | 4 =>
    intro s hs q b hb
    have hc := hs.1
    have h1 : 0 < otherSays s q b :=
      lt_of_le_of_ne (add_nonneg (hc.not_below _ _ _ _) (hc.not_below _ _ _ _)) (Ne.symm hb)
    refine ⟨⟨fun p a => div_nonneg (hc.not_below p a q b) h1.le, fun p => ?_⟩, ?_⟩
    · have h2 : s p true q b + s p false q b = otherSays s q b := hc.other_by_itself q b p q
      simp only [onceHeard]
      rw [← add_div, h2, div_self hb]
    · obtain ⟨-, h2⟩ := hs.2.1 q b
      rw [told_otherSays hc] at h2
      simp only [told_onceHeard hc, mul_pow, ← Finset.mul_sum] at h2
      have h3 : 0 < 2 ^ 2 * otherSays s q b ^ 2 := by positivity
      exact (mul_le_iff_le_one_right h3).1 h2
  | 5 =>
    rintro s ⟨-, a1, a2, a3, a4⟩
    refine ⟨chances_of_inBall a2, ?_⟩
    change Roomy (sheet (table (halfMap (sheet s))))
    rw [hstep]
    refine ⟨a2, ?_, a4, ?_⟩
    · rwa [halfMap_twice]
    · rw [halfMap_twice]
      exact a1
  | 6 =>
    intro s hs
    change table (halfMap (sheet (table (halfMap (sheet s))))) = trade s
    rw [hstep, halfMap_twice, ← sheet_trade, table_sheet (chances_trade hs.1)]
  | 7 =>
    intro x hx
    change table (halfMap (sheet (onTheirOwn x x))) = onTheirOwn x x
    rw [halfMap_of_same, table_sheet (chances_onTheirOwn hx.1 hx.1)]
    rw [sheet_onTheirOwn hx.1 hx.1]
    funext i j
    simp only [turn_apply, pair]
    ring
  | 8 =>
    intro x hx
    refine ⟨⟨fun q a => hx.1.not_below q (!a), fun q => ?_⟩, ?_⟩
    · have h5 := hx.1.add_up q
      simp only [otherNames, Bool.not_true, Bool.not_false]
      linarith
    · rw [leaning_otherNames]
      simpa using hx.2

/-! ### What two quantum bits cannot do -/

open scoped Kronecker ComplexOrder Matrix

/-- The three axes of a quantum bit. -/
def axis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The rule for the answer `b` along the axis `q`. -/
noncomputable def answer (q : Fin 3) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ((sign b : ℝ) : ℂ) • axis q)

/-- **Two quantum bits.** How likely it is in the state `ρ` that the one, asked along the axis
`p`, says `a`, and the other, asked along the axis `q`, says `b`. The axes are the same for both.
-/
noncomputable def quantumTable (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Both (Fin 3) :=
  fun p a q b => (ρ * (answer p a ⊗ₖ answer q b)).trace.re

/-- The way in which the two always differ, not yet of length one. -/
def oneless : Fin 2 × Fin 2 → ℂ := fun i =>
  if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0

/-- The six rules for *they differ* add up to the rule *anything*, and twice the rule for the way
in which the two always differ. -/
theorem rules_for_differing :
    ∑ q, (answer q true ⊗ₖ answer q false + answer q false ⊗ₖ answer q true) =
      1 + Matrix.vecMulVec oneless (star oneless) := by
  rw [Fin.sum_univ_three]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [answer, axis, sign, oneless, Matrix.vecMulVec] <;> ring_nf <;>
    simp <;> norm_num

/-- **Two quantum bits asked alike.** Whatever the state of two quantum bits is: if both are asked
along the same axis, for each of three axes at right angles, the three chances that they say
different things add up to one at least. -/
theorem quantum_bits_differ {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) :
    1 ≤ ∑ q, (quantumTable ρ q true q false + quantumTable ρ q false q true) := by
  have h2 : ∑ q, (quantumTable ρ q true q false + quantumTable ρ q false q true) =
      (ρ * ∑ q, (answer q true ⊗ₖ answer q false + answer q false ⊗ₖ answer q true)).trace.re := by
    simp only [quantumTable, Matrix.mul_sum, Matrix.mul_add, Matrix.trace_sum, Matrix.trace_add,
      Complex.re_sum, Complex.add_re]
  rw [h2, rules_for_differing, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, h1,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Complex.add_re, Complex.one_re, dotProduct_comm]
  have h3 := hρ.dotProduct_mulVec_nonneg oneless
  have h4 : 0 ≤ (star oneless ⬝ᵥ (ρ *ᵥ oneless)).re := (Complex.le_def.1 h3).1
  linarith

end World_

open World_ in
open scoped ComplexOrder in
/-- **The demands do not tell which ways of two there are.** There is a world with three questions
that meets all nine demands and in which two things can be in a way in which they always say the
same, whichever one of the three questions both are asked. Two quantum bits, with the same three
axes for both, cannot be in this way, whatever their state is. So whatever the demands tell of one
thing and of a step, they do not tell that two things are no more than two quantum bits. (This
also shows claim C once more: all nine demands can be met at once.) -/
theorem more_than_two_quantum_bits : ∃ W : World (Fin 3), (∀ i, Demand W i) ∧
    ∃ s ∈ W.two, (∀ q, s q true q false = 0 ∧ s q false q true = 0) ∧
      ¬∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧ s = quantumTable ρ := by
  let E : Sheet (Fin 3) := fun i j => if i = j then 1 else 0
  have hagree : ∀ q, table E q true q false = 0 ∧ table E q false q true = 0 := fun q => by
    constructor <;> simp [table, sign, E]
  refine ⟨roomyWorld, roomyWorld_demands, table E, ?_, hagree, ?_⟩
  · have h1 : turn E = E := by
      funext i j
      simp only [turn_apply, E, eq_comm]
    have h2 : halfMap E = E := halfMap_of_same h1
    have h3 : InBall E := by
      intro q b
      constructor
      · simp [E]
      · cases b <;> simp [E, sign]
    refine ⟨chances_of_inBall h3, ?_⟩
    rw [sheet_table (by simp [E])]
    refine ⟨h3, ?_, ?_, ?_⟩
    · rw [h2]
      exact h3
    · rw [h1]
      exact h3
    · rw [h2, h1]
      exact h3
  · rintro ⟨ρ, hρ, htr, hs⟩
    have h1 := quantum_bits_differ hρ htr
    rw [← hs] at h1
    simp only [hagree, add_zero, Finset.sum_const_zero] at h1
    norm_num at h1

end HalfATrade
