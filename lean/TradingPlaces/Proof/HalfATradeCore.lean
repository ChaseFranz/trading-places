import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.Tactic
import TradingPlaces.Proof.HalfATradeJoint

/-!
# Two things can trade places in two equal steps: the core of the proof (part 1)

`HalfATradeJoint.lean` holds the sentence `Core`, at which the two halves of the proof of claim B
meet. This file shows it, word for word:

* `core`: **for each body of leanings and each map of sheets as in `Core` there are three questions,
  the body is a ball in fitting coordinates, and in these the map crosses the differences over on
  odd sheets, one way round or the other.**

And, beside the claims:

* `core_in_any_coordinates`: the map crosses the differences over in whatever coordinates the body
  is the ball.
* `core_just_two`: for one body there are just two such maps on odd sheets, and the one gives the
  opposite of what the other gives.
* `core_either_way`: which way round it is hangs on the coordinates alone: in the mirror it is the
  other way.
* `core_of_hull`: that the body is convex, closed and bounded need not be asked for; without it the
  same holds of its closed convex hull.
* `core_can_be_met`: all that `Core` asks for can be met, with either way round.
* `oddness_is_needed`: that the map takes odd sheets to odd ones cannot be left out.

*The way, in plain words.*

1. *Pairs.* Nought lies inside the body. Through each point of its rim there is a rule that is
   nought there and nowhere below nought on the body, and one of these is extreme: it is not the sum
   of two others of the kind but for its own multiples (`exists_pair`). Such a rule and its point
   are called a pair.
2. *One rule for each pair.* The bound says for a pair that two parts, neither of them below nought
   on the body, add up to a multiple of the extreme rule. So each part is a multiple of it
   (`extremal`, `pair_rule`).
3. *Four rules.* A pair and its opposite together give four rules for the four parts of the map:
   leanings to leanings (`pA`), leanings to matches (`pC`), matches to leanings (`pB`), matches to
   matches (`pE`) (`four_rules`).
4. *Nothing is left over* (`left_over`), *and nothing is lost* (`nothing_lost`). So the point of a
   pair is a linear function of its rule (`partner`).
5. *The ball.* So one and the same form of the second degree is one on the whole rim, and in fitting
   coordinates the body is a ball (`body_is_round`). There each point of the rim makes a pair with
   itself (`pair_at`).
6. *The count.* In the ball the map is given by one number `c`, by leanings `t` that change their
   sign at each swap of two of their three places, and by matches that are made of `c` and of a part
   `r` that changes its sign at each swap of two of its four places (`ball_shape`). That the map
   done twice gives the opposite says how large the squares of `t` are, added up in two ways, and
   the two agree with three places only (`three_places`). Then `r` and `c` are nought, and `t` at
   the three places in turn is one or minus one (`three_form`).
-/

namespace HalfATrade.InsideCore

open Matrix Topology

/-! ## Rows and sheets -/

section Rows

variable {Q : Type}

/-- The leanings `X` with a nought in the place of the one. -/
def nul : (Q → ℝ) →ₗ[ℝ] (Option Q → ℝ) where
  toFun X := fun i => i.elim 0 X
  map_add' X Y := by funext i; cases i <;> simp
  map_smul' c X := by funext i; cases i <;> simp

@[scoped simp] lemma nul_none (X : Q → ℝ) : nul X none = 0 := rfl

@[scoped simp] lemma nul_some (X : Q → ℝ) (q : Q) : nul X (some q) = X q := rfl

@[scoped simp] lemma row_none (X : Q → ℝ) : row X none = 1 := rfl

@[scoped simp] lemma row_some (X : Q → ℝ) (q : Q) : row X (some q) = X q := rfl

@[scoped simp] lemma lessThan_none (n : Q → ℝ) : lessThan n none = 1 := rfl

@[scoped simp] lemma lessThan_some (n : Q → ℝ) (q : Q) : lessThan n (some q) = -n q := rfl

lemma row_eq (X : Q → ℝ) : row X = row 0 + nul X := by
  funext i; cases i <;> simp

/-- `apart` as a map that is linear in each of its two places. -/
def wedge : (Option Q → ℝ) →ₗ[ℝ] (Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ) :=
  LinearMap.mk₂ ℝ apart
    (by intro x y z; funext i j; simp only [apart, Pi.add_apply]; ring)
    (by intro c x y; funext i j; simp only [apart, Pi.smul_apply, smul_eq_mul]; ring)
    (by intro x y z; funext i j; simp only [apart, Pi.add_apply]; ring)
    (by intro c x y; funext i j; simp only [apart, Pi.smul_apply, smul_eq_mul]; ring)

lemma wedge_apply (x y : Option Q → ℝ) : wedge x y = apart x y := rfl

lemma wedge_swap (x y : Option Q → ℝ) : wedge y x = -wedge x y := by
  funext i j; simp only [wedge_apply, apart, Pi.neg_apply]; ring

lemma wedge_self (x : Option Q → ℝ) : wedge x x = 0 := by
  funext i j; simp only [wedge_apply, apart, Pi.zero_apply]; ring

lemma odd_wedge (x y : Option Q → ℝ) : Odd (wedge x y) := by
  intro i j; simp only [wedge_apply, apart]; ring

lemma odd_none_none {F : Option Q → Option Q → ℝ} (h : Odd F) : F none none = 0 := by
  have := h none none; linarith

lemma odd_neg {F : Option Q → Option Q → ℝ} (h : Odd F) : Odd (-F) := by
  intro i j
  have := h i j
  simp only [Pi.neg_apply]; linarith

lemma wedge_rows (X Y : Q → ℝ) : wedge (row X) (row Y) =
    wedge (row 0) (nul Y) - wedge (row 0) (nul X) + wedge (nul X) (nul Y) := by
  rw [row_eq X, row_eq Y]
  simp only [map_add, LinearMap.add_apply, wedge_self, wedge_swap (row 0) (nul X)]
  abel

lemma wedge_row_zero (X : Q → ℝ) : wedge (row X) (row 0) = -wedge (row 0) (nul X) := by
  rw [row_eq X]
  simp only [map_add, LinearMap.add_apply, wedge_self, wedge_swap (row 0) (nul X)]
  abel

variable (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ))

/-- The leanings that `J` makes of the leanings `Y` of the one. -/
def pA : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun Y := fun k => J (wedge (row 0) (nul Y)) none (some k)
  map_add' X Y := by funext k; simp
  map_smul' c X := by funext k; simp

/-- The leanings that `J` makes of `X` and `Y` crossed. -/
def pB : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) →ₗ[ℝ] (Q → ℝ) :=
  LinearMap.mk₂ ℝ (fun X Y k => J (wedge (nul X) (nul Y)) none (some k))
    (by intro X X' Y; funext k; simp)
    (by intro c X Y; funext k; simp)
    (by intro X Y Y'; funext k; simp)
    (by intro c X Y; funext k; simp)

lemma pA_apply (Y : Q → ℝ) (k : Q) : pA J Y k = J (wedge (row 0) (nul Y)) none (some k) := rfl

lemma pB_apply (X Y : Q → ℝ) (k : Q) : pB J X Y k = J (wedge (nul X) (nul Y)) none (some k) := rfl

lemma pB_swap (X Y : Q → ℝ) : pB J Y X = -pB J X Y := by
  funext k
  simp only [pB_apply, Pi.neg_apply]
  rw [wedge_swap, map_neg]; rfl

lemma pB_self (X : Q → ℝ) : pB J X X = 0 := by
  funext k
  simp only [pB_apply, wedge_self, map_zero]; rfl

/-- A sheet that `J` makes of leanings alone, and that holds no matches, holds leanings alone. -/
lemma leanings_alone {J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)}
    (hodd : ∀ F, Odd F → Odd (J F)) {X : Q → ℝ}
    (h : ∀ i k, J (wedge (row 0) (nul X)) (some i) (some k) = 0) :
    J (wedge (row 0) (nul X)) = wedge (row 0) (nul (pA J X)) := by
  have ho := hodd _ (odd_wedge (row 0) (nul X))
  funext i j
  cases i with
  | none =>
    cases j with
    | none => rw [odd_none_none ho]; simp [wedge_apply, apart]
    | some k => simp [wedge_apply, apart, pA_apply]
  | some i =>
    cases j with
    | none => rw [ho (some i) none]; simp [wedge_apply, apart, pA_apply]
    | some k => rw [h]; simp [wedge_apply, apart]

end Rows

/-! ## The four rules for a pair (step 3) -/

section FourRules

variable {Q : Type} [Fintype Q]

/-- The rule that holds for a pair `n`, `X`: read through `lessThan n`, what `J` makes of `X` and
`Y` is one and the same list for all `Y`, but for a factor, and the factor is one less the sum of
the `n q` times the `Y q`. -/
def Rule (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)) (n X : Q → ℝ) : Prop :=
  ∀ Y : Q → ℝ, ∀ j, ∑ i, lessThan n i * J (wedge (row X) (row Y)) i j =
    (1 - n ⬝ᵥ Y) * ∑ i, lessThan n i * J (wedge (row X) (row 0)) i j

/-- The matches that `J` makes of the leanings `Y` of the one, read through `n`. -/
def pC (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)) :
    (Q → ℝ) →ₗ[ℝ] (Q → ℝ) →ₗ[ℝ] (Q → ℝ) :=
  LinearMap.mk₂ ℝ (fun Y n k => ∑ i, n i * J (wedge (row 0) (nul Y)) (some i) (some k))
    (by intro X X' Y; funext k; simp [mul_add, Finset.sum_add_distrib])
    (by intro c X Y; funext k; simp [Finset.mul_sum, mul_left_comm])
    (by intro X Y Y'; funext k; simp [add_mul, Finset.sum_add_distrib])
    (by intro c X Y; funext k; simp [Finset.mul_sum, mul_assoc])

/-- The matches that `J` makes of `X` and `Y` crossed, read through `n`. -/
def pE (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)) (X Y n : Q → ℝ) : Q → ℝ :=
  fun k => ∑ i, n i * J (wedge (nul X) (nul Y)) (some i) (some k)

variable {J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)}

lemma pC_apply (Y n : Q → ℝ) (k : Q) :
    pC J Y n k = ∑ i, n i * J (wedge (row 0) (nul Y)) (some i) (some k) := rfl

lemma pC_swap (hodd : ∀ F, Odd F → Odd (J F)) (Y n m : Q → ℝ) :
    m ⬝ᵥ pC J Y n = -(n ⬝ᵥ pC J Y m) := by
  have h := hodd _ (odd_wedge (row 0) (nul Y))
  simp only [dotProduct, pC_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h (some i) (some k)]; ring

lemma through_none {F : Option Q → Option Q → ℝ} (h : Odd F) (n : Q → ℝ) :
    ∑ i, lessThan n i * F i none = n ⬝ᵥ fun k => F none (some k) := by
  rw [Fintype.sum_option, odd_none_none h, dotProduct]
  simp only [lessThan_some, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h (some k) none]; ring

lemma through_some (F : Option Q → Option Q → ℝ) (n : Q → ℝ) (k : Q) :
    ∑ i, lessThan n i * F i (some k) = F none (some k) - ∑ i, n i * F (some i) (some k) := by
  rw [Fintype.sum_option]
  simp only [lessThan_none, lessThan_some, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

lemma half_rules (hodd : ∀ F, Odd F → Odd (J F)) {n X : Q → ℝ} (h : Rule J n X) (Y : Q → ℝ) :
    n ⬝ᵥ pA J Y + n ⬝ᵥ pB J X Y = (n ⬝ᵥ Y) * (n ⬝ᵥ pA J X) ∧
    ∀ k, pA J Y k + pB J X Y k - pC J Y n k - pE J X Y n k =
      (n ⬝ᵥ Y) * (pA J X k - pC J X n k) := by
  constructor
  · have h1 := h Y none
    rw [through_none (hodd _ (odd_wedge _ _)), through_none (hodd _ (odd_wedge _ _)),
      wedge_rows, wedge_row_zero] at h1
    have e1 : (fun k => J (wedge (row 0) (nul Y) - wedge (row 0) (nul X) +
        wedge (nul X) (nul Y)) none (some k)) = pA J Y - pA J X + pB J X Y := by
      funext k; simp [pA_apply, pB_apply]
    have e2 : (fun k => J (-wedge (row 0) (nul X)) none (some k)) = -pA J X := by
      funext k; simp [pA_apply]
    rw [e1, e2, dotProduct_add, dotProduct_sub, dotProduct_neg] at h1
    linarith
  · intro k
    have h1 := h Y (some k)
    rw [through_some, through_some, wedge_rows, wedge_row_zero] at h1
    have e3 : ∑ i, n i * J (wedge (row 0) (nul Y) - wedge (row 0) (nul X) +
        wedge (nul X) (nul Y)) (some i) (some k) = pC J Y n k - pC J X n k + pE J X Y n k := by
      simp only [pC_apply, pE, map_add, map_sub, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e4 : ∑ i, n i * J (-wedge (row 0) (nul X)) (some i) (some k) = -pC J X n k := by
      simp only [pC_apply, map_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [e3, e4] at h1
    simp only [map_add, map_sub, map_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h1
    simp only [pA_apply, pB_apply]
    linarith

/-- **The four rules.** Let `J` take odd sheets to odd ones, and let the rule hold for `n` with `X`
and for the opposite of `n` with the opposite of `X`. Then the four parts of `J` keep these four
rules, for each `Y`. -/
theorem four_rules (hodd : ∀ F, Odd F → Odd (J F)) {n X : Q → ℝ} (h : Rule J n X)
    (h' : Rule J (-n) (-X)) (Y : Q → ℝ) :
    n ⬝ᵥ pB J X Y = 0 ∧ n ⬝ᵥ pA J Y = (n ⬝ᵥ Y) * (n ⬝ᵥ pA J X) ∧
    pC J Y n = pB J X Y + (n ⬝ᵥ Y) • pC J X n ∧
    pE J X Y n = pA J Y - (n ⬝ᵥ Y) • pA J X := by
  obtain ⟨a1, b1⟩ := half_rules hodd h Y
  obtain ⟨a2, b2⟩ := half_rules hodd h' Y
  have e : pE J (-X) Y (-n) = pE J X Y n := by
    funext k; simp [pE]
  simp only [map_neg, LinearMap.neg_apply, neg_dotProduct, dotProduct_neg, neg_neg] at a2
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · funext k
    have c1 := b1 k
    have c2 := b2 k
    rw [e] at c2
    simp only [map_neg, LinearMap.neg_apply, neg_dotProduct, Pi.neg_apply, neg_neg] at c2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · funext k
    have c1 := b1 k
    have c2 := b2 k
    rw [e] at c2
    simp only [map_neg, LinearMap.neg_apply, neg_dotProduct, Pi.neg_apply, neg_neg] at c2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith

end FourRules

/-! ## The body and its pairs (steps 1 and 2) -/

section Body

variable {Q : Type}

lemma nhds_zero {S : Set (Q → ℝ)} (hc : Convex ℝ S) (hi : (interior S).Nonempty)
    (hs : ∀ X ∈ S, -X ∈ S) : S ∈ 𝓝 (0 : Q → ℝ) := by
  obtain ⟨x, hx⟩ := hi
  have hS : (fun y : Q → ℝ => -y) ⁻¹' S = S := by
    ext y
    constructor
    · intro h; simpa using hs _ h
    · intro h; exact hs _ h
  have hx' : -x ∈ interior S := by
    have h1 : -x ∈ (fun y : Q → ℝ => -y) ⁻¹' interior S := by simpa using hx
    have h2 := preimage_interior_subset_interior_preimage (continuous_neg) h1
    rwa [hS] at h2
  have h := hc.interior hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 : (0 : Q → ℝ) ∈ interior S := by simpa using h
  exact mem_interior_iff_mem_nhds.1 h0

lemma exists_small {S : Set (Q → ℝ)} (h0 : S ∈ 𝓝 (0 : Q → ℝ)) (v : Q → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ S := by
  have h : Filter.Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : ℝ => t • v) := by fun_prop
    simpa using this.tendsto 0
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ S := (h.mono_left nhdsWithin_le_nhds) h0
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨t, ht', ht⟩

/-- Each list but nought is a positive multiple of a point on the rim of `S`. -/
lemma exists_rim [Finite Q] {S : Set (Q → ℝ)} (hc : Convex ℝ S) (hk : IsCompact S)
    (h0 : S ∈ 𝓝 (0 : Q → ℝ)) {Z : Q → ℝ} (hZ : Z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ X ∈ S, X ∉ interior S ∧ Z = r • X ∧ (Z ∈ S ↔ r ≤ 1) := by
  have := Fintype.ofFinite Q
  have hb : Bornology.IsVonNBounded ℝ S := (NormedSpace.isVonNBounded_iff ℝ).2 hk.isBounded
  have hr : 0 < gauge S Z := (gauge_pos (absorbent_nhds_zero h0) hb).2 hZ
  have hcl : closure S = S := hk.isClosed.closure_eq
  have h1 : gauge S ((gauge S Z)⁻¹ • Z) = 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hr.le), smul_eq_mul, inv_mul_cancel₀ hr.ne']
  refine ⟨gauge S Z, hr, (gauge S Z)⁻¹ • Z, ?_, ?_, ?_, ?_⟩
  · have h2 := (gauge_le_one_iff_mem_closure hc h0).1 h1.le
    rwa [hcl] at h2
  · intro h
    have := (gauge_lt_one_iff_mem_interior hc h0).2 h
    linarith
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rw [gauge_le_one_iff_mem_closure hc h0, hcl]

variable [Fintype Q]

lemma dot_self_nonneg (g : Q → ℝ) : 0 ≤ g ⬝ᵥ g := by
  rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma eq_zero_of_nonneg {S : Set (Q → ℝ)} (h0 : S ∈ 𝓝 (0 : Q → ℝ)) {g : Q → ℝ}
    (h : ∀ Z ∈ S, 0 ≤ g ⬝ᵥ Z) : g = 0 := by
  obtain ⟨t, ht, hm⟩ := exists_small h0 (-g)
  have h1 := h _ hm
  rw [dotProduct_smul, dotProduct_neg, smul_eq_mul] at h1
  have h3 : g ⬝ᵥ g = 0 := by
    by_contra hne
    have : 0 < g ⬝ᵥ g := lt_of_le_of_ne (dot_self_nonneg g) (Ne.symm hne)
    nlinarith [mul_pos ht this]
  exact dotProduct_self_eq_zero.1 h3

/-- A list that comes to at most one on the whole ball lies in the ball. -/
lemma self_le_one {m : Q → ℝ} (h : ∀ Z : Q → ℝ, Z ⬝ᵥ Z ≤ 1 → m ⬝ᵥ Z ≤ 1) : m ⬝ᵥ m ≤ 1 := by
  have hself := dot_self_nonneg m
  have hpos : 0 < 1 + m ⬝ᵥ m := by linarith
  have h1 : ((2 / (1 + m ⬝ᵥ m)) • m) ⬝ᵥ ((2 / (1 + m ⬝ᵥ m)) • m) ≤ 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [show 2 / (1 + m ⬝ᵥ m) * (2 / (1 + m ⬝ᵥ m) * m ⬝ᵥ m) =
      4 * (m ⬝ᵥ m) / (1 + m ⬝ᵥ m) ^ 2 by field_simp; ring]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (1 - m ⬝ᵥ m)]
  have h2 := h _ h1
  rw [dotProduct_smul, smul_eq_mul, div_mul_eq_mul_div, div_le_one hpos] at h2
  linarith

lemma continuous_dot (X : Q → ℝ) : Continuous fun n : Q → ℝ => n ⬝ᵥ X := by
  unfold dotProduct; fun_prop

lemma continuous_dot' (n : Q → ℝ) : Continuous fun X : Q → ℝ => n ⬝ᵥ X := by
  unfold dotProduct; fun_prop

/-- The lists `n` for which the sum of the `n q` times the leanings is nowhere above one on `S`. -/
def polar (S : Set (Q → ℝ)) : Set (Q → ℝ) := {n | ∀ Z ∈ S, n ⬝ᵥ Z ≤ 1}

lemma isClosed_polar (S : Set (Q → ℝ)) : IsClosed (polar S) := by
  have : polar S = ⋂ Z ∈ S, {n | n ⬝ᵥ Z ≤ 1} := by
    ext n; simp [polar]
  rw [this]
  exact isClosed_biInter fun Z _ => isClosed_le (continuous_dot Z) continuous_const

/-- **A pair:** an extreme `n` of the polar of `S`, and an `X` in `S` on which it comes to one. -/
structure Pair (S : Set (Q → ℝ)) (n X : Q → ℝ) : Prop where
  ext : n ∈ Set.extremePoints ℝ (polar S)
  mem : X ∈ S
  one : n ⬝ᵥ X = 1

lemma Pair.neg {S : Set (Q → ℝ)} (hs : ∀ X ∈ S, -X ∈ S) {n X : Q → ℝ} (h : Pair S n X) :
    Pair S (-n) (-X) := by
  have hP : ∀ m ∈ polar S, -m ∈ polar S := by
    intro m hm Z hZ
    have := hm _ (hs Z hZ)
    rwa [dotProduct_neg, ← neg_dotProduct] at this
  refine ⟨⟨hP _ h.ext.1, ?_⟩, hs _ h.mem, by rw [neg_dotProduct_neg, h.one]⟩
  intro a ha b hb hab
  have := h.ext.2 (hP a ha) (hP b hb) (by
    obtain ⟨s, t, hs', ht, hst, e⟩ := hab
    refine ⟨s, t, hs', ht, hst, ?_⟩
    rw [smul_neg, smul_neg, ← neg_add, e, neg_neg])
  rw [← this, neg_neg]

lemma ofRow_lessThan (n X : Q → ℝ) : ofRow (lessThan n) (row X) = 1 - n ⬝ᵥ X := by
  rw [ofRow, Fintype.sum_option, dotProduct]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]

lemma linear_eq_dot [DecidableEq Q] (l : (Q → ℝ) →ₗ[ℝ] ℝ) :
    ∀ Y, l Y = (fun q => l (Pi.single q 1)) ⬝ᵥ Y := by
  intro Y
  conv_lhs => rw [← Finset.univ_sum_single Y]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : (Pi.single q (Y q) : Q → ℝ) = Y q • Pi.single q 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

lemma isCompact_polar {S : Set (Q → ℝ)} (h0 : S ∈ 𝓝 (0 : Q → ℝ)) : IsCompact (polar S) := by
  classical
  obtain ⟨r, hr, hS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h0
  refine (isCompact_closedBall (0 : Q → ℝ) (1 / r)).of_isClosed_subset (isClosed_polar S) ?_
  intro n hn
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro q
  have h1 : ∀ s : ℝ, |s| ≤ r → n q * s ≤ 1 := by
    intro s hs
    have hm : (Pi.single q s : Q → ℝ) ∈ S := by
      apply hS
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
      intro p
      by_cases hp : p = q
      · subst hp; simpa using hs
      · simp [Pi.single_eq_of_ne hp, hr.le]
    have := hn _ hm
    simpa using this
  rw [Real.norm_eq_abs, abs_le, le_div_iff₀ hr]
  constructor
  · have := h1 (-r) (by rw [abs_neg, abs_of_pos hr])
    rw [neg_le_iff_add_nonneg, ← sub_nonneg]
    have h2 : n q + 1 / r = (n q * r + 1) / r := by field_simp
    rw [sub_zero, h2]
    apply div_nonneg _ hr.le
    linarith
  · exact h1 r (by rw [abs_of_pos hr])

/-- **Each point of the rim belongs to a pair.** Let `S` be convex with nought inside it. Then for
each point of `S` that does not lie inside `S` there is an extreme `n` of the polar that comes to
one on it. -/
lemma exists_pair {S : Set (Q → ℝ)} (hc : Convex ℝ S)
    (h0 : S ∈ 𝓝 (0 : Q → ℝ)) {X : Q → ℝ} (hX : X ∈ S) (hX' : X ∉ interior S) :
    ∃ n, Pair S n X := by
  classical
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hX'
  have hi : (0 : Q → ℝ) ∈ interior S := mem_interior_iff_mem_nhds.2 h0
  have hpos : 0 < f X := by have := hf 0 hi; simpa using this
  have hl := linear_eq_dot (f : (Q → ℝ) →ₗ[ℝ] ℝ)
  set m : Q → ℝ := fun q => (f : (Q → ℝ) →ₗ[ℝ] ℝ) (Pi.single q 1) with hm
  have hl' : ∀ Z, f Z = m ⬝ᵥ Z := hl
  have hmem : (f X)⁻¹ • m ∈ polar S := by
    have hcl : S ⊆ closure (interior S) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨0, hi⟩]
      exact subset_closure
    have hsub : closure (interior S) ⊆ {Z | m ⬝ᵥ Z ≤ f X} := by
      refine closure_minimal (fun Z hZ => ?_) (isClosed_le (continuous_dot' m) continuous_const)
      have := hf Z hZ
      rw [hl'] at this
      exact this.le
    intro Z hZ
    have h1 : m ⬝ᵥ Z ≤ f X := hsub (hcl hZ)
    rw [smul_dotProduct, smul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
    rwa [inv_mul_cancel₀ hpos.ne'] at h2
  have hone : ((f X)⁻¹ • m) ⬝ᵥ X = 1 := by
    rw [smul_dotProduct, smul_eq_mul, ← hl', inv_mul_cancel₀ hpos.ne']
  have hface : IsExtreme ℝ (polar S) {n ∈ polar S | n ⬝ᵥ X = 1} := by
    refine ⟨fun n hn => hn.1, ?_⟩
    rintro a ha b hb n ⟨_, hn⟩ ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨ha, ?_⟩
    have ha' := ha X hX
    have hb' := hb X hX
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hn
    refine le_antisymm ha' ?_
    by_contra hlt
    push Not at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hs, mul_le_mul_of_nonneg_left hb' ht.le]
  have hcomp : IsCompact {n ∈ polar S | n ⬝ᵥ X = 1} :=
    (isCompact_polar h0).inter_right (isClosed_eq (continuous_dot X) continuous_const)
  obtain ⟨n, hn⟩ := hcomp.extremePoints_nonempty ⟨_, hmem, hone⟩
  exact ⟨n, hface.extremePoints_subset_extremePoints hn, hX, hn.1.2⟩

/-- The extreme lists that belong to pairs span everything. -/
lemma eq_zero_of_pairs {S : Set (Q → ℝ)} (hc : Convex ℝ S) (hk : IsCompact S)
    (h0 : S ∈ 𝓝 (0 : Q → ℝ)) {Z : Q → ℝ} (h : ∀ n X, Pair S n X → n ⬝ᵥ Z = 0) : Z = 0 := by
  by_contra hZ
  obtain ⟨r, hr, X, hX, hX', e, -⟩ := exists_rim hc hk h0 hZ
  obtain ⟨n, hn⟩ := exists_pair hc h0 hX hX'
  have := h n X hn
  rw [e, dotProduct_smul, hn.one, smul_eq_mul, mul_one] at this
  exact hr.ne' this

/-- **An extreme rule cannot be split.** Let nought lie inside `S`, let `n` be extreme in the polar
of `S`, and let two rules, neither of them below nought on `S`, add up to a multiple of the rule
that belongs to `n`. Then each of the two is a multiple of it. -/
lemma extremal {S : Set (Q → ℝ)} (h0 : S ∈ 𝓝 (0 : Q → ℝ)) {n : Q → ℝ}
    (hn : n ∈ Set.extremePoints ℝ (polar S)) (k a : ℝ) (l : (Q → ℝ) →ₗ[ℝ] ℝ)
    (h1 : ∀ Y ∈ S, 0 ≤ (1 - n ⬝ᵥ Y) * k + (a + l Y))
    (h2 : ∀ Y ∈ S, 0 ≤ (1 - n ⬝ᵥ Y) * k - (a + l Y)) (Y : Q → ℝ) : l Y = -a * (n ⬝ᵥ Y) := by
  classical
  have hz : (0 : Q → ℝ) ∈ S := mem_of_mem_nhds h0
  have hl := linear_eq_dot l
  set m : Q → ℝ := fun q => l (Pi.single q 1) with hm
  have a1 : 0 ≤ k + a := by have := h1 0 hz; simpa using this
  have a2 : 0 ≤ k - a := by have := h2 0 hz; simpa using this
  have g1 : ∀ Z ∈ S, 0 ≤ (k + a) + (m - k • n) ⬝ᵥ Z := by
    intro Z hZ
    have := h1 Z hZ
    rw [hl] at this
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  have g2 : ∀ Z ∈ S, 0 ≤ (k - a) + (-m - k • n) ⬝ᵥ Z := by
    intro Z hZ
    have := h2 Z hZ
    rw [hl] at this
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, neg_dotProduct]
    linarith
  have key : m = (-a) • n := by
    rcases a1.eq_or_lt with e1 | p1
    · have : m - k • n = 0 := eq_zero_of_nonneg h0 fun Z hZ => by
        have := g1 Z hZ; rw [← e1] at this; simpa using this
      have hk : k = -a := by linarith
      rw [← hk]; exact sub_eq_zero.1 this
    · rcases a2.eq_or_lt with e2 | p2
      · have : -m - k • n = 0 := eq_zero_of_nonneg h0 fun Z hZ => by
          have := g2 Z hZ; rw [← e2] at this; simpa using this
        have hk : k = a := by linarith
        have h3 : -m = k • n := sub_eq_zero.1 this
        rw [← hk, neg_smul, ← h3, neg_neg]
      · -- both parts are real: each, divided by its size, is in the polar
        have n1 : (-(k + a)⁻¹) • (m - k • n) ∈ polar S := by
          intro Z hZ
          have := g1 Z hZ
          rw [smul_dotProduct, smul_eq_mul]
          have h3 : -((m - k • n) ⬝ᵥ Z) ≤ k + a := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 a1)
          rw [inv_mul_cancel₀ p1.ne'] at h4
          linarith
        have n2 : (-(k - a)⁻¹) • (-m - k • n) ∈ polar S := by
          intro Z hZ
          have := g2 Z hZ
          rw [smul_dotProduct, smul_eq_mul]
          have h3 : -((-m - k • n) ⬝ᵥ Z) ≤ k - a := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 a2)
          rw [inv_mul_cancel₀ p2.ne'] at h4
          linarith
        have hk : 0 < k := by linarith
        have hseg : n ∈ openSegment ℝ ((-(k + a)⁻¹) • (m - k • n))
            ((-(k - a)⁻¹) • (-m - k • n)) := by
          refine ⟨(k + a) / (2 * k), (k - a) / (2 * k), by positivity, by positivity, ?_, ?_⟩
          · field_simp; ring
          · funext q
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
            field_simp
            ring
        have h5 := hn.2 n1 n2 hseg
        funext q
        have h6 := congrFun h5 q
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h6 ⊢
        field_simp at h6
        linarith
  rw [hl, key, smul_dotProduct, smul_eq_mul]

lemma ofRow_twice [DecidableEq Q] (q : Q) (b : ℝ) (X : Q → ℝ) :
    ofRow (twiceTheChance q b) (row X) = 1 + b * X q := by
  rw [ofRow, Fintype.sum_option]
  simp [twiceTheChance]

lemma ofSheet_twice [DecidableEq Q] (F : Option Q → Option Q → ℝ) (e : Option Q → ℝ) (q : Q)
    (b : ℝ) :
    ofSheet F e (twiceTheChance q b) =
      ∑ i, e i * F i none + b * ∑ i, e i * F i (some q) := by
  rw [ofSheet, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  have : ∀ x : Q, e i * twiceTheChance q b (some x) * F i (some x) =
      if x = q then b * (e i * F i (some q)) else 0 := by
    intro x
    by_cases hx : x = q
    · subst hx; simp [twiceTheChance]; ring
    · simp [twiceTheChance, hx]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [twiceTheChance]

/-- **The bound gives the rule for each pair.** Let there be a question, let nought lie inside `S`,
and let the bound of `Core` hold for `S` and `J`. Then the rule holds for each pair. -/
theorem pair_rule [DecidableEq Q] [Nonempty Q] {S : Set (Q → ℝ)}
    {J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)} (h0 : S ∈ 𝓝 (0 : Q → ℝ))
    (hb : ∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
      b = 1 ∨ b = -1 →
      0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
        ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
        ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b))
    {n X : Q → ℝ} (h : Pair S n X) : Rule J n X := by
  -- what `J` makes of `X` and `Y`, read through `n`: a part that stays and a part linear in `Y`
  let l : Option Q → (Q → ℝ) →ₗ[ℝ] ℝ := fun j =>
    { toFun := fun Y => ∑ i, lessThan n i * J (wedge (row X) (nul Y)) i j
      map_add' := by intro Y Y'; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c Y
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ => by ring }
  let a : Option Q → ℝ := fun j => ∑ i, lessThan n i * J (wedge (row X) (row 0)) i j
  have hG : ∀ Y j, ∑ i, lessThan n i * J (wedge (row X) (row Y)) i j = a j + l j Y := by
    intro Y j
    rw [row_eq Y]
    simp only [a, l, LinearMap.coe_mk, AddHom.coe_mk, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  have key : ∀ q, ∀ b : ℝ, b = 1 ∨ b = -1 → ∀ Y, l none Y + b * l (some q) Y =
      -(a none + b * a (some q)) * (n ⬝ᵥ Y) := by
    intro q b hbb Y
    refine extremal h0 h.ext (1 + b * X q) (a none + b * a (some q))
      (l none + b • l (some q)) ?_ ?_ Y
    · intro Z hZ
      have h1 := hb X h.mem Z hZ n h.ext.1 q b hbb
      rw [ofRow_lessThan, ofRow_lessThan, ofRow_twice, ofRow_twice, ofSheet_twice, h.one,
        ← wedge_apply, hG, hG] at h1
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith
    · intro Z hZ
      have h1 := hb Z hZ X h.mem n h.ext.1 q b hbb
      rw [ofRow_lessThan, ofRow_lessThan, ofRow_twice, ofRow_twice, ofSheet_twice, h.one,
        ← wedge_apply, wedge_swap (row X) (row Z), map_neg] at h1
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1
      rw [hG, hG] at h1
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith
  intro Y j
  rw [hG]
  change a j + l j Y = (1 - n ⬝ᵥ Y) * a j
  cases j with
  | none =>
    obtain ⟨q⟩ := ‹Nonempty Q›
    have h1 := key q 1 (Or.inl rfl) Y
    have h2 := key q (-1) (Or.inr rfl) Y
    linarith
  | some q =>
    have h1 := key q 1 (Or.inl rfl) Y
    have h2 := key q (-1) (Or.inr rfl) Y
    linarith

end Body

/-! ## Nothing is left over, nothing is lost, and the body is round (steps 4 and 5) -/

section Round

variable {Q : Type} [Fintype Q]
variable {J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)}

/-- If two extreme lists make a pair with one and the same point, the second finds nothing left over
of the first. -/
lemma left_over_same (hodd : ∀ F, Odd F → Odd (J F)) {S : Set (Q → ℝ)}
    (hs : ∀ X ∈ S, -X ∈ S) (hrule : ∀ n X, Pair S n X → Rule J n X) {n1 n2 X1 : Q → ℝ}
    (h1 : Pair S n1 X1) (h2 : Pair S n2 X1) : n2 ⬝ᵥ pC J X1 n1 = 0 := by
  have r1 := four_rules hodd (hrule _ _ h1) (hrule _ _ (h1.neg hs))
  have r2 := four_rules hodd (hrule _ _ h2) (hrule _ _ (h2.neg hs))
  set Y := pC J X1 n1 with hY
  have e1 := (r1 Y).2.2.1
  have e2 := (r2 Y).2.2.1
  have c1 := pC_swap hodd Y n1 n2
  rw [e1, e2, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, (r1 Y).1,
    (r2 Y).1, pC_swap hodd X1 n2 n1, ← hY] at c1
  have c2 : n1 ⬝ᵥ Y = 0 := by
    have := pC_swap hodd X1 n1 n1
    rw [← hY] at this; linarith
  rw [c2] at c1
  simp only [smul_eq_mul, zero_mul, zero_add, mul_neg, neg_neg] at c1
  exact mul_self_eq_zero.1 c1.symm

/-- **Nothing is left over.** Let `S` be convex and compact, with nought inside it and with the
opposite of each of its lists; let `J` take odd sheets to odd ones, and let the rule hold for each
pair. Then for each pair the matches that `J` makes of its point, read through its extreme list, are
nought. -/
lemma left_over (hodd : ∀ F, Odd F → Odd (J F)) {S : Set (Q → ℝ)} (hc : Convex ℝ S)
    (hk : IsCompact S) (h0 : S ∈ 𝓝 (0 : Q → ℝ)) (hs : ∀ X ∈ S, -X ∈ S)
    (hrule : ∀ n X, Pair S n X → Rule J n X) {n1 X1 : Q → ℝ} (h1 : Pair S n1 X1) :
    pC J X1 n1 = 0 := by
  refine eq_zero_of_pairs hc hk h0 fun n2 X2 h2 => ?_
  have r1 := four_rules hodd (hrule _ _ h1) (hrule _ _ (h1.neg hs))
  have r2 := four_rules hodd (hrule _ _ h2) (hrule _ _ (h2.neg hs))
  have star : ∀ Y, n2 ⬝ᵥ pB J X1 Y + (n1 ⬝ᵥ Y) * (n2 ⬝ᵥ pC J X1 n1) +
      (n1 ⬝ᵥ pB J X2 Y + (n2 ⬝ᵥ Y) * (n1 ⬝ᵥ pC J X2 n2)) = 0 := by
    intro Y
    have c1 := pC_swap hodd Y n1 n2
    rw [(r1 Y).2.2.1, (r2 Y).2.2.1, dotProduct_add, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at c1
    linarith
  have s1 := star X1
  have s2 := star X2
  rw [pB_self, pB_swap J X1 X2, dotProduct_neg, (r1 X2).1, h1.one, dotProduct_zero] at s1
  rw [pB_self, pB_swap J X2 X1, dotProduct_neg, (r2 X1).1, h2.one, dotProduct_zero] at s2
  set s := n2 ⬝ᵥ pC J X1 n1 with hsdef
  set s' := n1 ⬝ᵥ pC J X2 n2
  have b1 : n2 ⬝ᵥ X1 ≤ 1 := h2.ext.1 _ h1.mem
  have b2 : -1 ≤ n2 ⬝ᵥ X1 := by
    have := h2.ext.1 _ (hs _ h1.mem)
    rw [dotProduct_neg] at this; linarith
  have b3 : n1 ⬝ᵥ X2 ≤ 1 := h1.ext.1 _ h2.mem
  have b4 : -1 ≤ n1 ⬝ᵥ X2 := by
    have := h1.ext.1 _ (hs _ h2.mem)
    rw [dotProduct_neg] at this; linarith
  by_contra hne
  have prod : (n2 ⬝ᵥ X1) * (n1 ⬝ᵥ X2) = 1 := by
    have : s * (1 - (n2 ⬝ᵥ X1) * (n1 ⬝ᵥ X2)) = 0 := by
      have e : s' = -((n1 ⬝ᵥ X2) * s) := by linarith
      rw [e] at s1
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  have cases : n2 ⬝ᵥ X1 = 1 ∨ n2 ⬝ᵥ X1 = -1 := by
    by_cases hpos : 0 ≤ n2 ⬝ᵥ X1
    · left; nlinarith
    · right; push Not at hpos; nlinarith
  rcases cases with h | h
  · exact hne (left_over_same hodd hs hrule h1 ⟨h2.ext, h1.mem, h⟩)
  · have h3 : Pair S (-n2) X1 := ⟨(h2.neg hs).ext, h1.mem, by rw [neg_dotProduct, h, neg_neg]⟩
    have := left_over_same hodd hs hrule h1 h3
    rw [neg_dotProduct] at this
    exact hne (by linarith)

/-- **Nothing is lost.** Let `S` be convex and compact, with nought inside it and with the opposite
of each of its lists; let `J` take odd sheets to odd ones and, done twice, give the opposite of each
odd sheet; and let the rule hold for each pair. Then leanings that give nothing when they are
crossed with others are nought. -/
lemma nothing_lost (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    {S : Set (Q → ℝ)} (hc : Convex ℝ S)
    (hk : IsCompact S) (h0 : S ∈ 𝓝 (0 : Q → ℝ)) (hs : ∀ X ∈ S, -X ∈ S)
    (hrule : ∀ n X, Pair S n X → Rule J n X) {X0 : Q → ℝ} (h : pB J X0 = 0) : X0 = 0 := by
  have hC : ∀ n X, Pair S n X → pC J X0 n = 0 := by
    intro n X hp
    have r := (four_rules hodd (hrule _ _ hp) (hrule _ _ (hp.neg hs)) X0).2.2.1
    rw [r, left_over hodd hc hk h0 hs hrule hp, pB_swap, h]
    simp
  have hm : ∀ i k, J (wedge (row 0) (nul X0)) (some i) (some k) = 0 := by
    intro i k
    have : (fun i => J (wedge (row 0) (nul X0)) (some i) (some k)) = 0 := by
      refine eq_zero_of_pairs hc hk h0 fun n X hp => ?_
      have := congrFun (hC n X hp) k
      rwa [pC_apply] at this
    exact congrFun this i
  have e1 := leanings_alone hodd hm
  have e2 := hJJ _ (odd_wedge (row 0) (nul X0))
  rw [e1] at e2
  have e3 : pA J (pA J X0) = -X0 := by
    funext k
    have := congrFun (congrFun e2 none) (some k)
    rw [pA_apply, this]
    simp [wedge_apply, apart]
  refine eq_zero_of_pairs hc hk h0 fun n X hp => ?_
  have r := four_rules hodd (hrule _ _ hp) (hrule _ _ (hp.neg hs))
  have r1 := (r (pA J X0)).2.1
  rw [(r X0).2.1, e3, dotProduct_neg] at r1
  have : (n ⬝ᵥ X0) * (1 + (n ⬝ᵥ pA J X) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact h'
  · nlinarith [sq_nonneg (n ⬝ᵥ pA J X)]

/-- **The point of a pair is a linear function of its extreme list,** under what is asked for in
`nothing_lost`. -/
lemma partner (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    {S : Set (Q → ℝ)} (hc : Convex ℝ S)
    (hk : IsCompact S) (h0 : S ∈ 𝓝 (0 : Q → ℝ)) (hs : ∀ X ∈ S, -X ∈ S)
    (hrule : ∀ n X, Pair S n X → Rule J n X) :
    ∃ G : (Q → ℝ) →ₗ[ℝ] (Q → ℝ), ∀ n X, Pair S n X → G n = X := by
  have hker : LinearMap.ker (pB J) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro X hX
    exact nothing_lost hodd hJJ hc hk h0 hs hrule hX
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (pB J) hker
  refine ⟨g ∘ₗ (pC J).flip, fun n X hp => ?_⟩
  have e : (pC J).flip n = pB J X := by
    refine LinearMap.ext fun Y => ?_
    have r := (four_rules hodd (hrule _ _ hp) (hrule _ _ (hp.neg hs)) Y).2.2.1
    rw [LinearMap.flip_apply, r, left_over hodd hc hk h0 hs hrule hp, smul_zero, add_zero]
  rw [LinearMap.comp_apply, e, ← LinearMap.comp_apply, hg, LinearMap.id_apply]

/-- **The body is round.** Let `S` be convex and compact with nought inside it, and let the point of
each pair be one and the same linear function of its extreme list. Then `S` is the ball of radius 1
in fitting coordinates. -/
theorem body_is_round {S : Set (Q → ℝ)} (hc : Convex ℝ S) (hk : IsCompact S)
    (h0 : S ∈ 𝓝 (0 : Q → ℝ)) {G : (Q → ℝ) →ₗ[ℝ] (Q → ℝ)}
    (hG : ∀ n X, Pair S n X → G n = X) :
    ∃ (d : ℕ) (g : (Q → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), S = {Z | ∑ i, g Z i ^ 2 ≤ 1} := by
  have hsurj : Function.Surjective G := by
    intro Z
    by_cases hZ : Z = 0
    · exact ⟨0, by rw [hZ, map_zero]⟩
    · obtain ⟨r, -, X, hX, hX', e, -⟩ := exists_rim hc hk h0 hZ
      obtain ⟨n, hn⟩ := exists_pair hc h0 hX hX'
      exact ⟨r • n, by rw [map_smul, hG n X hn, e]⟩
  have hinj : Function.Injective G := LinearMap.injective_iff_surjective.2 hsurj
  let H : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) := (LinearEquiv.ofBijective G ⟨hinj, hsurj⟩).symm.toLinearMap
  have hH : ∀ n X, Pair S n X → H X = n := by
    intro n X hp
    have : (LinearEquiv.ofBijective G ⟨hinj, hsurj⟩).symm (G n) = n := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rwa [hG n X hp] at this
  let b : LinearMap.BilinMap ℝ (Q → ℝ) ℝ := LinearMap.mk₂ ℝ (fun X Y => H X ⬝ᵥ Y)
    (by intro X X' Y; rw [map_add, add_dotProduct])
    (by intro c X Y; rw [map_smul, smul_dotProduct])
    (by intro X Y Y'; rw [dotProduct_add])
    (by intro c X Y; rw [dotProduct_smul])
  let q : QuadraticForm ℝ (Q → ℝ) := b.toQuadraticMap
  have hq : ∀ Z, q Z = H Z ⬝ᵥ Z := fun Z => rfl
  -- the form of the second degree is above nought, and at most one on the body and nowhere else
  have hval : ∀ Z, Z ≠ 0 → 0 < q Z ∧ (Z ∈ S ↔ q Z ≤ 1) := by
    intro Z hZ
    obtain ⟨r, hr, X, hX, hX', e, hiff⟩ := exists_rim hc hk h0 hZ
    obtain ⟨n, hn⟩ := exists_pair hc h0 hX hX'
    have hqr : q Z = r ^ 2 := by
      rw [hq, e, map_smul, hH n X hn, smul_dotProduct, dotProduct_smul, hn.one]
      simp only [smul_eq_mul, mul_one]; ring
    refine ⟨by rw [hqr]; positivity, ?_⟩
    rw [hiff, hqr]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  obtain ⟨w, hw, ⟨φ⟩⟩ := q.equivalent_one_zero_neg_one_weighted_sum_squared
  have hφ : ∀ Z, q Z = ∑ i, w i * (φ Z i * φ Z i) := by
    intro Z
    rw [← φ.map_app Z, QuadraticMap.weightedSumSquares_apply]
    simp [smul_eq_mul]
  have hw1 : ∀ i, w i = 1 := by
    intro i
    have hne : φ.toLinearEquiv.symm (Pi.single i 1) ≠ 0 := by
      intro h
      have h2 : (Pi.single i 1 : Fin (Module.finrank ℝ (Q → ℝ)) → ℝ) = 0 := by
        have := congrArg φ.toLinearEquiv h
        rwa [LinearEquiv.apply_symm_apply, map_zero] at this
      have := congrFun h2 i
      simp at this
    have h3 := (hval _ hne).1
    have h4 : φ (φ.toLinearEquiv.symm (Pi.single i 1)) = Pi.single i 1 :=
      φ.toLinearEquiv.apply_symm_apply _
    rw [hφ, h4] at h3
    have h5 : ∑ j, w j * ((Pi.single i 1 : Fin (Module.finrank ℝ (Q → ℝ)) → ℝ) j *
        (Pi.single i 1 : Fin (Module.finrank ℝ (Q → ℝ)) → ℝ) j) = w i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h5] at h3
    rcases hw i with h | h | h
    · rw [h] at h3; linarith
    · rw [h] at h3; linarith
    · exact h
  refine ⟨_, φ.toLinearEquiv, ?_⟩
  refine Set.ext fun Z => ?_
  have hsum : ∑ i, φ.toLinearEquiv Z i ^ 2 = q Z := by
    rw [hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw1 i, one_mul, sq]; rfl
  change Z ∈ S ↔ ∑ i, φ.toLinearEquiv Z i ^ 2 ≤ 1
  rw [hsum]
  by_cases hZ : Z = 0
  · rw [hZ]
    simp only [map_zero, zero_le_one, iff_true]
    exact mem_of_mem_nhds h0
  · exact (hval Z hZ).2

end Round

/-! ## Other coordinates -/

section Coordinates

variable {Q R T : Type}

/-- A change of coordinates for the leanings, with the one left as it is. -/
def hat (N : Matrix R Q ℝ) : Matrix (Option R) (Option Q) ℝ :=
  fun i j => i.elim (j.elim 1 fun _ => 0) (fun a => j.elim 0 fun q => N a q)

@[scoped simp] lemma hat_nn (N : Matrix R Q ℝ) : hat N none none = 1 := rfl

@[scoped simp] lemma hat_ns (N : Matrix R Q ℝ) (q : Q) : hat N none (some q) = 0 := rfl

@[scoped simp] lemma hat_sn (N : Matrix R Q ℝ) (a : R) : hat N (some a) none = 0 := rfl

@[scoped simp] lemma hat_ss (N : Matrix R Q ℝ) (a : R) (q : Q) :
    hat N (some a) (some q) = N a q := rfl

lemma hat_one [DecidableEq Q] : hat (1 : Matrix Q Q ℝ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

lemma lessThan_hat [Fintype R] (N : Matrix R Q ℝ) (w : R → ℝ) :
    lessThan w ᵥ* hat N = lessThan (w ᵥ* N) := by
  funext i
  rw [Matrix.vecMul, dotProduct, Fintype.sum_option]
  cases i <;> simp [Matrix.vecMul, dotProduct]

lemma odd_iff (F : Option Q → Option Q → ℝ) : Odd F ↔ (Matrix.of F)ᵀ = -Matrix.of F := by
  constructor
  · intro h; ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]; exact h j i
  · intro h i j
    have := congrFun (congrFun h j) i
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at this

variable [Fintype Q]

lemma hat_mul (N : Matrix R Q ℝ) (M : Matrix Q T ℝ) : hat N * hat M = hat (N * M) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases i <;> cases j <;> simp [Matrix.mul_apply]

lemma hat_row (N : Matrix R Q ℝ) (X : Q → ℝ) : hat N *ᵥ row X = row (N *ᵥ X) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
  cases i <;> simp [Matrix.mulVec, dotProduct]

/-- A sheet in other coordinates, the same ones for both things. -/
def carry (N : Matrix R Q ℝ) : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option R → Option R → ℝ) where
  toFun F := (hat N * Matrix.of F * (hat N)ᵀ : Matrix (Option R) (Option R) ℝ)
  map_add' F F' := by
    have : Matrix.of (F + F') = Matrix.of F + Matrix.of F' := rfl
    rw [this, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c F := by
    have : Matrix.of (c • F) = c • Matrix.of F := rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma carry_def (N : Matrix R Q ℝ) (F : Option Q → Option Q → ℝ) :
    Matrix.of (carry N F) = hat N * Matrix.of F * (hat N)ᵀ := rfl

lemma carry_carry [Fintype R] (M : Matrix T R ℝ) (N : Matrix R Q ℝ)
    (F : Option Q → Option Q → ℝ) : carry M (carry N F) = carry (M * N) F := by
  apply Matrix.of.injective
  rw [carry_def, carry_def, carry_def, ← hat_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

lemma carry_one [DecidableEq Q] (F : Option Q → Option Q → ℝ) :
    carry (1 : Matrix Q Q ℝ) F = F := by
  apply Matrix.of.injective
  rw [carry_def, hat_one]
  simp

lemma carry_odd (N : Matrix R Q ℝ) {F : Option Q → Option Q → ℝ} (h : Odd F) :
    Odd (carry N F) := by
  rw [odd_iff] at h ⊢
  rw [carry_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

lemma carry_wedge (N : Matrix R Q ℝ) (x y : Option Q → ℝ) :
    carry N (wedge x y) = wedge (hat N *ᵥ x) (hat N *ᵥ y) := by
  apply Matrix.of.injective
  have e : ∀ {P : Type} (a b : Option P → ℝ),
      Matrix.of (wedge a b) = Matrix.vecMulVec a b - Matrix.vecMulVec b a := by
    intro P a b; ext i j; simp [wedge_apply, apart, Matrix.vecMulVec_apply]
  rw [carry_def, e, e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.vecMul_transpose]

/-- The two ways of writing a sheet in other coordinates agree. -/
lemma inCoordinates_eq [DecidableEq Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (F : Option Q → Option Q → ℝ) :
    inCoordinates g F = carry (LinearMap.toMatrix' g) F := by
  have hg : ∀ (X : Q → ℝ) (i : Fin 3), g X i = ∑ p, LinearMap.toMatrix' g i p * X p := by
    intro X i
    rw [← LinearMap.toMatrix'_mulVec g X]; rfl
  have hc : ∀ i j, carry (LinearMap.toMatrix' g) F i j = ∑ q, (∑ p,
      hat (LinearMap.toMatrix' g) i p * F p q) * hat (LinearMap.toMatrix' g) j q := by
    intro i j; rfl
  funext i j
  rw [hc]
  cases i with
  | none =>
    cases j with
    | none => simp [inCoordinates, Fintype.sum_option]
    | some j =>
      simp only [inCoordinates, hg, Fintype.sum_option, hat_nn, hat_ns, hat_sn, hat_ss]
      simp [mul_comm]
  | some i =>
    cases j with
    | none =>
      simp only [inCoordinates, hg, Fintype.sum_option, hat_nn, hat_ns, hat_sn, hat_ss]
      simp
    | some j =>
      simp only [inCoordinates, hg, Fintype.sum_option, hat_sn, hat_ss]
      simp only [zero_mul, zero_add, mul_zero, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      ring

variable [Fintype R]

/-- `J` in other coordinates. -/
def moved (N : Matrix R Q ℝ) (M : Matrix Q R ℝ)
    (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)) :
    (Option R → Option R → ℝ) →ₗ[ℝ] (Option R → Option R → ℝ) :=
  carry N ∘ₗ J ∘ₗ carry M

lemma moved_apply (N : Matrix R Q ℝ) (M : Matrix Q R ℝ)
    (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ))
    (F : Option R → Option R → ℝ) : moved N M J F = carry N (J (carry M F)) := rfl

/-- The rule goes along with the change of coordinates. -/
lemma moved_rule [DecidableEq R] {N : Matrix R Q ℝ} {M : Matrix Q R ℝ} (hNM : N * M = 1)
    {J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)} {w v : R → ℝ}
    (h : Rule J (w ᵥ* N) (M *ᵥ v)) : Rule (moved N M J) w v := by
  have through : ∀ (F : Option Q → Option Q → ℝ) (e : Option R → ℝ) (j : Option R),
      ∑ i, e i * carry N F i j = (((e ᵥ* hat N) ᵥ* Matrix.of F) ᵥ* (hat N)ᵀ) j := by
    intro F e j
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← carry_def]
    rfl
  intro Y j
  rw [moved_apply, moved_apply, carry_wedge, carry_wedge, hat_row, hat_row, hat_row, through,
    through, lessThan_hat, Matrix.mulVec_zero]
  have e : lessThan (w ᵥ* N) ᵥ* Matrix.of (J (wedge (row (M *ᵥ v)) (row (M *ᵥ Y)))) =
      (1 - w ⬝ᵥ Y) •
        (lessThan (w ᵥ* N) ᵥ* Matrix.of (J (wedge (row (M *ᵥ v)) (row 0)))) := by
    funext i
    have h1 := h (M *ᵥ Y) i
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at h1
    exact h1
  rw [e, Matrix.smul_vecMul]
  rfl

variable [DecidableEq Q]

/-- **In the ball each point of the rim makes a pair with itself.** Let `S` be convex and compact
with nought inside it, and let it be the ball of radius 1 in the coordinates `g`. Then each list `w`
of length one gives a pair: the rule and the point that are both `w` in these coordinates. -/
lemma pair_at {S : Set (Q → ℝ)} (hc : Convex ℝ S) (hk : IsCompact S)
    (h0 : S ∈ 𝓝 (0 : Q → ℝ)) {d : ℕ} (g : (Q → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (hS : S = {Z | ∑ i, g Z i ^ 2 ≤ 1}) {w : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) :
    Pair S (w ᵥ* LinearMap.toMatrix' g.toLinearMap)
      (LinearMap.toMatrix' g.symm.toLinearMap *ᵥ w) := by
  have hmem : ∀ v : Fin d → ℝ, g.symm v ∈ S ↔ v ⬝ᵥ v ≤ 1 := by
    intro v
    rw [hS, Set.mem_ofPred_eq, LinearEquiv.apply_symm_apply]
    simp only [dotProduct, sq]
  rw [LinearMap.toMatrix'_mulVec]
  change Pair S _ (g.symm w)
  have hX : g.symm w ∈ S := (hmem w).2 hw.le
  have hne : g.symm w ≠ 0 := by
    intro h
    have : w = 0 := by simpa using congrArg g h
    rw [this] at hw; simp at hw
  -- it is on the rim
  have hX' : g.symm w ∉ interior S := by
    obtain ⟨r, hr, X, hXS, hXi, e, hiff⟩ := exists_rim hc hk h0 hne
    have hr1 : r ≤ 1 := hiff.1 hX
    have h1 : g X ⬝ᵥ g X ≤ 1 := (hmem (g X)).1 (by rwa [LinearEquiv.symm_apply_apply])
    have h2 : w = r • g X := by
      have := congrArg g e
      rwa [LinearEquiv.apply_symm_apply, map_smul] at this
    have h3 : r * (r * (g X ⬝ᵥ g X)) = 1 := by
      rw [h2, smul_dotProduct, dotProduct_smul] at hw
      simpa using hw
    have h4 : r = 1 := by
      refine le_antisymm hr1 ?_
      by_contra hlt
      push Not at hlt
      have h5 : r * (g X ⬝ᵥ g X) ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr.le
      nlinarith
    rw [e, h4, one_smul]; exact hXi
  obtain ⟨n, hn⟩ := exists_pair hc h0 hX hX'
  -- in the new coordinates its rule is a list `m`, and `m` is `w`
  let l : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => n ⬝ᵥ g.symm v
      map_add' := by intro a b; rw [map_add, dotProduct_add]
      map_smul' := by intro a b; rw [map_smul, dotProduct_smul]; rfl }
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℝ, ∀ v, n ⬝ᵥ g.symm v = m ⬝ᵥ v := ⟨_, linear_eq_dot l⟩
  have hle : m ⬝ᵥ m ≤ 1 := by
    refine self_le_one fun Z hZ => ?_
    rw [← hm]
    exact hn.ext.1 _ ((hmem Z).2 hZ)
  have hmw : m ⬝ᵥ w = 1 := by rw [← hm]; exact hn.one
  have hsub : (m - w) ⬝ᵥ (m - w) = 0 := by
    have h1 : (m - w) ⬝ᵥ (m - w) = m ⬝ᵥ m - 2 * (m ⬝ᵥ w) + w ⬝ᵥ w := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w m]; ring
    have h2 := dot_self_nonneg (m - w)
    rw [h1, hmw, hw] at h2 ⊢
    linarith
  have hmw' : m = w := sub_eq_zero.1 (dotProduct_self_eq_zero.1 hsub)
  have hnw : n = w ᵥ* LinearMap.toMatrix' g.toLinearMap := by
    refine dotProduct_eq _ _ fun Y => ?_
    rw [← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec, ← hmw']
    change _ = m ⬝ᵥ g Y
    rw [← hm, LinearEquiv.symm_apply_apply]
  rw [← hnw]; exact hn

lemma matrix_forth {d : ℕ} (g : (Q → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    LinearMap.toMatrix' g.toLinearMap * LinearMap.toMatrix' g.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]

lemma matrix_back {d : ℕ} (g : (Q → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    LinearMap.toMatrix' g.symm.toLinearMap * LinearMap.toMatrix' g.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]

/-- What is known of `J` in coordinates `g` in which the body is a ball. -/
lemma in_the_ball {S : Set (Q → ℝ)}
    {J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)}
    (hc : Convex ℝ S) (hk : IsCompact S) (h0 : S ∈ 𝓝 (0 : Q → ℝ))
    (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (hrule : ∀ n X, Pair S n X → Rule J n X) {d : ℕ} (g : (Q → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (hS : S = {Z | ∑ i, g Z i ^ 2 ≤ 1}) :
    ∃ J' : (Option (Fin d) → Option (Fin d) → ℝ) →ₗ[ℝ] (Option (Fin d) → Option (Fin d) → ℝ),
      (∀ F, Odd F → Odd (J' F)) ∧ (∀ F, Odd F → J' (J' F) = -F) ∧
      (∀ w : Fin d → ℝ, w ⬝ᵥ w = 1 → Rule J' w w) ∧
      ∀ F, carry (LinearMap.toMatrix' g.toLinearMap) (J F) =
        J' (carry (LinearMap.toMatrix' g.toLinearMap) F) := by
  refine ⟨moved (LinearMap.toMatrix' g.toLinearMap) (LinearMap.toMatrix' g.symm.toLinearMap) J,
    ?_, ?_, ?_, ?_⟩
  · intro F hF; exact carry_odd _ (hodd _ (carry_odd _ hF))
  · intro F hF
    rw [moved_apply, moved_apply, carry_carry, matrix_back, carry_one, hJJ _ (carry_odd _ hF),
      map_neg, carry_carry, matrix_forth, carry_one]
  · intro w hw
    exact moved_rule (matrix_forth g) (hrule _ _ (pair_at hc hk h0 g hS hw))
  · intro F
    rw [moved_apply, carry_carry, matrix_back, carry_one]

end Coordinates

/-! ## In the ball: the shape of the map (step 7) -/

section Ball

variable {R : Type} [DecidableEq R]

/-- The list that is one in the place `i` and nought in all others. -/
def unit {P : Type} [DecidableEq P] (i : P) : P → ℝ := Pi.single i 1

lemma unit_apply (i k : R) : unit i k = if k = i then (1 : ℝ) else 0 := by
  rw [unit, Pi.single_apply]

lemma nul_unit (i : R) : nul (unit i) = unit (some i) := by
  funext k
  cases k with
  | none => simp [unit_apply]
  | some k => simp [unit_apply]

lemma row_zero : row (0 : R → ℝ) = unit none := by
  funext k
  cases k with
  | none => simp [unit_apply]
  | some k => simp [unit_apply]

/-- What `J` makes of the places `i` and `j` crossed, read at `k` and `l`. -/
def four (J : (Option R → Option R → ℝ) →ₗ[ℝ] (Option R → Option R → ℝ))
    (i j k l : Option R) : ℝ := J (wedge (unit i) (unit j)) k l

variable {J : (Option R → Option R → ℝ) →ₗ[ℝ] (Option R → Option R → ℝ)}

lemma pA_unit (j k : R) : pA J (unit j) k = four J none (some j) none (some k) := by
  rw [pA_apply, row_zero, nul_unit]; rfl

lemma pB_unit (i j k : R) :
    pB J (unit i) (unit j) k = four J (some i) (some j) none (some k) := by
  rw [pB_apply, nul_unit, nul_unit]; rfl

lemma four_swap (i j k l : Option R) : four J j i k l = -four J i j k l := by
  rw [four, wedge_swap, map_neg]; rfl

lemma four_swap' (hodd : ∀ F, Odd F → Odd (J F)) (i j k l : Option R) :
    four J i j l k = -four J i j k l :=
  hodd _ (odd_wedge _ _) l k

lemma four_nn (hodd : ∀ F, Odd F → Odd (J F)) (i j : Option R) : four J i j none none = 0 :=
  odd_none_none (hodd _ (odd_wedge _ _))

/-- **The shape of the map in the ball.** One number `c`, leanings `t` that change their sign at
each swap of two places, and matches that are made of `c` and of a part `r` that changes its sign at
each swap of two places. -/
structure Shape (J : (Option R → Option R → ℝ) →ₗ[ℝ] (Option R → Option R → ℝ))
    (c : ℝ) (t : R → R → R → ℝ) (r : R → R → R → R → ℝ) : Prop where
  A : ∀ j k, four J none (some j) none (some k) = if j = k then c else 0
  B : ∀ i j k, four J (some i) (some j) none (some k) = t i j k
  C : ∀ i j k, four J none (some j) (some i) (some k) = t i j k
  t12 : ∀ i j k, t j i k = -t i j k
  t13 : ∀ i j k, t k j i = -t i j k
  E : ∀ i j k l, four J (some i) (some j) (some k) (some l) =
    c * ((if i = k then 1 else 0) * (if j = l then 1 else 0) -
      (if i = l then 1 else 0) * (if j = k then 1 else 0)) + r i j k l
  r12 : ∀ i j k l, r j i k l = -r i j k l
  r34 : ∀ i j k l, r i j l k = -r i j k l
  r13 : ∀ i j k l, r k j i l = -r i j k l

variable {c : ℝ} {t : R → R → R → ℝ} {r : R → R → R → R → ℝ}

lemma Shape.t_same (h : Shape J c t r) (a b : R) :
    t a a b = 0 ∧ t a b a = 0 ∧ t a b b = 0 := by
  have h1 := h.t12 a a b
  have h2 := h.t13 a b a
  have h3 := h.t12 b a b
  have h4 := h.t13 b a b
  exact ⟨by linarith, by linarith, by linarith⟩

lemma Shape.r_trade (h : Shape J c t r) (i j k l : R) : r k l i j = r i j k l := by
  rw [h.r13 i l k j, h.r12 l i k j, h.r34 l i j k, h.r13 j i l k, h.r12 i j l k, h.r34 i j k l]
  ring

variable [Fintype R]

lemma unit_dot (i : R) (Y : R → ℝ) : unit i ⬝ᵥ Y = Y i := by
  rw [unit, single_dotProduct, one_mul]

lemma pC_unit (j i k : R) :
    pC J (unit j) (unit i) k = four J none (some j) (some i) (some k) := by
  rw [pC_apply, row_zero, nul_unit]
  exact unit_dot i _

lemma pE_unit (i j k l : R) :
    pE J (unit i) (unit j) (unit k) l = four J (some i) (some j) (some k) (some l) := by
  rw [pE, nul_unit, nul_unit]
  exact unit_dot k _

omit [DecidableEq R] in
/-- `pE` for the sum of two lists, taken in both places and scaled by `s`. -/
lemma pE_sum (s : ℝ) (X X' Y : R → ℝ) :
    pE J (s • (X + X')) Y (s • (X + X')) =
      s ^ 2 • (pE J X Y X + pE J X Y X' + (pE J X' Y X + pE J X' Y X')) := by
  funext k
  simp only [pE, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The map in the ball has this shape.** Let there be at least one place, let `J` take odd sheets
to odd ones, and let the rule hold for each list of length one with itself. Then `J` has the shape
above, for some number, some leanings and some matches. -/
theorem ball_shape [Nonempty R] (hodd : ∀ F, Odd F → Odd (J F))
    (hrule : ∀ w : R → ℝ, w ⬝ᵥ w = 1 → Rule J w w) : ∃ c t r, Shape J c t r := by
  -- the four rules for a list of length one
  have R4 : ∀ w : R → ℝ, w ⬝ᵥ w = 1 → ∀ Y, w ⬝ᵥ pB J w Y = 0 ∧
      w ⬝ᵥ pA J Y = (w ⬝ᵥ Y) * (w ⬝ᵥ pA J w) ∧
      pC J Y w = pB J w Y + (w ⬝ᵥ Y) • pC J w w ∧
      pE J w Y w = pA J Y - (w ⬝ᵥ Y) • pA J w := by
    intro w hw Y
    exact four_rules hodd (hrule w hw) (hrule (-w) (by rw [neg_dotProduct_neg, hw])) Y
  -- at one place
  have hu : ∀ i : R, unit i ⬝ᵥ unit i = 1 := by
    intro i; rw [unit_dot, unit_apply]; simp
  have one := fun i => R4 (unit i) (hu i)
  -- at two places at once
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 1 / 2 := ⟨Real.sqrt (1 / 2), Real.sq_sqrt (by norm_num)⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hu2 : ∀ i k : R, i ≠ k → (s • (unit i + unit k)) ⬝ᵥ (s • (unit i + unit k)) = 1 := by
    intro i k h
    rw [smul_dotProduct, dotProduct_smul, add_dotProduct, unit_dot, unit_dot]
    simp only [Pi.add_apply, unit_apply, h, h.symm, ite_true, ite_false, smul_eq_mul]
    linear_combination 2 * hs
  have two := fun i k (h : i ≠ k) => R4 _ (hu2 i k h)
  -- the number
  have a1 : ∀ i Y, pA J Y i = Y i * pA J (unit i) i := by
    intro i Y
    have := (one i Y).2.1
    rwa [unit_dot, unit_dot, unit_dot] at this
  have a2 : ∀ i k, i ≠ k → pA J (unit k) i = 0 := by
    intro i k h
    rw [a1, unit_apply]; simp [h]
  have a3 : ∀ i k, pA J (unit i) i = pA J (unit k) k := by
    intro i k
    by_cases h : i = k
    · rw [h]
    · have h1 := (two i k h (unit i)).2.1
      simp only [smul_dotProduct, add_dotProduct, unit_dot, map_smul, map_add,
        dotProduct_smul, dotProduct_add, smul_eq_mul, a2 i k h, a2 k i (Ne.symm h),
        unit_apply, ite_true, ite_false, Ne.symm h] at h1
      have h2 : s * (pA J (unit i) i - s ^ 2 * (pA J (unit i) i + pA J (unit k) k)) = 0 := by
        linear_combination h1
      rw [hs] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hs0
      · linarith
  obtain ⟨o⟩ := ‹Nonempty R›
  set c : ℝ := pA J (unit o) o with hc
  have a4 : ∀ j k, pA J (unit j) k = if j = k then c else 0 := by
    intro j k
    by_cases h : j = k
    · subst h; rw [a3 j o]; simp [hc]
    · rw [a2 k j (Ne.symm h)]; simp [h]
  -- the leanings
  have b1 : ∀ i j k, pB J (unit j) (unit i) k = -pB J (unit i) (unit j) k := by
    intro i j k; rw [pB_swap]; rfl
  have b0 : ∀ i Y, pB J (unit i) Y i = 0 := by
    intro i Y
    have := (one i Y).1
    rwa [unit_dot] at this
  have b2 : ∀ i j k, pB J (unit k) (unit j) i = -pB J (unit i) (unit j) k := by
    intro i j k
    by_cases h : i = k
    · subst h; rw [b0]; simp
    · have h1 := (two i k h (unit j)).1
      simp only [smul_dotProduct, add_dotProduct, unit_dot, map_smul, map_add,
        LinearMap.smul_apply, LinearMap.add_apply, dotProduct_smul, dotProduct_add,
        smul_eq_mul, b0] at h1
      have h2 : s ^ 2 * (pB J (unit i) (unit j) k + pB J (unit k) (unit j) i) = 0 := by
        linear_combination h1
      rw [hs] at h2
      linarith
  -- nothing is left over: in the ball this comes out by itself
  have d0 : ∀ i, pC J (unit i) (unit i) i = 0 := by
    intro i
    have := pC_swap hodd (unit i) (unit i) (unit i)
    rw [unit_dot] at this; linarith
  have d1 : ∀ i j, i ≠ j → pC J (unit j) (unit i) = pB J (unit i) (unit j) := by
    intro i j h
    rw [(one i (unit j)).2.2.1, unit_dot, unit_apply]
    simp [h]
  have d2 : ∀ i k, i ≠ k → pC J (unit k) (unit k) = pC J (unit i) (unit i) := by
    intro i k h
    have h1 := (two i k h (unit k - unit i)).2.2.1
    have h0 : (s • (unit i + unit k)) ⬝ᵥ (unit k - unit i) = 0 := by
      rw [smul_dotProduct, add_dotProduct, unit_dot, unit_dot]
      simp [unit_apply, h, Ne.symm h]
    rw [h0, zero_smul, add_zero] at h1
    funext l
    have h2 := congrFun h1 l
    simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, pB_self,
      Pi.zero_apply, d1 i k h, d1 k i (Ne.symm h), b1 i k l] at h2
    have h3 : s * (pC J (unit k) (unit k) l - pC J (unit i) (unit i) l) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hs0
    · linarith
  have d3 : ∀ i, pC J (unit i) (unit i) = 0 := by
    intro i
    funext k
    by_cases h : i = k
    · subst h; exact d0 i
    · rw [← d2 i k h]; exact d0 k
  have d4 : ∀ i j, pC J (unit j) (unit i) = pB J (unit i) (unit j) := by
    intro i j
    rw [(one i (unit j)).2.2.1, d3, smul_zero, add_zero]
  -- the matches
  have e1 : ∀ i j l, pE J (unit i) (unit j) (unit i) l =
      (if j = l then c else 0) - (if i = j then 1 else 0) * (if i = l then c else 0) := by
    intro i j l
    have := congrFun (one i (unit j)).2.2.2 l
    rw [this, Pi.sub_apply, Pi.smul_apply, unit_dot, unit_apply, a4, a4, smul_eq_mul]
  have e2 : ∀ i j k l, i ≠ k → pE J (unit i) (unit j) (unit k) l +
      pE J (unit k) (unit j) (unit i) l =
      -((if i = j then 1 else 0) * (if k = l then c else 0) +
        (if k = j then 1 else 0) * (if i = l then c else 0)) := by
    intro i j k l h
    have h1 := congrFun (two i k h (unit j)).2.2.2 l
    rw [pE_sum, hs] at h1
    simp only [smul_dotProduct, add_dotProduct, unit_dot, map_smul, map_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e1, a4, unit_apply] at h1
    have h2 : s * s = 1 / 2 := by rw [← hs]; ring
    linear_combination 2 * h1 - (2 * ((if i = j then 1 else 0) + if k = j then 1 else 0) *
      ((if i = l then c else 0) + if k = l then c else 0)) * h2
  refine ⟨c, fun i j k => four J (some i) (some j) none (some k),
    fun i j k l => four J (some i) (some j) (some k) (some l) -
      c * ((if i = k then 1 else 0) * (if j = l then 1 else 0) -
      (if i = l then 1 else 0) * (if j = k then 1 else 0)), ?_⟩
  refine ⟨?_, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k; rw [← pA_unit]; exact a4 j k
  · intro i j k; rw [← pC_unit, d4, pB_unit]
  · intro i j k; exact four_swap _ _ _ _
  · intro i j k; rw [← pB_unit, ← pB_unit]; exact b2 i j k
  · intro i j k l; ring
  · intro i j k l
    rw [four_swap (some i) (some j)]; ring
  · intro i j k l
    rw [four_swap' hodd (some i) (some j) (some k) (some l)]; ring
  · intro i j k l
    have hm : ∀ a b : R, (if a = b then c else 0) = c * (if a = b then 1 else 0) := by
      intro a b; split_ifs <;> simp
    have hsym : ∀ a b : R, (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
      intro a b; simp only [eq_comm]
    rw [← pE_unit, ← pE_unit]
    by_cases h : i = k
    · subst h
      rw [e1, hm, hm, hsym j i, ite_eq_left rfl]
      ring
    · have h1 := e2 i j k l h
      have z1 : (if i = k then (1 : ℝ) else 0) = 0 := ite_eq_right h
      have z2 : (if k = i then (1 : ℝ) else 0) = 0 := ite_eq_right (Ne.symm h)
      rw [hm, hm] at h1
      rw [z1, z2, hsym j i, hsym j k]
      linear_combination h1

end Ball

/-! ## In the ball: the count (step 8) -/

section Count

variable {R : Type} [Fintype R] [DecidableEq R]
variable {J : (Option R → Option R → ℝ) →ₗ[ℝ] (Option R → Option R → ℝ)}

/-- What `J` makes of an odd sheet, put together from what it makes of the places crossed. -/
lemma twice_J {F : Option R → Option R → ℝ} (hF : Odd F) (m n : Option R) :
    2 * J F m n = ∑ k, ∑ l, F k l * four J k l m n := by
  have h : (2 : ℝ) • F = ∑ k, ∑ l, F k l • wedge (unit k) (unit l) := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wedge_apply, apart, unit_apply]
    have e : ∀ k l, F k l * ((if a = k then (1 : ℝ) else 0) * (if b = l then 1 else 0) -
        (if a = l then 1 else 0) * (if b = k then 1 else 0)) =
        (if a = k then (if b = l then F k l else 0) else 0) -
        (if a = l then (if b = k then F k l else 0) else 0) := by
      intro k l; split_ifs <;> ring
    have e5 : ∑ k, ∑ l, (if a = k then (if b = l then F k l else 0) else 0) = F a b := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hh; exact absurd (Finset.mem_univ a) hh
    have e6 : ∑ k, ∑ l, (if a = l then (if b = k then F k l else 0) else 0) = F b a := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hh; exact absurd (Finset.mem_univ b) hh
    simp only [e, Finset.sum_sub_distrib]
    rw [e5, e6, hF b a]; ring
  have h2 := congrArg J h
  simp only [map_smul, map_sum] at h2
  have h3 := congrFun (congrFun h2 m) n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3

lemma twice_done (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (i j m n : Option R) : ∑ k, ∑ l, four J i j k l * four J k l m n =
      -2 * (unit i m * unit j n - unit j m * unit i n) := by
  have h := twice_J (J := J) (hodd _ (odd_wedge (unit i) (unit j))) m n
  rw [hJJ _ (odd_wedge _ _)] at h
  have e : ∀ k l, J (wedge (unit i) (unit j)) k l = four J i j k l := fun _ _ => rfl
  simp only [e] at h
  rw [← h, Pi.neg_apply, Pi.neg_apply, wedge_apply, apart]; ring

omit [DecidableEq R] in
/-- A double sum over the places and the one, taken apart. -/
lemma sum_two (f : Option R → Option R → ℝ) : ∑ k, ∑ l, f k l =
    f none none + ∑ l, f none (some l) + ∑ k, f (some k) none + ∑ k, ∑ l, f (some k) (some l) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [Fintype.sum_option, Finset.sum_add_distrib]
  ring

variable {c : ℝ} {t : R → R → R → ℝ} {r : R → R → R → R → ℝ}

/-- **The first count.** Let `J` take odd sheets to odd ones, let it done twice give the opposite of
each odd sheet, and let it have the shape above. Then for each place `j` the squares of `t k j l`,
added up over all `k` and `l`, come to two and twice the square of `c`. -/
lemma count_one (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (h : Shape J c t r) (j : R) : ∑ k, ∑ l, t k j l ^ 2 = 2 + 2 * c ^ 2 := by
  have h1 := twice_done hodd hJJ none (some j) none (some j)
  rw [sum_two, four_nn hodd, zero_mul, zero_add] at h1
  have e1 : ∑ l, four J none (some j) none (some l) * four J none (some l) none (some j) =
      c ^ 2 := by
    simp only [h.A]
    rw [Finset.sum_eq_single j]
    · simp [sq]
    · intro b _ hb; simp [hb, Ne.symm hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have e2 : ∑ k, four J none (some j) (some k) none * four J (some k) none none (some j) =
      c ^ 2 := by
    rw [← e1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [four_swap' hodd none (some j) none (some k), four_swap none (some k)]; ring
  have e3 : ∑ k, ∑ l, four J none (some j) (some k) (some l) *
      four J (some k) (some l) none (some j) = -∑ k, ∑ l, t k j l ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.C, h.B]
    have : t k l j = -t k j l := by
      rw [h.t12 l k j, h.t13 j k l, h.t12 k j l, neg_neg]
    rw [this]; ring
  rw [e1, e2, e3] at h1
  simp only [unit_apply, ite_true, reduceCtorEq, ite_false] at h1
  linarith

/-- **The second count.** Under the same three conditions, for each two places `i` and `j` that
differ, the squares of the `t i j l`, added up over all `l`, come to at least one more than the
square of `c`. -/
lemma count_two (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (h : Shape J c t r) {i j : R} (hij : i ≠ j) : 1 + c ^ 2 ≤ ∑ l, t i j l ^ 2 := by
  have h1 := twice_done hodd hJJ (some i) (some j) (some i) (some j)
  rw [sum_two, four_nn hodd, zero_mul, zero_add] at h1
  have e1 : ∑ l, four J (some i) (some j) none (some l) * four J none (some l) (some i) (some j) =
      -∑ l, t i j l ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.B, h.C]
    have : t i l j = -t i j l := by
      rw [h.t12 l i j, h.t13 j i l, h.t12 i j l, neg_neg]
    rw [this]; ring
  have e2 : ∑ k, four J (some i) (some j) (some k) none * four J (some k) none (some i) (some j) =
      -∑ l, t i j l ^ 2 := by
    rw [← e1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [four_swap' hodd (some i) (some j) none (some k), four_swap none (some k)]; ring
  have e3 : ∀ k l, four J (some i) (some j) (some k) (some l) *
      four J (some k) (some l) (some i) (some j) =
      four J (some i) (some j) (some k) (some l) ^ 2 := by
    intro k l
    have hs : ∀ a b : R, (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
      intro a b; simp only [eq_comm]
    have : four J (some k) (some l) (some i) (some j) =
        four J (some i) (some j) (some k) (some l) := by
      rw [h.E, h.E, h.r_trade i j k l, hs k i, hs l j, hs k j, hs l i]; ring
    rw [this]; ring
  have rz : r i j i j = 0 := by have := h.r13 i j i j; linarith
  have rz' : r i j j i = 0 := by rw [h.r34 i j i j, rz, neg_zero]
  have e4 : 2 * c ^ 2 ≤ ∑ k, ∑ l, four J (some i) (some j) (some k) (some l) ^ 2 := by
    have f1 : ∀ k, 0 ≤ ∑ l, four J (some i) (some j) (some k) (some l) ^ 2 :=
      fun k => Finset.sum_nonneg fun l _ => sq_nonneg _
    have f2 : c ^ 2 ≤ ∑ l, four J (some i) (some j) (some i) (some l) ^ 2 := by
      have := Finset.single_le_sum
        (f := fun l => four J (some i) (some j) (some i) (some l) ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      refine le_trans (le_of_eq ?_) this
      rw [h.E, rz]
      simp [hij]
    have f3 : c ^ 2 ≤ ∑ l, four J (some i) (some j) (some j) (some l) ^ 2 := by
      have := Finset.single_le_sum
        (f := fun l => four J (some i) (some j) (some j) (some l) ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ i)
      refine le_trans (le_of_eq ?_) this
      rw [h.E, rz']
      simp [hij]
    have f4 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset R))
      (f := fun k => ∑ l, four J (some i) (some j) (some k) (some l) ^ 2)
      (fun k _ _ => f1 k)
    rw [Finset.sum_pair hij] at f4
    linarith
  simp only [e3] at h1
  rw [e1, e2] at h1
  simp only [unit_apply, ite_true, Option.some.injEq, hij, Ne.symm hij, ite_false] at h1
  linarith

/-- **Three places.** Let there be at least one place. Then under the three conditions of the counts
there are just three. -/
theorem three_places [Nonempty R] (hodd : ∀ F, Odd F → Odd (J F))
    (hJJ : ∀ F, Odd F → J (J F) = -F) (h : Shape J c t r) : Fintype.card R = 3 := by
  obtain ⟨j⟩ := ‹Nonempty R›
  have h1 := count_one hodd hJJ h j
  apply le_antisymm
  · -- not more
    have h2 : ∀ i ∈ Finset.univ.erase j, 1 + c ^ 2 ≤ ∑ l, t i j l ^ 2 :=
      fun i hi => count_two hodd hJJ h (Finset.ne_of_mem_erase hi)
    have h3 := Finset.card_nsmul_le_sum _ _ _ h2
    have h4 : ∑ i ∈ Finset.univ.erase j, ∑ l, t i j l ^ 2 ≤ ∑ i, ∑ l, t i j l ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun i _ _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
    rw [h1] at h4
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, nsmul_eq_mul] at h3
    have h5 : ((Fintype.card R - 1 : ℕ) : ℝ) * (1 + c ^ 2) ≤ 2 * (1 + c ^ 2) := by linarith
    have h6 : ((Fintype.card R - 1 : ℕ) : ℝ) ≤ 2 := le_of_mul_le_mul_right h5 (by positivity)
    have h7 : Fintype.card R - 1 ≤ 2 := by exact_mod_cast h6
    omega
  · -- not fewer
    have h2 : ∃ k l, t k j l ≠ 0 := by
      by_contra hn
      push Not at hn
      have : ∑ k, ∑ l, t k j l ^ 2 = 0 := by simp [hn]
      rw [this] at h1
      nlinarith [sq_nonneg c]
    obtain ⟨k, l, hkl⟩ := h2
    have : 2 < Fintype.card R := by
      refine Fintype.two_lt_card_iff.2 ⟨k, j, l, ?_, ?_, ?_⟩
      · rintro rfl; exact hkl (h.t_same _ _).1
      · rintro rfl; exact hkl (h.t_same _ _).2.1
      · rintro rfl; exact hkl (h.t_same _ _).2.2
    omega

end Count

/-- **With three places the map crosses the differences over.** Let there be three places, let `J`
take odd sheets to odd ones, let it done twice give the opposite of each odd sheet, and let it have
the shape above. Then on odd sheets `J` is half of what `crossed` gives, one way round or the other.
-/
theorem three_form
    {J : (Option (Fin 3) → Option (Fin 3) → ℝ) →ₗ[ℝ] (Option (Fin 3) → Option (Fin 3) → ℝ)}
    {c : ℝ} {t : Fin 3 → Fin 3 → Fin 3 → ℝ} {r : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F) (h : Shape J c t r) :
    ∃ way : ℝ, (way = 1 ∨ way = -1) ∧
      ∀ F, Odd F → J F = fun i j => way * crossed F i j / 2 := by
  have tz : ∀ a b, t a a b = 0 := fun a b => (h.t_same a b).1
  have tz' : ∀ a b, t a b a = 0 := fun a b => (h.t_same a b).2.1
  have tz'' : ∀ a b, t a b b = 0 := fun a b => (h.t_same a b).2.2
  obtain ⟨w, hw⟩ : ∃ w, t 0 1 2 = w := ⟨_, rfl⟩
  have t102 : t 1 0 2 = -w := by rw [h.t12 0 1 2, hw]
  have t210 : t 2 1 0 = -w := by rw [h.t13 0 1 2, hw]
  have t120 : t 1 2 0 = w := by rw [h.t12 2 1 0, t210, neg_neg]
  have t201 : t 2 0 1 = w := by rw [h.t13 1 0 2, t102, neg_neg]
  have t021 : t 0 2 1 = -w := by rw [h.t12 2 0 1, t201]
  -- four different places there are not
  have rz : ∀ i j k l, r i j k l = 0 := by
    have key : ∀ i j k l : Fin 3, i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l := by decide
    have r1 : ∀ a k l, r a a k l = 0 := by
      intro a k l; have := h.r12 a a k l; linarith
    have r2 : ∀ i j a, r i j a a = 0 := by
      intro i j a; have := h.r34 i j a a; linarith
    have r3 : ∀ a j l, r a j a l = 0 := by
      intro a j l; have := h.r13 a j a l; linarith
    intro i j k l
    rcases key i j k l with e | e | e | e | e | e
    · subst e; exact r1 _ _ _
    · subst e; exact r3 _ _ _
    · subst e; rw [h.r13 k j i i, r2, neg_zero]
    · subst e; rw [h.r12 j i j l, r3, neg_zero]
    · subst e; rw [h.r12 j i k j, h.r13 k i j j, r2]; simp
    · subst e; exact r2 _ _ _
  have A' : ∀ j k, four J (some j) none none (some k) = -(if j = k then c else 0) := by
    intro j k; rw [four_swap, h.A]
  have B' : ∀ i j k, four J (some i) (some j) (some k) none = -t i j k := by
    intro i j k; rw [four_swap' hodd, h.B]
  have C' : ∀ i j k, four J (some j) none (some i) (some k) = -t i j k := by
    intro i j k; rw [four_swap, h.C]
  -- the sizes
  have w2 : w ^ 2 = 1 + c ^ 2 := by
    have h1 := count_one hodd hJJ h 1
    simp only [Fin.sum_univ_three, tz, tz', tz'', hw, t210] at h1
    linarith
  have cw : c * w = 0 := by
    have h1 := twice_done hodd hJJ (some 0) (some 1) none (some 2)
    rw [sum_two, four_nn hodd, zero_mul, zero_add] at h1
    simp only [Fin.sum_univ_three, h.A, h.B, A', B', h.E, rz, tz, tz', tz'', hw, t102,
      unit_apply] at h1
    simp at h1
    linarith
  have w0 : w ≠ 0 := by
    rintro rfl; nlinarith [sq_nonneg c]
  have c0 : c = 0 := by
    rcases mul_eq_zero.1 cw with h1 | h1
    · exact h1
    · exact absurd h1 w0
  subst c0
  have ww : w = 1 ∨ w = -1 := by
    have : w * w = 1 := by rw [← sq, w2]; ring
    exact mul_self_eq_one_iff.1 this
  refine ⟨w, ww, fun F hF => ?_⟩
  have g1 : ∀ k, 2 * J F none (some k) = ∑ a, ∑ b, F (some a) (some b) * t a b k := by
    intro k
    rw [twice_J hF, sum_two, odd_none_none hF]
    simp only [h.A, A', h.B]
    simp
  have g2 : ∀ i j, 2 * J F (some i) (some j) =
      ∑ l, F none (some l) * t i l j - ∑ k, F (some k) none * t i k j := by
    intro i j
    rw [twice_J hF, sum_two, odd_none_none hF]
    simp only [h.C, C', h.E, rz]
    simp [sub_eq_add_neg]
  have g3 : ∀ k, J F none (some k) = w * crossed F none (some k) / 2 := by
    intro k
    have h1 := g1 k
    fin_cases k <;>
      simp [Fin.sum_univ_three, tz, tz', tz'', hw, t102, t210, t120, t201, t021, crossed]
        at h1 ⊢ <;>
      linarith
  funext m n
  cases m with
  | none =>
    cases n with
    | none => rw [odd_none_none (hodd _ hF)]; simp [crossed]
    | some k => exact g3 k
  | some i =>
    cases n with
    | none =>
      rw [hodd _ hF (some i) none, g3]
      simp only [crossed]; ring
    | some j =>
      have h1 := g2 i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, tz, tz', tz'', hw, t102, t210, t120, t201, t021, crossed]
          at h1 ⊢ <;>
        linarith

/-! ## Helpers for what goes beyond -/

section Beyond

/-- A sheet with all leanings changed in their sign, and the matches as they are. -/
def mirror (F : Option (Fin 3) → Option (Fin 3) → ℝ) : Option (Fin 3) → Option (Fin 3) → ℝ
  | none, none => F none none
  | none, some j => -F none (some j)
  | some i, none => -F (some i) none
  | some i, some j => F (some i) (some j)

lemma inCoordinates_neg {Q : Type} [Fintype Q] (g : (Q → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (F : Option Q → Option Q → ℝ) : inCoordinates (-g) F = mirror (inCoordinates g F) := by
  funext i j
  cases i <;> cases j <;> simp only [inCoordinates, mirror, LinearMap.neg_apply, Pi.neg_apply]
  rename_i i j
  have e : (fun p => -(g (fun q => F (some p) (some q)) j)) =
      -(fun p => g (fun q => F (some p) (some q)) j) := rfl
  rw [e, map_neg, Pi.neg_apply, neg_neg]

lemma crossed_mirror (F : Option (Fin 3) → Option (Fin 3) → ℝ) (i j : Option (Fin 3)) :
    crossed (mirror F) i j = -mirror (crossed F) i j := by
  cases i <;> cases j <;> simp only [crossed, mirror]
  · ring
  · ring
  · ring
  · split_ifs <;> ring

lemma mirror_scale (c : ℝ) (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    mirror (fun i j => c * F i j / 2) = fun i j => c * mirror F i j / 2 := by
  funext i j
  cases i <;> cases j <;> simp only [mirror] <;> ring

/-- The bound, as a map that is linear in each of the two rows. -/
def twoRows {Q : Type} [Fintype Q] (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ))
    (e f : Option Q → ℝ) : (Option Q → ℝ) →ₗ[ℝ] (Option Q → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ofRow e x * ofRow f y + ofRow e y * ofRow f x +
      ofSheet (J (wedge x y)) e f)
    (by
      intro x x' y
      simp only [ofRow, ofSheet, map_add, LinearMap.add_apply, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [ofRow, ofSheet, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ c, ← Finset.mul_sum]
      ring)
    (by
      intro x y y'
      simp only [ofRow, ofSheet, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [ofRow, ofSheet, map_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ c, ← Finset.mul_sum]
      ring)

/-- What is not below nought on `S`, and is linear but for a constant, is not below nought on the
closed hull of `S`. -/
lemma on_the_hull {Q : Type} [Finite Q] {S : Set (Q → ℝ)} (a : ℝ) (l : (Q → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ X ∈ S, 0 ≤ a + l X) : ∀ X ∈ closure (convexHull ℝ S), 0 ≤ a + l X := by
  have hcl : IsClosed {X : Q → ℝ | 0 ≤ a + l X} :=
    isClosed_le continuous_const (continuous_const.add l.continuous_of_finiteDimensional)
  have hcv : Convex ℝ {X : Q → ℝ | 0 ≤ a + l X} := by
    intro X hX Y hY s t hs ht hst
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hX hY ⊢
    have e : a + (s * l X + t * l Y) = s * (a + l X) + t * (a + l Y) := by
      have : a = (s + t) * a := by rw [hst, one_mul]
      linear_combination this
    rw [e]; positivity
  have hin : S ⊆ {X : Q → ℝ | 0 ≤ a + l X} := h
  exact fun X hX => closure_minimal (convexHull_min hin hcv) hcl hX

/-- The bound for three lists of length one and one of the three questions. The gap between the
squares of the two sides is itself a sum of two squares. -/
lemma rim_bound {n0 n1 n2 x0 x1 x2 y0 y1 y2 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) :
    |(1 - n0) * (x1 * y2 - x2 * y1) - n1 * (x2 * y0 - x0 * y2) - n2 * (x0 * y1 - x1 * y0) +
      (y1 - x1) * n2 - (y2 - x2) * n1| ≤
    (1 - (n0 * x0 + n1 * x1 + n2 * x2)) * (1 - y0) +
      (1 - (n0 * y0 + n1 * y1 + n2 * y2)) * (1 - x0) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - (n0 * x0 + n1 * x1 + n2 * x2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - (n0 * y0 + n1 * y1 + n2 * y2) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 - (x0 * y0 + x1 * y1 + x2 * y2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (1 - n0) * (x1 * y2 - x2 * y1) - n1 * (x2 * y0 - x0 * y2) -
      n2 * (x0 * y1 - x1 * y0) + (y1 - x1) * n2 - (y2 - x2) * n1 := ⟨_, rfl⟩
  obtain ⟨k1, h1⟩ : ∃ k, k = 1 - (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) := ⟨_, rfl⟩
  obtain ⟨k2, h2⟩ : ∃ k, k = 1 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := ⟨_, rfl⟩
  obtain ⟨k4, h4⟩ : ∃ k, k = 1 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := ⟨_, rfl⟩
  have key : T ^ 2 = -(-k1 * k2 * (1 - y0) ^ 2 - k1 * k4 * (1 - x0) ^ 2 -
      k2 * k4 * (1 - n0) ^ 2 + 2 * k1 * (1 - x0) * e * (1 - y0) +
      2 * k2 * (1 - n0) * c * (1 - y0) + 2 * k4 * a * (1 - n0) * (1 - x0) +
      a ^ 2 * (1 - y0) ^ 2 + (1 - n0) ^ 2 * e ^ 2 + c ^ 2 * (1 - x0) ^ 2 -
      2 * a * (1 - n0) * e * (1 - y0) - 2 * a * c * (1 - x0) * (1 - y0) -
      2 * (1 - n0) * c * (1 - x0) * e) := by
    rw [hT, h1, h2, h4, ha, hc, he]; ring
  have z1 : k1 = 0 := by rw [h1, hn, sub_self]
  have z2 : k2 = 0 := by rw [h2, hx, sub_self]
  have z4 : k4 = 0 := by rw [h4, hy, sub_self]
  rw [z1, z2, z4] at key
  have pa : 0 ≤ a := by
    have : a = ((n0 - x0) ^ 2 + (n1 - x1) ^ 2 + (n2 - x2) ^ 2) / 2 := by
      rw [ha]; linear_combination (-1 / 2) * hn + (-1 / 2) * hx
    rw [this]; positivity
  have pc : 0 ≤ c := by
    have : c = ((n0 - y0) ^ 2 + (n1 - y1) ^ 2 + (n2 - y2) ^ 2) / 2 := by
      rw [hc]; linear_combination (-1 / 2) * hn + (-1 / 2) * hy
    rw [this]; positivity
  have pd : 0 ≤ 1 - x0 := by
    have : 1 - x0 = ((1 - x0) ^ 2 + x1 ^ 2 + x2 ^ 2) / 2 := by
      linear_combination (-1 / 2) * hx
    rw [this]; positivity
  have pf : 0 ≤ 1 - y0 := by
    have : 1 - y0 = ((1 - y0) ^ 2 + y1 ^ 2 + y2 ^ 2) / 2 := by
      linear_combination (-1 / 2) * hy
    rw [this]; positivity
  rw [← hT, ← ha, ← hc]
  have hpq : 0 ≤ a * (1 - y0) + c * (1 - x0) := by positivity
  refine abs_le_of_sq_le_sq ?_ hpq
  have e1 : (a * (1 - y0) + c * (1 - x0)) ^ 2 - T ^ 2 = (a * (1 - y0) - c * (1 - x0)) ^ 2 +
      (a * (1 - y0) + c * (1 - x0) - (1 - n0) * e) ^ 2 := by
    rw [key]; ring
  have e2 := sq_nonneg (a * (1 - y0) - c * (1 - x0))
  have e3 := sq_nonneg (a * (1 - y0) + c * (1 - x0) - (1 - n0) * e)
  linarith

/-- What the bound says of the ball and of the crossing, written out. -/
def spelledOut (way b : ℝ) (q : Fin 3) (n X Y : Fin 3 → ℝ) : ℝ :=
  (1 - n ⬝ᵥ X) * (1 + b * Y q) + (1 - n ⬝ᵥ Y) * (1 + b * X q) +
    way * ((b + n q) * (X (q + 1) * Y (q + 2) - X (q + 2) * Y (q + 1)) +
      n (q + 1) * (X (q + 2) * Y q - X q * Y (q + 2)) +
      n (q + 2) * (X q * Y (q + 1) - X (q + 1) * Y q) +
      b * ((Y (q + 1) - X (q + 1)) * n (q + 2) - (Y (q + 2) - X (q + 2)) * n (q + 1)))

lemma sum_from (q : Fin 3) (f : Fin 3 → ℝ) : ∑ i, f i = f q + f (q + 1) + f (q + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases q
  · simp
  · simp; ring
  · simp; ring

lemma spelledOut_rim {way b : ℝ} (hw : way = 1 ∨ way = -1) (hb : b = 1 ∨ b = -1) (q : Fin 3)
    {n X Y : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hX : X ⬝ᵥ X = 1) (hY : Y ⬝ᵥ Y = 1) :
    0 ≤ spelledOut way b q n X Y := by
  simp only [dotProduct] at hn hX hY
  rw [sum_from q] at hn hX hY
  simp only [spelledOut, dotProduct]
  rw [sum_from q, sum_from q]
  rcases hb with rfl | rfl
  · have h := rim_bound (n0 := -n q) (n1 := -n (q + 1)) (n2 := -n (q + 2))
      (x0 := -X q) (x1 := -X (q + 1)) (x2 := -X (q + 2))
      (y0 := -Y q) (y1 := -Y (q + 1)) (y2 := -Y (q + 2)) (by linarith) (by linarith) (by linarith)
    rw [abs_le] at h
    rcases hw with rfl | rfl <;> linarith [h.1, h.2]
  · have h := rim_bound (n0 := n q) (n1 := n (q + 1)) (n2 := n (q + 2))
      (x0 := X q) (x1 := X (q + 1)) (x2 := X (q + 2))
      (y0 := Y q) (y1 := Y (q + 1)) (y2 := Y (q + 2)) (by linarith) (by linarith) (by linarith)
    rw [abs_le] at h
    rcases hw with rfl | rfl <;> linarith [h.1, h.2]

/-- Each point of the ball is a multiple, not above one, of a point on the rim. -/
lemma from_the_rim {X : Fin 3 → ℝ} (h : X ⬝ᵥ X ≤ 1) :
    ∃ (r : ℝ) (U : Fin 3 → ℝ), 0 ≤ r ∧ r ≤ 1 ∧ U ⬝ᵥ U = 1 ∧ X = r • U := by
  by_cases h0 : X = 0
  · refine ⟨0, Pi.single 0 1, le_rfl, zero_le_one, by simp, by rw [h0, zero_smul]⟩
  · have hpos : 0 < X ⬝ᵥ X :=
      lt_of_le_of_ne (dot_self_nonneg X) (fun e => h0 (dotProduct_self_eq_zero.1 e.symm))
    have hs : 0 < Real.sqrt (X ⬝ᵥ X) := Real.sqrt_pos.2 hpos
    have hsq : Real.sqrt (X ⬝ᵥ X) * Real.sqrt (X ⬝ᵥ X) = X ⬝ᵥ X := Real.mul_self_sqrt hpos.le
    refine ⟨Real.sqrt (X ⬝ᵥ X), (Real.sqrt (X ⬝ᵥ X))⁻¹ • X, hs.le, ?_, ?_, ?_⟩
    · rw [Real.sqrt_le_iff]; exact ⟨zero_le_one, by rw [one_pow]; exact h⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, hsq, inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- The bound holds on the ball: it holds on the rim, and it is linear, but for a constant, in each
of its three lists. -/
lemma spelledOut_ball {way b : ℝ} (hw : way = 1 ∨ way = -1) (hb : b = 1 ∨ b = -1) (q : Fin 3)
    {n X Y : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≤ 1) (hX : X ⬝ᵥ X ≤ 1) (hY : Y ⬝ᵥ Y ≤ 1) :
    0 ≤ spelledOut way b q n X Y := by
  have hneg : ∀ U : Fin 3 → ℝ, U ⬝ᵥ U = 1 → (-U) ⬝ᵥ (-U) = 1 := by
    intro U h; rw [neg_dotProduct_neg, h]
  have s1 : ∀ (r : ℝ) (U X Y : Fin 3 → ℝ), spelledOut way b q (r • U) X Y =
      (1 + r) / 2 * spelledOut way b q U X Y + (1 - r) / 2 * spelledOut way b q (-U) X Y := by
    intro r U X Y
    simp only [spelledOut, smul_dotProduct, neg_dotProduct, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  have s2 : ∀ (r : ℝ) (U n Y : Fin 3 → ℝ), spelledOut way b q n (r • U) Y =
      (1 + r) / 2 * spelledOut way b q n U Y + (1 - r) / 2 * spelledOut way b q n (-U) Y := by
    intro r U n Y
    simp only [spelledOut, dotProduct_smul, dotProduct_neg, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  have s3 : ∀ (r : ℝ) (U n X : Fin 3 → ℝ), spelledOut way b q n X (r • U) =
      (1 + r) / 2 * spelledOut way b q n X U + (1 - r) / 2 * spelledOut way b q n X (-U) := by
    intro r U n X
    simp only [spelledOut, dotProduct_smul, dotProduct_neg, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  obtain ⟨r1, U1, a1, b1, u1, rfl⟩ := from_the_rim hn
  obtain ⟨r2, U2, a2, b2, u2, rfl⟩ := from_the_rim hX
  obtain ⟨r3, U3, a3, b3, u3, rfl⟩ := from_the_rim hY
  have p : ∀ V1 V2 V3 : Fin 3 → ℝ, V1 ⬝ᵥ V1 = 1 → V2 ⬝ᵥ V2 = 1 → V3 ⬝ᵥ V3 = 1 →
      0 ≤ spelledOut way b q V1 V2 V3 := fun V1 V2 V3 h1 h2 h3 => spelledOut_rim hw hb q h1 h2 h3
  have c1 : 0 ≤ (1 - r1) / 2 := by linarith
  have c2 : 0 ≤ (1 - r2) / 2 := by linarith
  have c3 : 0 ≤ (1 - r3) / 2 := by linarith
  have d1 : 0 ≤ (1 + r1) / 2 := by linarith
  have d2 : 0 ≤ (1 + r2) / 2 := by linarith
  have d3 : 0 ≤ (1 + r3) / 2 := by linarith
  have t1 : ∀ V1 V2 : Fin 3 → ℝ, V1 ⬝ᵥ V1 = 1 → V2 ⬝ᵥ V2 = 1 →
      0 ≤ spelledOut way b q V1 V2 (r3 • U3) := by
    intro V1 V2 h1 h2
    rw [s3]
    exact add_nonneg (mul_nonneg d3 (p _ _ _ h1 h2 u3)) (mul_nonneg c3 (p _ _ _ h1 h2 (hneg _ u3)))
  have t2 : ∀ V1 : Fin 3 → ℝ, V1 ⬝ᵥ V1 = 1 → 0 ≤ spelledOut way b q V1 (r2 • U2) (r3 • U3) := by
    intro V1 h1
    rw [s2]
    exact add_nonneg (mul_nonneg d2 (t1 _ _ h1 u2)) (mul_nonneg c2 (t1 _ _ h1 (hneg _ u2)))
  rw [s1]
  exact add_nonneg (mul_nonneg d1 (t2 _ u1)) (mul_nonneg c1 (t2 _ (hneg _ u1)))

/-- The crossing of the differences, one way round or the other, as a linear map of sheets. -/
noncomputable def crossing (way : ℝ) :
    (Option (Fin 3) → Option (Fin 3) → ℝ) →ₗ[ℝ] (Option (Fin 3) → Option (Fin 3) → ℝ) where
  toFun F := fun i j => way * crossed F i j / 2
  map_add' F F' := by
    funext i j
    cases i <;> cases j <;> simp only [crossed, Pi.add_apply]
    · ring
    · ring
    · ring
    · split_ifs <;> ring
  map_smul' c F := by
    funext i j
    cases i <;> cases j <;> simp only [crossed, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · ring
    · ring
    · ring
    · split_ifs <;> ring

lemma crossing_apply (way : ℝ) (F : Option (Fin 3) → Option (Fin 3) → ℝ) (i j) :
    crossing way F i j = way * crossed F i j / 2 := rfl

lemma crossing_odd (way : ℝ) (F : Option (Fin 3) → Option (Fin 3) → ℝ) :
    Odd (crossing way F) := by
  intro i j
  rw [crossing_apply, crossing_apply]
  cases i with
  | none =>
    cases j with
    | none => simp [crossed]
    | some j => simp only [crossed]; ring
  | some i =>
    cases j with
    | none => simp only [crossed]; ring
    | some j =>
      fin_cases i <;> fin_cases j <;> simp [crossed] <;> ring

lemma crossing_twice {way : ℝ} (hw : way = 1 ∨ way = -1)
    {F : Option (Fin 3) → Option (Fin 3) → ℝ} (hF : Odd F) :
    crossing way (crossing way F) = -F := by
  have hw2 : way * way = 1 := by rcases hw with rfl | rfl <;> norm_num
  have h0 : F none none = 0 := odd_none_none hF
  have h1 : ∀ i, F (some i) none = -F none (some i) := fun i => hF _ _
  have h2 : ∀ i j, F (some i) (some j) = -F (some j) (some i) := fun i j => hF _ _
  have h3 : ∀ i, F (some i) (some i) = 0 := fun i => by have := h2 i i; linarith
  funext i j
  rw [Pi.neg_apply, Pi.neg_apply]
  cases i with
  | none =>
    cases j with
    | none => rw [crossing_apply, h0]; simp [crossed]
    | some j =>
      fin_cases j <;> simp [crossing_apply, crossed, h1]
      · linear_combination (-F none (some 0)) * hw2
      · linear_combination (-F none (some 1)) * hw2
      · linear_combination (-F none (some 2)) * hw2
  | some i =>
    cases j with
    | none =>
      fin_cases i <;> simp [crossing_apply, crossed, h1]
      · linear_combination (F none (some 0)) * hw2
      · linear_combination (F none (some 1)) * hw2
      · linear_combination (F none (some 2)) * hw2
    | some j =>
      fin_cases i <;> fin_cases j <;> simp [crossing_apply, crossed, h3]
      · linear_combination (-F (some 0) (some 1)) * hw2 + way ^ 2 / 2 * h2 1 0
      · linear_combination (-F (some 0) (some 2)) * hw2 + way ^ 2 / 2 * h2 2 0
      · linear_combination (F (some 0) (some 1)) * hw2 + (1 - way ^ 2 / 2) * h2 1 0
      · linear_combination (-F (some 1) (some 2)) * hw2 + way ^ 2 / 2 * h2 2 1
      · linear_combination (F (some 0) (some 2)) * hw2 + (1 - way ^ 2 / 2) * h2 2 0
      · linear_combination (F (some 1) (some 2)) * hw2 + (1 - way ^ 2 / 2) * h2 2 1

lemma crossing_bound (way b : ℝ) (q : Fin 3) (n X Y : Fin 3 → ℝ) :
    ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
        ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
        ofSheet (crossing way (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b) =
      spelledOut way b q n X Y := by
  rw [ofRow_lessThan, ofRow_lessThan, ofRow_twice, ofRow_twice, ofSheet_twice, spelledOut]
  congr 1
  simp only [Fintype.sum_option, Fin.sum_univ_three, crossing_apply, lessThan_none, lessThan_some]
  fin_cases q <;> simp [crossed, apart] <;> ring

/-- For one question alone: a map that turns the difference of the leanings into a sheet that is not
odd, and that one back into the difference with its sign changed. -/
noncomputable def turning :
    (Option (Fin 1) → Option (Fin 1) → ℝ) →ₗ[ℝ] (Option (Fin 1) → Option (Fin 1) → ℝ) where
  toFun F := fun
    | none, none => (F none (some 0) - F (some 0) none) / 2
    | none, some _ => -((F none none - F (some 0) (some 0)) / 2)
    | some _, none => (F none none - F (some 0) (some 0)) / 2
    | some _, some _ => -((F none (some 0) - F (some 0) none) / 2)
  map_add' F F' := by
    funext i j
    cases i <;> cases j <;> simp only [Pi.add_apply] <;> ring
  map_smul' c F := by
    funext i j
    cases i <;> cases j <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

end Beyond

end HalfATrade.InsideCore

/-! ## The core -/

namespace HalfATrade

open HalfATrade.InsideCore Matrix

/-- **In whatever coordinates the body is the ball, the map crosses the differences over.** Let
there be a finite list of questions, at least one, a body of leanings and a linear map of sheets.
Let the body be convex and compact, with inner points and with the opposite of each of its lists.
Let the map take odd sheets to odd ones, and done twice give the opposite of each odd sheet. Let the
bound of `Core` hold. Let there be coordinates in which the body is the ball of radius 1 in three
dimensions. Then in these same coordinates the map crosses the differences over on all odd sheets,
one way round or the other. -/
theorem core_in_any_coordinates (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (S : Set (Q → ℝ)) (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ))
    (hc : Convex ℝ S) (hk : IsCompact S) (hi : (interior S).Nonempty) (hs : ∀ X ∈ S, -X ∈ S)
    (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (hb : ∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
      b = 1 ∨ b = -1 →
      0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
        ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
        ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b))
    (g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (hS : S = {X | ∑ i, g X i ^ 2 ≤ 1}) :
    ∃ way : ℝ, (way = 1 ∨ way = -1) ∧ ∀ F, Odd F →
      inCoordinates g.toLinearMap (J F) =
        fun i j => way * crossed (inCoordinates g.toLinearMap F) i j / 2 := by
  have h0 := nhds_zero hc hi hs
  obtain ⟨J', hodd', hJJ', hrule', hmove⟩ :=
    in_the_ball hc hk h0 hodd hJJ (fun n X hp => pair_rule h0 hb hp) g hS
  obtain ⟨c, t, r, hsh⟩ := ball_shape hodd' hrule'
  obtain ⟨way, hway, hform⟩ := three_form hodd' hJJ' hsh
  refine ⟨way, hway, fun F hF => ?_⟩
  rw [inCoordinates_eq, inCoordinates_eq, hmove]
  exact hform _ (carry_odd _ hF)

/-- **The core.** Let there be a finite list of questions, at least one, a body of leanings and a
linear map of sheets. Let the body be convex and compact, with inner points and with the opposite of
each of its lists. Let the map take odd sheets to odd ones, and done twice give the opposite of each
odd sheet. Let this bound hold for any two lists of the body, for each rule that is one where all
leanings are nought and that is nowhere below nought on the body, and for each answer to each
question: the rule for the first list times the chance of the answer for the second, the same with
the two lists changed over, and what the rule and the chance give for the map of the two lists set
apart, are together not below nought. Then there are three questions, the body is the ball of radius
1 in fitting coordinates, and in the same coordinates the map crosses the differences over on all
odd sheets, one way round or the other. -/
theorem core : Core := by
  intro Q _ _ _ S J hc hk hi hs hodd hJJ hb
  have h0 := nhds_zero hc hi hs
  have hrule : ∀ n X, Pair S n X → Rule J n X := fun n X hp => pair_rule h0 hb hp
  obtain ⟨G, hG⟩ := partner hodd hJJ hc hk h0 hs hrule
  obtain ⟨d, g, hS⟩ := body_is_round hc hk h0 hG
  have hd : Fintype.card Q = d := by simpa using g.finrank_eq
  have h3 : d = 3 := by
    obtain ⟨J', hodd', hJJ', hrule', -⟩ := in_the_ball hc hk h0 hodd hJJ hrule g hS
    have hne : Nonempty (Fin d) := by
      rw [← Fintype.card_pos_iff, Fintype.card_fin, ← hd]; exact Fintype.card_pos
    obtain ⟨c, t, r, hsh⟩ := ball_shape hodd' hrule'
    simpa using three_places hodd' hJJ' hsh
  subst h3
  exact ⟨hd, g, hS, core_in_any_coordinates Q S J hc hk hi hs hodd hJJ hb g hS⟩

/-! ## Beyond the claims -/

/-- **For one body there are just two such maps.** Let there be a finite list of questions, at least
one, a body of leanings and a linear map of sheets as in `Core`: the body is convex and compact,
with inner points and with the opposite of each of its lists; the map takes odd sheets to odd ones,
and done twice it gives the opposite of each odd sheet; and the bound holds. Then a second linear
map of sheets meets the same three conditions for the same body if, and only if, on all odd sheets
it gives the same as the first, or on all odd sheets the opposite. (In the second case it undoes the
first on odd sheets.) -/
theorem core_just_two (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (S : Set (Q → ℝ))
    (J J' : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ))
    (hc : Convex ℝ S) (hk : IsCompact S) (hi : (interior S).Nonempty) (hs : ∀ X ∈ S, -X ∈ S)
    (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (hb : ∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
      b = 1 ∨ b = -1 →
      0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
        ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
        ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b)) :
    ((∀ F, Odd F → Odd (J' F)) ∧ (∀ F, Odd F → J' (J' F) = -F) ∧
      ∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
        b = 1 ∨ b = -1 →
        0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
          ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
          ofSheet (J' (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b)) ↔
    ((∀ F, Odd F → J' F = J F) ∨ ∀ F, Odd F → J' F = -J F) := by
  constructor
  · rintro ⟨hodd', hJJ', hb'⟩
    obtain ⟨-, g, hS, way, hway, hform⟩ := core Q S J hc hk hi hs hodd hJJ hb
    obtain ⟨way', hway', hform'⟩ :=
      core_in_any_coordinates Q S J' hc hk hi hs hodd' hJJ' hb' g hS
    -- nothing is lost in the change of coordinates
    have hinj : ∀ F F' : Option Q → Option Q → ℝ,
        inCoordinates g.toLinearMap F = inCoordinates g.toLinearMap F' → F = F' := by
      intro F F' h
      rw [inCoordinates_eq, inCoordinates_eq] at h
      have := congrArg (carry (LinearMap.toMatrix' g.symm.toLinearMap)) h
      rwa [carry_carry, carry_carry, matrix_back, carry_one, carry_one] at this
    by_cases h : way' = way
    · left
      intro F hF
      apply hinj
      rw [hform F hF, hform' F hF, h]
    · right
      have hneg : way' = -way := by
        rcases hway with rfl | rfl <;> rcases hway' with rfl | rfl <;> simp_all
      intro F hF
      apply hinj
      have e : inCoordinates g.toLinearMap (-J F) = -inCoordinates g.toLinearMap (J F) := by
        rw [inCoordinates_eq, inCoordinates_eq, map_neg]
      rw [e, hform F hF, hform' F hF, hneg]
      funext i j
      rw [Pi.neg_apply, Pi.neg_apply]; ring
  · rintro (h | h)
    · refine ⟨fun F hF => by rw [h F hF]; exact hodd F hF, fun F hF => ?_, ?_⟩
      · rw [h F hF, h _ (hodd F hF), hJJ F hF]
      · intro X hX Y hY n hn q b hbb
        have e : J' (apart (row X) (row Y)) = J (apart (row X) (row Y)) :=
          h _ (odd_wedge (row X) (row Y))
        rw [e]
        exact hb X hX Y hY n hn q b hbb
    · refine ⟨fun F hF => by rw [h F hF]; exact odd_neg (hodd F hF), fun F hF => ?_, ?_⟩
      · rw [h F hF, map_neg, h _ (hodd F hF), neg_neg, hJJ F hF]
      · -- the bound for the opposite map is the bound with the two lists changed over
        intro X hX Y hY n hn q b hbb
        have h1 := hb Y hY X hX n hn q b hbb
        have e : J' (apart (row X) (row Y)) = J (apart (row Y) (row X)) := by
          have e1 : J' (apart (row X) (row Y)) = -J (apart (row X) (row Y)) :=
            h _ (odd_wedge (row X) (row Y))
          rw [e1, ← map_neg]
          exact congrArg J (wedge_swap (row X) (row Y)).symm
        rw [e]
        linarith

/-- **Which way round it is hangs on the coordinates alone.** Let there be a finite list of
questions, at least one, a body of leanings and a linear map of sheets as in `Core`: the body is
convex and compact, with inner points and with the opposite of each of its lists; the map takes odd
sheets to odd ones, and done twice it gives the opposite of each odd sheet; and the bound holds.
Then for each of the two ways round there are coordinates in which the body is the ball of radius 1
and the map crosses the differences over in just that way on all odd sheets. (Changing the sign of
all coordinates leads from the one to the other.) -/
theorem core_either_way (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (S : Set (Q → ℝ))
    (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ))
    (hc : Convex ℝ S) (hk : IsCompact S) (hi : (interior S).Nonempty) (hs : ∀ X ∈ S, -X ∈ S)
    (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (hb : ∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
      b = 1 ∨ b = -1 →
      0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
        ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
        ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b))
    (way : ℝ) (hway : way = 1 ∨ way = -1) :
    ∃ g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), S = {X | ∑ i, g X i ^ 2 ≤ 1} ∧
      ∀ F, Odd F → inCoordinates g.toLinearMap (J F) =
        fun i j => way * crossed (inCoordinates g.toLinearMap F) i j / 2 := by
  obtain ⟨-, g, hS, w, hw, hform⟩ := core Q S J hc hk hi hs hodd hJJ hb
  by_cases h : way = w
  · subst h; exact ⟨g, hS, hform⟩
  · have hneg : way = -w := by
      rcases hway with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
    refine ⟨g.trans (LinearEquiv.neg ℝ), ?_, fun F hF => ?_⟩
    · rw [hS]; ext X; simp
    · have e : (g.trans (LinearEquiv.neg ℝ)).toLinearMap = -g.toLinearMap := by
        ext X; simp
      rw [e, inCoordinates_neg, inCoordinates_neg, hform F hF, mirror_scale, hneg]
      funext i j
      rw [crossed_mirror]; ring

/-- **That the body is convex, closed and bounded need not be asked for.** Let there be a finite
list of questions, at least one, any set of leanings that holds the opposite of each of its lists
and whose convex hull has inner points, and a linear map of sheets. Let the map take odd sheets to
odd ones, and done twice give the opposite of each odd sheet. Let the bound of `Core` hold for the
set. Then there are three questions, the closed convex hull of the set is the ball of radius 1 in
fitting coordinates, and in the same coordinates the map crosses the differences over on all odd
sheets, one way round or the other. -/
theorem core_of_hull (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (S : Set (Q → ℝ))
    (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ))
    (hi : (interior (convexHull ℝ S)).Nonempty) (hs : ∀ X ∈ S, -X ∈ S)
    (hodd : ∀ F, Odd F → Odd (J F)) (hJJ : ∀ F, Odd F → J (J F) = -F)
    (hb : ∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
      b = 1 ∨ b = -1 →
      0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
        ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
        ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b)) :
    Fintype.card Q = 3 ∧ ∃ g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      closure (convexHull ℝ S) = {X | ∑ i, g X i ^ 2 ≤ 1} ∧
      ∃ way : ℝ, (way = 1 ∨ way = -1) ∧ ∀ F, Odd F →
        inCoordinates g.toLinearMap (J F) =
          fun i j => way * crossed (inCoordinates g.toLinearMap F) i j / 2 := by
  -- it is bounded: this is what the bound says of two alike, with `n` nought
  have hbd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : Q → ℝ)) (r := 1)).subset fun X hX => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro q
    have h1 := hb X hX X hX 0 (by intro Z _; simp) q 1 (Or.inl rfl)
    have h2 := hb X hX X hX 0 (by intro Z _; simp) q (-1) (Or.inr rfl)
    rw [← wedge_apply, wedge_self, map_zero, ofRow_lessThan, ofRow_twice, zero_dotProduct] at h1 h2
    simp only [ofSheet, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsub : S ⊆ closure (convexHull ℝ S) := (subset_convexHull ℝ S).trans subset_closure
  refine core Q (closure (convexHull ℝ S)) J (convex_convexHull ℝ S).closure
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_convexHull.2 hbd).closure)
    (hi.mono (interior_mono subset_closure)) ?_ hodd hJJ ?_
  · -- with each list it holds the opposite one
    have hcl : IsClosed {X : Q → ℝ | -X ∈ closure (convexHull ℝ S)} :=
      isClosed_closure.preimage continuous_neg
    have hcv : Convex ℝ {X : Q → ℝ | -X ∈ closure (convexHull ℝ S)} := by
      intro X hX Y hY s t hs' ht hst
      have := (convex_convexHull ℝ S).closure hX hY hs' ht hst
      simp only [Set.mem_ofPred_eq, neg_add, ← smul_neg]
      exact this
    have hin : S ⊆ {X : Q → ℝ | -X ∈ closure (convexHull ℝ S)} := fun Z hZ => hsub (hs Z hZ)
    exact fun X hX => closure_minimal (convexHull_min hin hcv) hcl hX
  · -- the bound goes over to the closed hull, first in the one place and then in the other
    intro X hX Y hY n hn q b hbb
    have hn' : ∀ Z ∈ S, ∑ q, n q * Z q ≤ 1 := fun Z hZ => hn Z (hsub hZ)
    set T := twoRows J (lessThan n) (twiceTheChance q b) with hT
    have split1 : ∀ X Y : Q → ℝ, T (row X) (row Y) =
        T (row 0) (row Y) + ((T.flip (row Y)) ∘ₗ nul) X := by
      intro X Y
      conv_lhs => rw [row_eq X]
      rw [map_add]; rfl
    have split2 : ∀ X Y : Q → ℝ, T (row X) (row Y) =
        T (row X) (row 0) + ((T (row X)) ∘ₗ nul) Y := by
      intro X Y
      conv_lhs => rw [row_eq Y]
      rw [map_add]; rfl
    have h1 : ∀ X ∈ S, ∀ Y ∈ S, 0 ≤ T (row X) (row Y) :=
      fun X hX Y hY => hb X hX Y hY n hn' q b hbb
    have h2 : ∀ X ∈ closure (convexHull ℝ S), ∀ Y ∈ S, 0 ≤ T (row X) (row Y) := by
      intro X hX Y hY
      rw [split1]
      exact on_the_hull _ _ (fun Z hZ => by rw [← split1]; exact h1 Z hZ Y hY) X hX
    have h3 : 0 ≤ T (row X) (row Y) := by
      rw [split2]
      exact on_the_hull _ _ (fun Z hZ => by rw [← split2]; exact h2 X hX Z hZ) Y hY
    exact h3

/-- **All that `Core` asks for can be met.** For each of the two ways round, the ball of radius 1
with three questions and the map that crosses the differences over in that way meet every condition
of `Core`: the ball is convex and compact, with inner points and with the opposite of each of its
lists; the map takes odd sheets to odd ones, and done twice it gives the opposite of each odd sheet;
and the bound holds. -/
theorem core_can_be_met (way : ℝ) (hw : way = 1 ∨ way = -1) :
    ∃ (S : Set (Fin 3 → ℝ))
      (J : (Option (Fin 3) → Option (Fin 3) → ℝ) →ₗ[ℝ] (Option (Fin 3) → Option (Fin 3) → ℝ)),
      S = {X | ∑ i, X i ^ 2 ≤ 1} ∧ (∀ F, J F = fun i j => way * crossed F i j / 2) ∧
      Convex ℝ S ∧ IsCompact S ∧ (interior S).Nonempty ∧ (∀ X ∈ S, -X ∈ S) ∧
      (∀ F, Odd F → Odd (J F)) ∧ (∀ F, Odd F → J (J F) = -F) ∧
      ∀ X ∈ S, ∀ Y ∈ S, ∀ n : Fin 3 → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
        b = 1 ∨ b = -1 →
        0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
          ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
          ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b) := by
  have hdot : ∀ X : Fin 3 → ℝ, ∑ i, X i ^ 2 = X ⬝ᵥ X := by
    intro X; simp only [dotProduct, sq]
  refine ⟨{X | ∑ i, X i ^ 2 ≤ 1}, crossing way, rfl, fun F => rfl, ?_, ?_, ?_, ?_,
    fun F _ => crossing_odd way F, fun F hF => crossing_twice hw hF, ?_⟩
  · -- convex
    intro X hX Y hY s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hX hY ⊢
    have h1 : ∀ i, (s * X i + t * Y i) ^ 2 ≤ s * X i ^ 2 + t * Y i ^ 2 := by
      intro i
      have e : s * X i ^ 2 + t * Y i ^ 2 - (s * X i + t * Y i) ^ 2 = s * t * (X i - Y i) ^ 2 := by
        have ht' : t = 1 - s := by linarith
        rw [ht']; ring
      have : 0 ≤ s * t * (X i - Y i) ^ 2 := by positivity
      linarith
    calc ∑ i, (s * X i + t * Y i) ^ 2 ≤ ∑ i, (s * X i ^ 2 + t * Y i ^ 2) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = s * ∑ i, X i ^ 2 + t * ∑ i, Y i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left hX hs)
          (mul_le_mul_of_nonneg_left hY ht)
      _ = 1 := by linarith
  · -- closed and bounded
    refine (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun X hX => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 := Finset.single_le_sum (f := fun i => X i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)
    have h2 : X i ^ 2 ≤ 1 := le_trans h1 hX
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h2)
  · -- with inner points
    refine ⟨0, mem_interior.2 ⟨{X | ∑ i, X i ^ 2 < 1}, fun X hX => ?_,
      isOpen_lt (by fun_prop) continuous_const, by simp⟩⟩
    rw [Set.mem_ofPred_eq] at hX ⊢
    exact hX.le
  · intro X hX
    simpa using hX
  · intro X hX Y hY n hn q b hb
    rw [crossing_bound]
    rw [Set.mem_ofPred_eq, hdot] at hX hY
    refine spelledOut_ball hw hb q (self_le_one fun Z hZ => hn Z ?_) hX hY
    rw [Set.mem_ofPred_eq, hdot]; exact hZ

/-- **That the map takes odd sheets to odd ones cannot be left out.** Without this condition, and
with all others of `Core` left as they are, it does not follow that there are three questions: there
is a body with one question, and a linear map of its sheets, that meet all the others. -/
theorem oddness_is_needed :
    ¬∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (S : Set (Q → ℝ))
      (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)),
      Convex ℝ S → IsCompact S → (interior S).Nonempty → (∀ X ∈ S, -X ∈ S) →
      (∀ F, Odd F → J (J F) = -F) →
      (∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ,
        b = 1 ∨ b = -1 →
        0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
          ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
          ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b)) →
      Fintype.card Q = 3 := by
  intro h
  have h1 := h (Fin 1) (Set.Icc (fun _ => -1) (fun _ => 1)) turning (convex_Icc _ _) isCompact_Icc
    ?_ ?_ ?_ ?_
  · simp at h1
  · exact ⟨0, mem_interior_iff_mem_nhds.2
      (pi_Icc_mem_nhds (fun _ => by simp) (fun _ => by simp))⟩
  · intro X hX
    exact ⟨fun i => by have := hX.2 i; simp only [Pi.neg_apply] at *; linarith,
      fun i => by have := hX.1 i; simp only [Pi.neg_apply] at *; linarith⟩
  · intro F hF
    have h0 : F none none = 0 := odd_none_none hF
    have h2 : F (some 0) (some 0) = 0 := by have := hF (some 0) (some 0); linarith
    have h3 : F (some 0) none = -F none (some 0) := hF _ _
    funext i j
    cases i with
    | none =>
      cases j with
      | none => simp [turning, h0, h2]
      | some j => rw [Subsingleton.elim j 0]; simp [turning, h3]
    | some i =>
      rw [Subsingleton.elim i 0]
      cases j with
      | none => simp [turning, h3]
      | some j => rw [Subsingleton.elim j 0]; simp [turning, h0, h2]
  · intro X hX Y hY n hn q b hb
    rw [ofRow_lessThan, ofRow_lessThan, ofRow_twice, ofRow_twice, ofSheet_twice,
      Subsingleton.elim q 0]
    have x1 := hX.1 0
    have x2 := hX.2 0
    have y1 := hY.1 0
    have y2 := hY.2 0
    have m1 : n 0 * X 0 ≤ 1 := by simpa using hn X hX
    have m2 : n 0 * Y 0 ≤ 1 := by simpa using hn Y hY
    simp only at x1 x2 y1 y2
    have k1 := mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 y1)
    have k2 := mul_nonneg (sub_nonneg.2 m2) (sub_nonneg.2 x2)
    rcases hb with rfl | rfl
    · simp [turning, apart, Fintype.sum_option, dotProduct]
      linarith
    · simp [turning, apart, Fintype.sum_option, dotProduct]
      linarith

end HalfATrade
