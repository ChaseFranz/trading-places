import TradingPlaces.Proof.FourDemandsWorldsTurning
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Four demands: no fixed number of things is enough (part 5)

**What is proved here.** The demand 0 speaks of any number of things. Could it speak of two only,
or of three, or of a thousand? It could not.

* `nearEven_by_chance`, `nearEven_meets`: take a rule that moves faces such that two moves are the
  trade. Then for each number `m` there is a kind of thing that meets the demands 1, 2 and 3, and
  for which all answers come by chance, whatever steps are taken, as long as there are no more than
  `m` things.
* `apart_only_below`: with more things nothing can go wrong in such a kind but this: a chance falls
  below nought.
* With the rule `leap` for five faces there are four questions, and so the ways are not those of a
  quantum thing that is asked a full list of questions. This is said in
  `no_number_of_things_is_enough`, in the file `FourDemandsWorldsBeyond.lean`.

**The way, in plain words.** Take a die whose odds are near to even odds, and the step that moves
only what sets the two apart. By this step a chance falls below nought if the faces are sure. But
the step keeps the sum of the squares of the numbers for the rows of faces, and it leaves even
numbers as they are. So if all begins near to the even numbers, it stays near to them, however
often steps are taken. How near it has to begin hangs on the number of things.
-/

namespace HalfATrade

open Matrix Levels

variable {d n : ℕ} {g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)}

/-- Even odds for each of `d + 2` faces. -/
noncomputable def evenly (d : ℕ) : ℝ := 1 / (d + 2)

theorem evenly_pos (d : ℕ) : 0 < evenly d := by
  rw [evenly]
  positivity

theorem sum_evenly (d : ℕ) : ∑ _k : Fin (d + 2), evenly d = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, evenly]
  push_cast
  field_simp

/-- **Near to even odds.** The ways of one thing are those of a die whose odds differ from even
odds by less than `r`, for each of the `d + 2` faces. A step moves only what sets the two apart,
by the rule `g`. -/
noncomputable def nearEven (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (r : ℝ) :
    KindOfThing (Fin (d + 1)) where
  ways := {x | ∃ c : Fin (d + 2) → ℝ, (∀ k, |c k - evenly d| < r) ∧ ∑ k, c k = 1 ∧ byOdds c = x}
  step := apartStep g

/-- **Near to even stays near to even.** Let `D` be a bound for the sum of the squares by which
the numbers for the rows of faces differ from even numbers, as long as each of the `n` dice is on
its own. Then it is one still after any steps of any two. The numbers for the rows of faces add up
to one. (Two moves by the rule are the trade.) -/
theorem nearEven_rows (hg : ∀ k l, g (g k l) (g l k) = l) {r D : ℝ}
    (hr : ∀ c : Fin n → Fin (d + 2) → ℝ, (∀ i k, |c i k - evenly d| < r) →
      ∑ f : Fin n → Fin (d + 2), (∏ i, c i (f i) - evenly d ^ n) ^ 2 ≤ D)
    {w : Row (Fin (d + 1)) n} (h : ComesOfSteps (nearEven g r) w) :
    ∃ m : (Fin n → Fin (d + 2)) → ℝ, ∑ f, m f = 1 ∧ ∑ f, (m f - evenly d ^ n) ^ 2 ≤ D ∧
      (∑ f, m f • allApart fun i => faceUp (f i)) = w := by
  induction h with
  | apart x h =>
    choose c hc h1 hx using h
    refine ⟨fun f => ∏ i, c i (f i), ?_, hr c hc, ?_⟩
    · rw [← Fintype.prod_sum fun i k => c i k]
      exact Finset.prod_eq_one fun i _ => h1 i
    · rw [← allApart_byOdds, funext hx]
  | step i j hij _ ih =>
    obtain ⟨m, h1, h2, rfl⟩ := ih
    have a1 := tradedFaces_twice (d := d) hij
    have a2 := movedFaces_twice hg hij
    refine ⟨turned (tradedFaces i j) (movedFaces g i j) m, ?_, ?_, ?_⟩
    · rw [sum_turned a1 a2, h1]
    · rw [Finset.sum_congr rfl fun f _ => by rw [turned_even], sum_sq_turned a1 a2]
      exact h2
    · rw [stepAmong_mix, sum_turned_smul a1 a2]
      exact Finset.sum_congr rfl fun f _ => congrArg _ (stepAmong_apart g hij f).symm

/-- For each number `n` of dice there is a distance from even odds with this property: as long as
each die is on its own and its odds are nearer to even odds than this distance, the squares by
which the numbers for the rows of faces differ from the even number add up to no more than the
square of the even number. -/
theorem exists_near (d n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ c : Fin n → Fin (d + 2) → ℝ,
    (∀ i k, |c i k - evenly d| < r) →
      ∑ f : Fin n → Fin (d + 2), (∏ i, c i (f i) - evenly d ^ n) ^ 2 ≤ (evenly d ^ n) ^ 2 := by
  have hc : Continuous fun c : Fin n → Fin (d + 2) → ℝ =>
      ∑ f : Fin n → Fin (d + 2), (∏ i, c i (f i) - evenly d ^ n) ^ 2 := by fun_prop
  have h0 : ∑ f : Fin n → Fin (d + 2),
      (∏ i, (fun (_ : Fin n) (_ : Fin (d + 2)) => evenly d) i (f i) - evenly d ^ n) ^ 2 = 0 := by
    simp
  have h1 : 0 < (evenly d ^ n) ^ 2 := pow_pos (pow_pos (evenly_pos d) n) 2
  have h2 := (hc.tendsto fun (_ : Fin n) (_ : Fin (d + 2)) => evenly d).eventually
    (gt_mem_nhds (by rw [h0]; exact h1))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp h2
  refine ⟨r, hr, fun c h4 => (h3 ?_).le⟩
  refine (dist_pi_lt_iff hr).mpr fun i => (dist_pi_lt_iff hr).mpr fun k => ?_
  rw [Real.dist_eq]
  exact h4 i k

/-- The same distance for all numbers of dice up to `m`. -/
theorem exists_near_up_to (d m : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ n ≤ m, ∀ c : Fin n → Fin (d + 2) → ℝ,
    (∀ i k, |c i k - evenly d| < r) →
      ∑ f : Fin n → Fin (d + 2), (∏ i, c i (f i) - evenly d ^ n) ^ 2 ≤ (evenly d ^ n) ^ 2 := by
  induction m with
  | zero =>
    obtain ⟨r, hr, h⟩ := exists_near d 0
    refine ⟨r, hr, fun n hn => ?_⟩
    obtain rfl := Nat.le_zero.mp hn
    exact h
  | succ m ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨r', hr', h'⟩ := exists_near d (m + 1)
    refine ⟨min r r', lt_min hr hr', fun n hn c hc => ?_⟩
    rcases Nat.le_succ_iff.mp hn with h1 | rfl
    · exact h n h1 c fun i k => (hc i k).trans_le (min_le_left _ _)
    · exact h' c fun i k => (hc i k).trans_le (min_le_right _ _)

/-- **By chance, up to a given number of things.** Let two moves by the rule `g` be the trade. For
each number `m` there is a distance from even odds, such that for the kind whose ways are nearer
to even odds than this, and whose step moves only what sets the two apart, all answers come by
chance, whatever steps are taken, as long as there are no more than `m` things. -/
theorem nearEven_by_chance (hg : ∀ k l, g (g k l) (g l k) = l) (m : ℕ) : ∃ r : ℝ, 0 < r ∧
    ∀ n ≤ m, ∀ w : Row (Fin (d + 1)) n, ComesOfSteps (nearEven g r) w → ChancesOfRow w := by
  obtain ⟨r, hr, h⟩ := exists_near_up_to d m
  refine ⟨r, hr, fun n hn w hw => ?_⟩
  obtain ⟨m', h1, h2, rfl⟩ := nearEven_rows hg (h n hn) hw
  refine chances_of_mix (fun f => ?_) h1 fun f =>
    chances_of_allApart fun i => chances_of_faceUp (f i)
  have h3 : (m' f - evenly d ^ n) ^ 2 ≤ (evenly d ^ n) ^ 2 :=
    (Finset.single_le_sum (f := fun f => (m' f - evenly d ^ n) ^ 2) (fun f _ => sq_nonneg _)
      (Finset.mem_univ f)).trans h2
  have h4 : 0 < evenly d ^ n := pow_pos (evenly_pos d) n
  by_contra h5
  push Not at h5
  nlinarith

/-- **The demands 1, 2 and 3 are met** by the kind whose ways are near to even odds and whose step
moves only what sets the two apart, if two moves by the rule are the trade, however near the ways
are. -/
theorem nearEven_meets (hg : ∀ k l, g (g k l) (g l k) = l) {r : ℝ} (hr : 0 < r) (i : Fin 4)
    (hi : i ≠ 0) : Asks (nearEven g r) i := by
  fin_cases i
  · exact absurd rfl hi
  · intro q
    have hl : (Fin.last (d + 1) : Fin (d + 2)) ≠ q.castSucc := (Fin.castSucc_lt_last q).ne'
    let c : Fin (d + 2) → ℝ := fun k => evenly d +
      r / 2 * ((if k = q.castSucc then 1 else 0) - if k = Fin.last (d + 1) then 1 else 0)
    have c1 : ∀ k, |c k - evenly d| < r := by
      intro k
      simp only [c, add_sub_cancel_left]
      by_cases a1 : k = q.castSucc
      · have a2 : k ≠ Fin.last (d + 1) := fun h => hl (h.symm.trans a1)
        rw [ite_eq_left a1, ite_eq_right a2, abs_lt]
        constructor <;> linarith
      · rw [ite_eq_right a1]
        by_cases a2 : k = Fin.last (d + 1)
        · rw [ite_eq_left a2, abs_lt]
          constructor <;> linarith
        · rw [ite_eq_right a2, sub_zero, mul_zero, abs_zero]
          exact hr
    have c2 : ∑ k, c k = 1 := by
      simp only [c]
      rw [Finset.sum_add_distrib, sum_evenly, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    refine ⟨byOdds c, ⟨c, c1, c2, rfl⟩, byOdds fun _ => evenly d,
      ⟨fun _ => evenly d, fun k => by rwa [sub_self, abs_zero], sum_evenly d, rfl⟩, ?_, ?_⟩
    · intro h
      have h1 := congrFun h true
      rw [byOdds_yes, byOdds_yes] at h1
      simp only [c, ite_true, ite_eq_right hl.symm] at h1
      linarith
    · intro p hp
      have a1 : p.castSucc ≠ q.castSucc := fun h => hp (Fin.castSucc_injective _ h)
      have a2 : c p.castSucc = evenly d := by
        simp only [c]
        rw [ite_eq_right a1, ite_eq_right (Fin.castSucc_lt_last p).ne, sub_zero, mul_zero, add_zero]
      funext a
      cases a
      · rw [byOdds_no, byOdds_no, c2, sum_evenly, a2]
      · rw [byOdds_yes, byOdds_yes, a2]
  · rintro _ ⟨c, -, -, rfl⟩ _ ⟨e, -, -, rfl⟩
    exact twice_byOdds (apartStep_twice hg) c e
  · rintro _ ⟨c, -, -, rfl⟩ _ ⟨e, -, -, rfl⟩
    exact either_byOdds (apartStep_common g) c e

/-! ## Nothing but a chance below nought can go wrong -/

/-- **Rows told by numbers.** Let a step move only what sets the two apart, by a rule two moves of
which are the trade, and let each way of one thing be told by numbers for the faces that add up to
one. Then all that comes of steps is told by numbers for the rows of faces that add up to one.
(The numbers may be below nought.) -/
theorem apart_rows (hg : ∀ k l, g (g k l) (g l k) = l) {K : KindOfThing (Fin (d + 1))}
    (hs : K.step = apartStep g)
    (hw : ∀ x ∈ K.ways, ∃ c : Fin (d + 2) → ℝ, ∑ k, c k = 1 ∧ byOdds c = x)
    {w : Row (Fin (d + 1)) n} (h : ComesOfSteps K w) :
    ∃ m : (Fin n → Fin (d + 2)) → ℝ, ∑ f, m f = 1 ∧
      (∑ f, m f • allApart fun i => faceUp (f i)) = w := by
  induction h with
  | apart x h =>
    choose c h1 hx using fun i => hw _ (h i)
    refine ⟨fun f => ∏ i, c i (f i), ?_, by rw [← allApart_byOdds, funext hx]⟩
    rw [← Fintype.prod_sum fun i k => c i k]
    exact Finset.prod_eq_one fun i _ => h1 i
  | step i j hij _ ih =>
    obtain ⟨m, h1, rfl⟩ := ih
    have a1 := tradedFaces_twice (d := d) hij
    have a2 := movedFaces_twice hg hij
    refine ⟨turned (tradedFaces i j) (movedFaces g i j) m, by rw [sum_turned a1 a2, h1], ?_⟩
    rw [hs, stepAmong_mix, sum_turned_smul a1 a2]
    exact Finset.sum_congr rfl fun f _ => congrArg _ (stepAmong_apart g hij f).symm

/-- **Nothing but a chance below nought can go wrong.** Let a step move only what sets the two
apart, by a rule two moves of which are the trade, and let each way of one thing be told by
numbers for the faces that add up to one. If what has come of steps is no row of chances, then one
of its numbers is below nought. (So they always add up to one, and how likely the answers of the
others are never hangs on what the one is asked.) -/
theorem apart_only_below (hg : ∀ k l, g (g k l) (g l k) = l) {K : KindOfThing (Fin (d + 1))}
    (hs : K.step = apartStep g)
    (hw : ∀ x ∈ K.ways, ∃ c : Fin (d + 2) → ℝ, ∑ k, c k = 1 ∧ byOdds c = x)
    {w : Row (Fin (d + 1)) n} (h : ComesOfSteps K w) (hn : ¬ChancesOfRow w) :
    ∃ y a, w y a < 0 := by
  obtain ⟨m, h1, rfl⟩ := apart_rows hg hs hw h
  by_contra h2
  push Not at h2
  exact hn (chances_of_numbers h1
    (fun f => chances_of_allApart fun i => chances_of_faceUp (f i)) h2)

/-- The ways of the kind with all chances are told by numbers for the faces that add up to one. -/
theorem apartKind_numbers (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) :
    ∀ x ∈ (apartKind g).ways, ∃ c : Fin (d + 2) → ℝ, ∑ k, c k = 1 ∧ byOdds c = x :=
  fun _ hx => ⟨_, sum_readFace (hx.add_up 0), byOdds_readFace hx.add_up⟩

/-- So are the ways of the kind near to even odds. -/
theorem nearEven_numbers (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (r : ℝ) :
    ∀ x ∈ (nearEven g r).ways, ∃ c : Fin (d + 2) → ℝ, ∑ k, c k = 1 ∧ byOdds c = x := by
  rintro _ ⟨c, -, h1, rfl⟩
  exact ⟨c, h1, rfl⟩
end HalfATrade
