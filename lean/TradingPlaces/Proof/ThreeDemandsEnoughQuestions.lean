import TradingPlaces.Proof.ThreeDemandsEnoughPairs
import Mathlib.Analysis.Convex.Topology

/-!
# Three demands are enough: leave out the idle questions (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is step 11 (d) of the argument by hand (a note that is not here), and the part of (e) that
speaks of questions. Nothing is asked of the list of questions. So the answers to some of them may
be told by the answers to the others. Here a shorter list is found that tells all and holds no such
question.

What is proved here, in plain words, for a finite list of questions:

* `exists_short`: there are some of the questions that tell all lists of numbers in a space `V`
  apart, and none of them can be left out.
* `exists_told`: then the answers to all questions are sums of those to these few, with fixed
  numbers.
* `difference_of_ways`: take a convex set of ways of one thing. Whatever sums and factors make of
  these ways, and has the sum nought for each question, is a multiple of the difference of two of
  these ways.
* `own_question`: so each question of the short list asks for something of its own: there are two
  ways that differ, among the questions of the short list, in this one alone.
-/

namespace HalfATrade

open AnyNumber Gather

namespace Three

variable {Q : Type*}

/-! ## Some of the questions are enough -/

/-- The questions in `S` tell the lists of `V` that have the sum nought: only the list that is
nought everywhere has nought for each yes to a question in `S`. -/
def TellsOf (V : Submodule ℝ (Way Q)) (S : Finset Q) : Prop :=
  ∀ x ∈ V, (∀ q, x q true + x q false = 0) → (∀ q ∈ S, x q true = 0) → x = 0

/-- **A short list.** For a finite list of questions there is a set `S` of them that tells the lists
of `V`, and to each question of `S` there is a list in `V` that has the sum nought, that is not
nought for this question, and that is nought for all others of `S`. -/
theorem exists_short [Fintype Q] (V : Submodule ℝ (Way Q)) : ∃ S : Finset Q, TellsOf V S ∧
    ∀ q ∈ S, ∃ x ∈ V, (∀ p, x p true + x p false = 0) ∧ x q true ≠ 0 ∧
      ∀ p ∈ S, p ≠ q → x p true = 0 := by
  classical
  have h0 : TellsOf V Finset.univ := by
    intro x _ h1 h2
    funext q b
    have h3 := h2 q (Finset.mem_univ q)
    have h4 := h1 q
    cases b
    · simp only [Pi.zero_apply]
      linarith
    · exact h3
  obtain ⟨S, hS⟩ := (Set.toFinite {S : Finset Q | TellsOf V S}).exists_minimal ⟨_, h0⟩
  refine ⟨S, hS.prop, fun q hq => ?_⟩
  by_contra hno
  push Not at hno
  have h1 : TellsOf V (S.erase q) := by
    intro x hx h2 h3
    by_cases h4 : x q true = 0
    · refine hS.prop x hx h2 fun p hp => ?_
      by_cases hpq : p = q
      · rw [hpq, h4]
      · exact h3 p (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    · obtain ⟨p, hp, hpq, h5⟩ := hno x hx h2 h4
      exact absurd (h3 p (Finset.mem_erase.mpr ⟨hpq, hp⟩)) h5
  have h2 : S ≤ S.erase q := hS.le_of_le h1 (Finset.erase_subset q S)
  exact absurd (h2 hq) (Finset.notMem_erase q S)

/-- **The short list tells the long one.** Conditions: in each list of `V` the sum of yes and no is
the same for each question; the questions in `S` tell the lists of `V`; and there is a question in
`S`. Then the answers to all questions are sums of those to the questions in `S`, with fixed
numbers, for each list in `V`. -/
theorem exists_told [Finite Q] {V : Submodule ℝ (Way Q)} (hV : V ≤ steadySums Q) {S : Finset Q}
    (hS : TellsOf V S) (hne : S.Nonempty) :
    ∃ k : Q → Bool → S → Bool → ℝ, Told (Subtype.val : S → Q) k V := by
  classical
  let f : V →ₗ[ℝ] Way S := readWay (Subtype.val : S → Q) ∘ₗ V.subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h
    have h1 : ∀ q ∈ S, ∀ b, x q b = 0 := fun q hq b => congrFun (congrFun h ⟨q, hq⟩) b
    obtain ⟨r, hr⟩ := hne
    refine Subtype.ext (hS x hx (fun q => ?_) fun q hq => h1 q hq true)
    rw [hV hx q r, h1 r hr, h1 r hr, add_zero]
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let k : Q → Bool → S → Bool → ℝ := fun q b p c => (g (Pi.single p (Pi.single c 1)) : Way Q) q b
  have h1 : spreadWay k = V.subtype ∘ₗ g := by
    refine LinearMap.pi_ext' fun p => LinearMap.pi_ext' fun c => LinearMap.ext_ring ?_
    funext q b
    simp only [LinearMap.comp_apply, LinearMap.single_apply, spreadWay_apply]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single c]
    · simp only [Pi.single_eq_same, mul_one]
      rfl
    · intro d _ hd
      simp [Pi.single_eq_of_ne hd]
    · simp
    · intro r _ hr
      simp [Pi.single_eq_of_ne hr]
    · simp
  refine ⟨k, fun x hx => ?_⟩
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)

/-! ## Differences of ways -/

/-- Whatever sums and factors make of a convex set that is not empty is a multiple of one of its
points less a multiple of another one, with factors from nought on. -/
theorem two_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    (hne : C.Nonempty) {v : E} (hv : v ∈ Submodule.span ℝ C) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ v = s • x - t • y := by
  obtain ⟨z, hz⟩ := hne
  induction hv using Submodule.span_induction with
  | mem x hx =>
    exact ⟨x, hx, z, hz, 1, 0, zero_le_one, le_rfl, by rw [one_smul, zero_smul, sub_zero]⟩
  | zero => exact ⟨z, hz, z, hz, 0, 0, le_rfl, le_rfl, by simp⟩
  | add v v' _ _ h h' =>
    obtain ⟨x, hx, y, hy, s, t, hs, ht, rfl⟩ := h
    obtain ⟨x', hx', y', hy', s', t', hs', ht', rfl⟩ := h'
    obtain ⟨x₂, hx₂, h1⟩ := hC.exists_mem_add_smul_eq hx hx' hs hs'
    obtain ⟨y₂, hy₂, h2⟩ := hC.exists_mem_add_smul_eq hy hy' ht ht'
    refine ⟨x₂, hx₂, y₂, hy₂, s + s', t + t', add_nonneg hs hs', add_nonneg ht ht', ?_⟩
    rw [h1, h2]
    abel
  | smul c v _ h =>
    obtain ⟨x, hx, y, hy, s, t, hs, ht, rfl⟩ := h
    rcases le_total 0 c with hc | hc
    · refine ⟨x, hx, y, hy, c * s, c * t, mul_nonneg hc hs, mul_nonneg hc ht, ?_⟩
      rw [smul_sub, smul_smul, smul_smul]
    · refine ⟨y, hy, x, hx, -c * t, -c * s, mul_nonneg (neg_nonneg.mpr hc) ht,
        mul_nonneg (neg_nonneg.mpr hc) hs, ?_⟩
      module

/-- **Differences.** Take a convex set of ways of one thing in which the chances add up to one for
each question. Whatever sums and factors make of these ways, and has the sum nought for some
question, is a multiple of the difference of two of these ways. -/
theorem difference_of_ways {C : Set (Way Q)} (hC : Convex ℝ C) (hne : C.Nonempty)
    (h1 : ∀ x ∈ C, ∀ q, x q true + x q false = 1) {v : Way Q} (hv : v ∈ Submodule.span ℝ C)
    {r : Q} (h0 : v r true + v r false = 0) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ t : ℝ, v = t • (x - y) := by
  obtain ⟨x, hx, y, hy, s, t, -, -, rfl⟩ := two_of_convex hC hne hv
  refine ⟨x, hx, y, hy, s, ?_⟩
  have e1 := h1 x hx r
  have e2 := h1 y hy r
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
  have e3 : s = t := by linear_combination h0 - s * e1 + t * e2
  rw [smul_sub, ← e3]

/-! ## The ways of one thing that come about -/

variable {W : Beginning Q}

/-- The ways of one thing that come about are a convex set. -/
theorem convex_oneWays (W : Beginning Q) : Convex ℝ (oneWays W) := by
  intro x hx y hy a b ha hb hab
  have e : b = 1 - a := by linarith
  subst e
  exact CanComeAbout.toss a ha (by linarith) hx hy

/-- By the first demand each way of one thing that comes about has chances. -/
theorem chances_oneWays (d0 : AsksOfAny W 0) {x : Way Q} (hx : x ∈ oneWays W) : ChancesOfOne x :=
  chances_one_of_row (d0 1 _ hx)

/-- By the first demand all that sums and factors make of the ways of one thing that come about has
steady sums. -/
theorem waySpan_steady (d0 : AsksOfAny W 0) : waySpan W ≤ steadySums Q := by
  refine Submodule.span_le.mpr fun x hx p q => ?_
  rw [(chances_oneWays d0 hx).add_up, (chances_oneWays d0 hx).add_up]

/-- **Each question of the short list asks for something of its own.** Conditions: whatever comes
about has chances, one thing can come about in some way, and there is a list in the span of the ways
of one thing that has the sum nought, that is not nought for the question `q`, and that is nought
for all other questions of `S`. Then two ways of one thing that come about differ in `q` and in no
other question of `S`. -/
theorem own_question (d0 : AsksOfAny W 0) (hne : (oneWays W).Nonempty) {S : Finset Q} {q : Q}
    {v : Way Q} (hv : v ∈ waySpan W) (h0 : ∀ p, v p true + v p false = 0) (hq : v q true ≠ 0)
    (hp : ∀ p ∈ S, p ≠ q → v p true = 0) :
    ∃ x ∈ oneWays W, ∃ y ∈ oneWays W, x q ≠ y q ∧ ∀ p ∈ S, p ≠ q → x p = y p := by
  have h1 : ∀ x ∈ oneWays W, ∀ q, x q true + x q false = 1 := fun x hx =>
    (chances_oneWays d0 hx).add_up
  obtain ⟨x, hx, y, hy, t, rfl⟩ := difference_of_ways (convex_oneWays W) hne h1 hv (h0 q)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hq hp
  have ht : t ≠ 0 := left_ne_zero_of_mul hq
  refine ⟨x, hx, y, hy, fun h => ?_, fun p hpS hpq => ?_⟩
  · rw [h, sub_self, mul_zero] at hq
    exact hq rfl
  · have h2 := (mul_eq_zero.mp (hp p hpS hpq)).resolve_left ht
    have h3 := h1 x hx p
    have h4 := h1 y hy p
    funext b
    cases b <;> linarith

end Three

end HalfATrade
