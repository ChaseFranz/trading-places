import TradingPlaces.Proof.FourDemandsGatheredSide

/-!
# Four demands are enough: all that comes about meets the eight demands (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is step 3 of the argument by hand (a note that is not here). Given is a kind of thing that meets the
four demands. Take as the ways in which `n` things can be together all that comes about for `n`
things by steps, by tosses and by asking some of the things.

What is proved here, in plain words, for a finite list of questions, one at least:

* `meets_the_eight`: with these ways, and with the same step of two, all eight demands of
  part 4 are met (`Asked`). So what those demands say beforehand of how things can be
  together comes out here.
* `demands_of_asked`: and if the eight demands of part 4 are met for any number of things,
  then the first eight demands of part 1 are met by one of them and by two of them
  (`Demand`).

The way: the demands 0 to 4 are what was collected in the files before this one. In part 4 a
step of two among others is written with the chances of the two *given* what the others answer.
Since a step goes along with sums, this is the same as `stepAmong` where the others can answer so.
Where they cannot, all chances of the two with these answers are nought, before the step and after
it.
-/

namespace HalfATrade

open AnyNumber

variable {Q : Type*} {K : KindOfThing Q}

namespace Gather

/-! ## The step of two in the words of part 4 -/

/-- If no chance is below nought and the others cannot answer so, then the table of the two is
nought. -/
theorem theTwoAt_eq_zero {n : ℕ} {w : Row Q n} (h0 : ∀ y a, 0 ≤ w y a) (h1 : OthersByThemselves w)
    {i j : Fin n} (hij : i ≠ j) (y : Fin n → Q) (a : Fin n → Bool)
    (h : othersAnswer w i j y a = 0) : theTwoAt w i j y a = 0 := by
  have h2 : ∀ p b q d, 0 ≤ theTwoAt w i j y a p b q d := fun p b q d => h0 _ _
  funext p b q d
  have h3 : ∑ b, ∑ d, theTwoAt w i j y a p b q d = 0 := by
    rw [← fourTogether_apply, fourTogether_steady (theTwoAt_steady h1 hij y a) p q (y i) (y j)]
    exact h
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    Finset.sum_nonneg fun d _ => h2 p b q d).mp h3 b (Finset.mem_univ b)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => h2 p b q d).mp h4 d (Finset.mem_univ d)

/-- **The step of two in the words of part 4 is the step among others.** Conditions: no
chance is below nought, how likely the answers of the others are does not hang on what the one is
asked, the two are not the same, and the step goes along with sums. -/
theorem stepOfTwo_eq (T : Both Q →ₗ[ℝ] Both Q) {n : ℕ} {w : Row Q n} (h0 : ∀ y a, 0 ≤ w y a)
    (h1 : OthersByThemselves w) {i j : Fin n} (hij : i ≠ j) :
    stepOfTwo T i j w = stepAmong T i j w := by
  funext y a
  rw [stepOfTwo, stepAmong]
  by_cases h : othersAnswer w i j y a = 0
  · rw [h, zero_mul, theTwoAt_eq_zero h0 h1 hij y a h, map_zero]
    rfl
  · have e : (fun p b q d => theTwoAt w i j y a p b q d / othersAnswer w i j y a) =
        (othersAnswer w i j y a)⁻¹ • theTwoAt w i j y a := by
      funext p b q d
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [e, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ h]

end Gather

open Gather

/-! ## All that comes about -/

/-- **All that comes about,** as the ways in which any number of things can be together, with the
step that is given. -/
def whatComesAbout (K : KindOfThing Q) : Many Q where
  rows n := {w | ComesAbout K n w}
  step := K.step

namespace Gather

/-- Each way of one thing that is given comes about. -/
theorem way_comes_about {x : Way Q} (hx : x ∈ K.ways) : ComesAbout K 1 (rowOfOne x) := by
  rw [← allApart_one]
  exact .apart _ fun _ => hx

/-- Two things, each on its own in one of the ways that are given, come about. -/
theorem own_comes_about {x y : Way Q} (hx : x ∈ K.ways) (hy : y ∈ K.ways) :
    ComesAbout K 2 (rowOfTwo (onTheirOwn x y)) := by
  rw [← allApart_two]
  refine .apart _ fun i => ?_
  fin_cases i
  · exact hx
  · exact hy

theorem ways_subset_one : K.ways ⊆ (whatComesAbout K).one := fun _ hx => way_comes_about hx

end Gather

/-- **What comes about is convex:** with two rows it holds all that lie between them. Nothing is
asked of the kind of thing. -/
theorem convex_comesAbout (K : KindOfThing Q) (n : ℕ) :
    Convex ℝ {w : Row Q n | ComesAbout K n w} := by
  intro w hw v hv a b ha hb hab
  have e : b = 1 - a := by linarith
  subst e
  exact .toss a ha (by linarith) hw hv

/-- What comes of steps comes about. -/
theorem Gather.comesAbout_of_steps {n : ℕ} {w : Row Q n} (h : ComesOfSteps K w) :
    ComesAbout K n w := by
  induction h with
  | apart x hx => exact .apart x hx
  | step i j hij _ ih => exact .step i j hij ih

/-- **All that comes about meets the eight demands** of part 4. Conditions: a finite list of
questions, one at least, and the four demands are met. -/
theorem meets_the_eight [Fintype Q] [Nonempty Q] (h : ∀ i, Asks K i) :
    ∀ i, Asked (whatComesAbout K) i := by
  have he := steady_at_first (h 0)
  have hc : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ChancesOfRow w := fun n w hw =>
    chances_of_comesAbout h hw
  have hs : ∀ s ∈ (whatComesAbout K).two, s ∈ steadyPairs Q := fun s hs =>
    steady_of_row (hc 2 _ hs).others_by_themselves
  intro i
  fin_cases i
  · exact hc
  · exact ⟨fun n w hw v hv c h0 h1 => .toss c h0 h1 hw hv, fun s _ t _ c _ _ => by
      have e : ∀ s t : Both Q, toss c s t = c • s + (1 - c) • t := fun _ _ => rfl
      rw [e, e]
      exact (K.step.map_add _ _).trans (by rw [map_smul, map_smul]; rfl)⟩
  · intro q
    obtain ⟨x, hx, y, hy, hne, hsame⟩ := h 1 q
    exact ⟨x, ways_subset_one hx, y, ways_subset_one hy, hne, hsame⟩
  · exact fun n w hw c hc' => one_more_comes_about (fun m v hv => (hc m v hv).add_up) hw hc'
  · exact fun n w hw i q b m hm hsum => .heard i q b m hm hw hsum
  · intro n w hw i j hij
    have e := stepOfTwo_eq K.step (hc n w hw).not_below (hc n w hw).others_by_themselves hij
    change ComesAbout K n (stepOfTwo K.step i j w)
    rw [e]
    exact .step i j hij hw
  · exact fun s hs' => twice_on_pairs he (h 1) (h 2) s (hs s hs')
  · intro x hx
    refine alike_on_ways he (h 1) (h 3) fun p q => ?_
    have h1 := chances_one_of_row (hc 1 _ hx)
    rw [h1.add_up, h1.add_up]

/-! ## One of them and two of them -/

/-- One of the things, two of them, and the step of two, in the words of part 1. -/
def oneAndTwo (M : Many Q) : World Q where
  one := M.one
  two := M.two
  step := M.step

/-- **From any number of things to one and two.** If the eight demands of part 4 are met for
any number of things, then one of them and two of them meet the first eight demands of
part 1. -/
theorem demands_of_asked {M : Many Q} (h : ∀ i, Asked M i) :
    ∀ i, i ≠ 8 → Demand (oneAndTwo M) i := by
  have h1 : ∀ x ∈ M.one, ChancesOfOne x := fun x hx => chances_one_of_row (h 0 1 _ hx)
  have h2 : ∀ s ∈ M.two, ChancesOfTwo s := fun s hs => chances_two_of_row (h 0 2 _ hs)
  intro i hi
  fin_cases i
  · exact ⟨h1, h2⟩
  · exact ⟨fun x hx y hy c h0 h1 => (h 1).1 1 _ hx _ hy c h0 h1, fun s hs t ht c h0 h1 =>
      ⟨(h 1).1 2 _ hs _ ht c h0 h1, (h 1).2 s hs t ht c h0 h1⟩⟩
  · exact h 2
  · exact fun x hx y hy => h 3 1 _ hx y hy
  · intro s hs q b hne
    have hs' : rowOfTwo s ∈ M.rows (1 + 1) := hs
    have e : ∀ (x : Fin 1 → Q) (a : Fin 1 → Bool), andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a =
        s (x 0) (a 0) q b := by
      intro x a
      simp only [andTheOneAt, rowOfTwo, Fin.insertNth_last']
      rfl
    have h3 := h 4 1 _ hs' (Fin.last 1) q b (otherSays s q b) hne (by
      intro x
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
      simp only [e, Fintype.sum_bool]
      exact (h2 s hs).other_by_itself q b (x 0) q)
    have e1 : (fun x a => andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a / otherSays s q b) =
        rowOfOne (onceHeard s q b) := by
      funext x a
      rw [e]
      rfl
    rw [e1] at h3
    exact h3
  · exact fun s hs => step_mem_two M (h 0) (h 5) hs
  · exact h 6
  · exact h 7
  · exact absurd rfl hi

end HalfATrade
