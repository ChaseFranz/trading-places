import TradingPlaces.Proof.FourDemandsGatheredLess
import Mathlib.Analysis.Convex.Hull

/-!
# Four demands are enough: first the steps, then the asking, then one toss (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

`ComesAbout` lets steps, tosses and asking follow each other in any order. This is step 5 of the
argument by hand (a note that is not here): the order does not matter.

What is proved here, in plain words, for a finite list of questions, one at least, and a kind of
thing that meets the four demands:

* `comes_about_in_order`: what can come about for `n` things is just the convex hull of what is
  *left over* (`LeftOver`): begin with things that are each on their own, take steps, and then let
  all but `n` of the things answer. So nothing is lost if all steps come first, then all asking,
  and at the end one toss between finitely many ways.

The way: all that comes about is gathered (`Gathered`), that is, a sum of parts of rows that come
of steps, with factors from nought on. A part that is not nought is left over, but for its size.
And what is left over comes about: the others are asked one after the other. None of the answers on
the way has the chance nought, for otherwise the part were nought.
-/

namespace HalfATrade

open Gather AnyNumber

variable {Q : Type*} {K : KindOfThing Q}

namespace Gather

/-! ## The sum of all chances does not hang on the questions -/

/-- If how likely the answers of the others are never hangs on what the one is asked, then the sum
of all chances does not hang on the questions. -/
theorem total_same {n : ℕ} {w : Row Q n} (hw : OthersByThemselves w) (y y' : Fin n → Q) :
    ∑ a, w y a = ∑ a, w y' a := by
  have h1 : ∀ (z : Fin n → Q) (i : Fin n) (q : Q),
      ∑ a, w (Function.update z i q) a = ∑ a, w z a := by
    intro z i q
    have h2 := sum_twice i (w (Function.update z i q))
    have h3 := sum_twice i (w z)
    simp only [hw i z _ q] at h2
    linarith
  have h2 : ∀ s : Finset (Fin n), ∑ a, w (s.piecewise y' y) a = ∑ a, w y a := by
    intro s
    induction s using Finset.induction with
    | empty => rw [Finset.piecewise_empty]
    | insert i s _ ih => rw [Finset.piecewise_insert, h1, ih]
  rw [← h2 Finset.univ, Finset.piecewise_univ]

/-- In a part, too, how likely the answers of the others are does not hang on what the one is
asked. -/
theorem others_partOf {n m : ℕ} {e : Fin n → Fin m} (he : Function.Injective e) {v : Row Q m}
    (hv : OthersByThemselves v) (y : Fin m → Q) (a : Fin m → Bool) :
    OthersByThemselves (partOf e v y a) := by
  intro i y' a' q
  simp only [partOf, extend_update he]
  exact hv _ _ _ _

end Gather

/-! ## What is left over -/

/-- **Left over.** Take any number `m` of things in a way that comes of steps alone. Let all answer
but the `n` things at the places `e 0`, `e 1` and so on. If they can answer so, the `n` things are
left over in the way `w`. (`p` is how likely these answers are.) -/
def LeftOver (K : KindOfThing Q) {n : ℕ} (w : Row Q n) : Prop :=
  ∃ (m : ℕ) (e : Fin n → Fin m) (v : Row Q m) (y : Fin m → Q) (a : Fin m → Bool) (p : ℝ),
    Function.Injective e ∧ ComesOfSteps K v ∧ p ≠ 0 ∧ (∀ y', ∑ a', partOf e v y a y' a' = p) ∧
      w = fun y' a' => partOf e v y a y' a' / p

namespace Gather

/-- A place that is not among those of `e` is filled first, or it is filled with the others. -/
theorem insertNth_extend {γ : Type*} {n m : ℕ} (i : Fin (m + 1)) {e : Fin n → Fin m}
    (he : Function.Injective e) (f : Fin n → γ) (g : Fin (m + 1) → γ) :
    Fin.insertNth (α := fun _ => γ) i (g i) (Function.extend e f fun j => g (i.succAbove j)) =
      Function.extend (fun j => i.succAbove (e j)) f g := by
  have he' : Function.Injective fun j => i.succAbove (e j) := Fin.succAbove_right_injective.comp he
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨l, hk⟩
  · rw [hk, Fin.insertNth_apply_same, Function.extend_apply']
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne _ _ hj
  · rw [hk, Fin.insertNth_apply_succAbove]
    by_cases hl : ∃ j, e j = l
    · obtain ⟨j, rfl⟩ := hl
      rw [he.extend_apply]
      exact (he'.extend_apply _ _ j).symm
    · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply']
      rintro ⟨j, hj⟩
      exact hl ⟨j, Fin.succAbove_right_injective hj⟩

/-- The one at `i` is not among those that are left. To hear it first changes nothing. -/
theorem partOf_heard {n m : ℕ} (i : Fin (m + 1)) (e : Fin n → Fin m) (he : Function.Injective e)
    (v : Row Q (m + 1)) (y : Fin (m + 1) → Q) (a : Fin (m + 1) → Bool) :
    partOf e (andTheOneAt i v (y i) (a i)) (fun j => y (i.succAbove j))
      (fun j => a (i.succAbove j)) = partOf (fun j => i.succAbove (e j)) v y a := by
  funext y' a'
  simp only [partOf, andTheOneAt, insertNth_extend i he]

/-- **All but some answer, one after the other.** If a row comes about, and all things but those at
`e` can answer as in `a`, then the things at `e` come about in the way in which they are then.
Condition: in each row that comes about there are chances. -/
theorem heard_one_by_one
    (hc : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ChancesOfRow w) {n : ℕ} :
    ∀ {m : ℕ} {v : Row Q m}, ComesAbout K m v → ∀ (e : Fin n → Fin m), Function.Injective e →
      ∀ (y : Fin m → Q) (a : Fin m → Bool) (p : ℝ), p ≠ 0 → (∀ y', ∑ a', partOf e v y a y' a' = p) →
        ComesAbout K n fun y' a' => partOf e v y a y' a' / p := by
  intro m
  induction m with
  | zero =>
    intro v hv e he y a p hp hsum
    have hn : n = 0 := by
      by_contra h
      exact (e ⟨0, Nat.pos_of_ne_zero h⟩).elim0
    subst hn
    have e1 : partOf e v y a = v := by
      funext y' a'
      rw [partOf, Subsingleton.elim (Function.extend e y' y) y', Subsingleton.elim
        (Function.extend e a' a) a']
    rw [e1] at hsum ⊢
    have h1 := (hc 0 v hv).add_up y
    rw [hsum] at h1
    simpa only [h1, div_one] using hv
  | succ m ih =>
    intro v hv e he y a p hp hsum
    by_cases hs : Function.Surjective e
    · -- nobody has to answer
      let σ := Equiv.ofBijective e ⟨he, hs⟩
      have h2 : partOf e v y a =
          fun y' a' => v (fun i => y' (σ.symm i)) fun i => a' (σ.symm i) := by
        funext y' a'
        have h3 : Function.extend e y' y = fun i => y' (σ.symm i) := by
          funext i
          obtain ⟨j, rfl⟩ := hs i
          rw [he.extend_apply]
          exact congrArg y' (σ.symm_apply_apply j).symm
        have h4 : Function.extend e a' a = fun i => a' (σ.symm i) := by
          funext i
          obtain ⟨j, rfl⟩ := hs i
          rw [he.extend_apply]
          exact congrArg a' (σ.symm_apply_apply j).symm
        rw [partOf, h3, h4]
      have h3 := numbered_anew (fun n w hw => (hc n w hw).add_up) hv σ.symm
      rw [h2] at hsum ⊢
      have h4 := (hc _ _ h3).add_up fun i => y (σ i)
      have h5 : p = 1 := (hsum fun i => y (σ i)).symm.trans h4
      simpa only [h5, div_one] using h3
    · -- one of those that are not left answers first
      obtain ⟨i, hi⟩ : ∃ i, ∀ j, e j ≠ i := by
        by_contra h
        push Not at h
        exact hs h
      choose e' he' using fun j => (Fin.exists_succAbove_eq (hi j))
      have e2 : e = fun j => i.succAbove (e' j) := funext fun j => (he' j).symm
      have he'' : Function.Injective e' := fun j k hjk => he (by rw [← he' j, ← he' k, hjk])
      have hv' := hc _ _ hv
      set v1 := andTheOneAt i v (y i) (a i) with hv1
      have h1 : OthersByThemselves v1 := others_andTheOneAt hv'.others_by_themselves i _ _
      have h0 : ∀ y a, 0 ≤ v1 y a := fun _ _ => hv'.not_below _ _
      set r := ∑ b, v1 (fun j => y (i.succAbove j)) b with hr
      have h2 : ∀ x, ∑ b, v1 x b = r := fun x => total_same h1 _ _
      have h3 := partOf_heard i e' he'' v y a
      rw [← e2] at h3
      have hr0 : r ≠ 0 := by
        intro h
        apply hp
        rw [← hsum fun _ => y i]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [← h3]
        have h4 := h2 (Function.extend e' (fun _ => y i) fun j => y (i.succAbove j))
        rw [h] at h4
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => h0 _ b).mp h4 _ (Finset.mem_univ _)
      have h5 := ih (.heard i (y i) (a i) r hr0 hv h2) e' he'' (fun j => y (i.succAbove j))
        (fun j => a (i.succAbove j)) (p / r) (div_ne_zero hp hr0) (by
          intro y'
          rw [← hsum y', ← h3, Finset.sum_div]
          rfl)
      have h6 : (fun y' a' => partOf e v y a y' a' / p) = fun y' a' =>
          partOf e' (fun x a => v1 x a / r) (fun j => y (i.succAbove j))
            (fun j => a (i.succAbove j)) y' a' / (p / r) := by
        funext y' a'
        rw [← h3]
        simp only [partOf]
        field_simp
        rfl
      rw [h6]
      exact h5

/-- What is left over comes about. Condition: in each row that comes about there are chances. -/
theorem comesAbout_of_leftOver
    (hc : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ChancesOfRow w) {n : ℕ} {w : Row Q n}
    (h : LeftOver K w) : ComesAbout K n w := by
  obtain ⟨m, e, v, y, a, p, he, hv, hp, hsum, rfl⟩ := h
  exact heard_one_by_one hc (comesAbout_of_steps hv) e he y a p hp hsum

/-- What is gathered is nought, or it is a positive multiple of something in the convex hull of
what is left over. Conditions: each row that comes of steps has chances, and there is a question.
-/
theorem gathered_in_hull [Nonempty Q]
    (h0 : ∀ (m : ℕ) (v : Row Q m), ComesOfSteps K v → ChancesOfRow v) {n : ℕ} {w : Row Q n}
    (h : Gathered K w) :
    w = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ v ∈ convexHull ℝ {v : Row Q n | LeftOver K v}, w = t • v := by
  induction h with
  | @part m e he v hv y a =>
    have h1 := others_partOf he (h0 m v hv).others_by_themselves y a
    have h2 : ∀ y' a', 0 ≤ partOf e v y a y' a' := fun _ _ => (h0 m v hv).not_below _ _
    obtain ⟨q⟩ := ‹Nonempty Q›
    set p := ∑ a', partOf e v y a (fun _ => q) a' with hp
    have h3 : ∀ y', ∑ a', partOf e v y a y' a' = p := fun y' => total_same h1 _ _
    by_cases hp0 : p = 0
    · refine .inl ?_
      funext y' a'
      have h4 := h3 y'
      rw [hp0] at h4
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => h2 _ b).mp h4 _ (Finset.mem_univ _)
    · have hp1 : 0 < p := lt_of_le_of_ne (Finset.sum_nonneg fun b _ => h2 _ b) (Ne.symm hp0)
      refine .inr ⟨p, hp1, _, subset_convexHull ℝ _ ⟨m, e, v, y, a, p, he, hv, hp0, h3, rfl⟩, ?_⟩
      funext y' a'
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
  | sum _ _ h1 h2 =>
    rcases h1 with rfl | ⟨t, ht, v, hv, rfl⟩
    · rwa [zero_add]
    · rcases h2 with rfl | ⟨r, hr, u, hu, rfl⟩
      · rw [add_zero]
        exact .inr ⟨t, ht, v, hv, rfl⟩
      · have hs : 0 < t + r := by positivity
        refine .inr ⟨t + r, hs, (t / (t + r)) • v + (r / (t + r)) • u,
          convex_convexHull ℝ _ hv hu (by positivity) (by positivity) (by field_simp), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  | size t ht _ h1 =>
    rcases ht.eq_or_lt with rfl | ht
    · exact .inl (zero_smul _ _)
    · rcases h1 with rfl | ⟨r, hr, u, hu, rfl⟩
      · exact .inl (smul_zero _)
      · exact .inr ⟨t * r, by positivity, u, hu, by rw [smul_smul]⟩

end Gather

/-- **First the steps, then the asking, then one toss.** Take a kind of thing with a finite list of
questions, one at least, that meets the four demands. What can come about for `n` things, by steps,
by tosses and by asking some of the things in any order, is just the convex hull of what is left
over: some number of things begin each on its own, any two of them take a step, again and again,
and then all but `n` of them answer. -/
theorem comes_about_in_order [Fintype Q] [Nonempty Q] (h : ∀ i, Asks K i) (n : ℕ) :
    {w : Row Q n | ComesAbout K n w} = convexHull ℝ {w : Row Q n | LeftOver K w} := by
  have hc : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ChancesOfRow w := fun n w hw =>
    chances_of_comesAbout h hw
  have h1 : convexHull ℝ {w : Row Q n | LeftOver K w} ⊆ {w : Row Q n | ComesAbout K n w} :=
    convexHull_min (fun w hw => comesAbout_of_leftOver hc hw) (convex_comesAbout K n)
  refine Set.Subset.antisymm (fun w hw => ?_) h1
  obtain ⟨q⟩ := ‹Nonempty Q›
  have : Nonempty Q := ⟨q⟩
  have h2 := (hc n w hw).add_up fun _ => q
  have hg := gathered_of_comesAbout (fun m v hv => (h 0 m v hv).not_below) hw
  rcases gathered_in_hull (h 0) hg with rfl | ⟨t, ht, v, hv, rfl⟩
  · simp at h2
  · have h3 := (hc n v (h1 hv)).add_up fun _ => q
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h3, mul_one] at h2
    rw [h2, one_smul]
    exact hv

end HalfATrade
