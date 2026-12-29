import TradingPlaces.Proof.FourDemandsWorldsDice
import Mathlib.Analysis.Convex.Combination

/-!
# Four demands: with dice, too, everything comes about (part 5)

**What is proved here.**

* `what_comes_about_convex`: for each kind of thing, what can come about is closed under odds
  between finitely many rows.
* `what_comes_about_with_dice`: whatever the rule is by which a step moves the faces, what can
  come about for `n` dice, by steps, by tosses and by asking, is just what odds of rows of `n`
  faces give, and each such odds occur. (For claim T this is the twin with dice in the place of
  quantum things. Here nothing has to be said of the rim.)

**The way, in plain words.** Rows of sure faces are there from the start, and tosses make all odds
of them. The other way round: a step moves rows of sure faces to such rows. And if one of the dice
has answered, the rows of faces that do not fit the answer fall out, and the odds of the others
are scaled.
-/

namespace HalfATrade

variable {d n : ℕ} {g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)}

/-- **Odds between what can come about.** For each kind of thing: if finitely many rows can come
about, then so can each mixture of them by odds. -/
theorem what_comes_about_convex {Q : Type*} (K : KindOfThing Q) (n : ℕ) :
    Convex ℝ {w : Row Q n | ComesAbout K n w} := by
  intro w hw v hv a b ha hb hab
  have e : a • w + b • v = tossRow a w v := by
    funext y c
    have hb' : b = 1 - a := by linarith
    simp only [tossRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb']
  change ComesAbout K n (a • w + b • v)
  rw [e]
  exact .toss a ha (by linarith) hw hv

/-- If numbers not below nought are carried over by a map `p`, their sum stays, and what they give
stays. -/
theorem carried_over {X Y V : Type*} [Fintype X] [Fintype Y] [AddCommGroup V] [Module ℝ V]
    (p : X → Y) {m : X → ℝ} (h0 : ∀ x, 0 ≤ m x) (S : Y → V) : ∃ m' : Y → ℝ, (∀ y, 0 ≤ m' y) ∧
      ∑ y, m' y = ∑ x, m x ∧ ∑ y, m' y • S y = ∑ x, m x • S (p x) := by
  classical
  refine ⟨fun y => ∑ x with p x = y, m x, fun y => Finset.sum_nonneg fun x _ => h0 x,
    Finset.sum_fiberwise _ _ _, ?_⟩
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ p _)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

/-- One of the dice that show the faces `f` for sure is asked `q`: how likely it says `b`, times
the row of the others. -/
theorem sure_heard (i : Fin (n + 1)) (f : Fin (n + 1) → Fin (d + 2)) (q : Fin (d + 1)) (b : Bool) :
    andTheOneAt i (allApart fun m => faceUp (f m)) q b =
      faceUp (f i) q b • allApart fun m => faceUp (f (i.succAbove m)) := by
  funext y a
  simp only [andTheOneAt, allApart, Pi.smul_apply, smul_eq_mul]
  rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  congr 1
  exact Finset.prod_congr rfl fun m _ => by
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- What can come about with dice is told by odds of rows of faces, whatever the rule is by which
a step moves the faces. -/
theorem odds_of_what_comes_about {w : Row (Fin (d + 1)) n} (h : ComesAbout (die g) n w) :
    ∃ m : (Fin n → Fin (d + 2)) → ℝ, Odds m ∧
      (∑ f, m f • allApart fun i => faceUp (f i)) = w := by
  induction h with
  | apart x h =>
    choose c hc hx using h
    exact ⟨_, odds_product hc, by rw [← allApart_byOdds, funext hx]⟩
  | step i j hij _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    obtain ⟨m', h1, h2, h3⟩ := carried_over (movedFaces g i j) hm.1
      fun f => allApart fun r => faceUp (f r)
    refine ⟨m', ⟨h1, h2.trans hm.2⟩, h3.trans ?_⟩
    rw [stepAmong_mix]
    exact Finset.sum_congr rfl fun f _ =>
      congrArg _ (stepAmong_sure hij (die_step g (f i) (f j))).symm
  | toss c h0 h1 _ _ ihw ihv =>
    obtain ⟨m, hm, rfl⟩ := ihw
    obtain ⟨m', hm', rfl⟩ := ihv
    refine ⟨fun f => c * m f + (1 - c) * m' f, ⟨fun f => ?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg h0 (hm.1 f)) (mul_nonneg (sub_nonneg.mpr h1) (hm'.1 f))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm.2, hm'.2]
      ring
    · funext y a
      simp only [tossRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
  | @heard n w i q b M hM _ hs ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    have e : ∀ y a, andTheOneAt i (∑ f, m f • allApart fun r => faceUp (f r)) q b y a =
        ∑ f, m f * (faceUp (f i) q b * allApart (fun r => faceUp (f (i.succAbove r))) y a) := by
      intro y a
      have e1 : andTheOneAt i (∑ f, m f • allApart fun r => faceUp (f r)) q b y a =
          ∑ f, m f * andTheOneAt i (allApart fun r => faceUp (f r)) q b y a := by
        simp only [andTheOneAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [e1]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [sure_heard]
      rfl
    have hc : ∀ f : Fin (n + 1) → Fin (d + 2), 0 ≤ m f * faceUp (f i) q b := fun f =>
      mul_nonneg (hm.1 f) ((chances_of_faceUp _).not_below q b)
    have hM1 : ∑ f, m f * faceUp (f i) q b = M := by
      rw [← hs fun _ => q]
      simp only [e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        (chances_of_allApart fun r => chances_of_faceUp (f (i.succAbove r))).add_up, mul_one]
    have hM0 : 0 ≤ M := by
      rw [← hM1]
      exact Finset.sum_nonneg fun f _ => hc f
    obtain ⟨m', h1, h2, h3⟩ := carried_over (fun (f : Fin (n + 1) → Fin (d + 2)) r =>
      f (i.succAbove r)) (m := fun f => m f * faceUp (f i) q b / M)
      (fun f => div_nonneg (hc f) hM0) fun f => allApart fun r => faceUp (f r)
    refine ⟨m', ⟨h1, ?_⟩, h3.trans ?_⟩
    · rw [h2, ← Finset.sum_div, hM1, div_self hM]
    · funext y a
      rw [e, Finset.sum_div]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun f _ => by ring

/-- **With dice, too, everything comes about.** Take dice with `d + 2` faces, all odds as ways of
one, and a step that moves the faces by any rule. What can come about for `n` of them, by steps of
any two, by tosses and by asking one and going by its answer, is just what odds of rows of `n`
faces give, all such odds counted in. -/
theorem what_comes_about_with_dice (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (n : ℕ) :
    {w | ComesAbout (die g) n w} = {w | ∃ m : (Fin n → Fin (d + 2)) → ℝ, Odds m ∧
      (∑ f, m f • allApart fun i => faceUp (f i)) = w} := by
  refine Set.Subset.antisymm (fun w hw => odds_of_what_comes_about hw) ?_
  rintro _ ⟨m, hm, rfl⟩
  exact (what_comes_about_convex (die g) n).sum_mem (fun f _ => hm.1 f) hm.2
    fun f _ => .apart _ fun i => sure_is_way g ⟨f i, rfl⟩

end HalfATrade
