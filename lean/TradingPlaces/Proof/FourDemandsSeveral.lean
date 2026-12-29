import TradingPlaces.Proof.FourDemandsSeveralLists
import TradingPlaces.Proof.FourDemandsGatheredOffRim
import TradingPlaces.Proof.FourDemandsBackFew

/-!
# Four demands: things of things are things (part 5, claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is step 8 of the argument by hand (a note that is not here). The words are in `FourDemandsWords.lean`
and were saved before any proof was begun.

What is proved here, in plain words:

* `things_of_things_are_things_of` (claim W, `SeveralAreAThing`), **with claim O of part 4
  (`TheListIsEnough`) taken as given**: if a kind of thing with a finite list of questions, one at
  least, meets the four demands, then any number of the things, taken as one, in the ways that can
  come about, are again a kind of thing that meets the four demands, with a step of its own.
* `several_half_traded`: the same, and what kind of thing it is: `n` things with `N` levels each,
  taken as one, are a quantum thing with `N ^ n` levels, asked the questions side by side. Its ways,
  the rim counted in, are all the ways of such a quantum thing, and a step is half the trade.

The way: what comes about for `n` things is quantum, and off the rim all of it comes about just so
(part one, `off_the_rim_comes_about`). So for each question to the whole there are two ways that
differ in this question alone: take two density matrices that do, and mix each half and half with
the middle, so that they are off the rim (`differ_off_the_rim`). As a step take a linear map that is
half the trade of two groups on the tables of Hermitian matrices (part two, `exists_step`). Then the
way back from quantum things to the demands (part two, `demands_of_quantum`) does the rest.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped ComplexOrder

/-! ## Two ways off the rim that differ in one question alone -/

section Differ

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- The middle is off the rim: no eigenvalue of it is nought. -/
theorem posDef_middle (hN : 0 < N) : (middle N).PosDef :=
  Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr hN))

/-- **Two ways off the rim that differ in one question alone.** For a full list and each question
`q` of it there are two Hermitian matrices with the trace one, all eigenvalues above nought, whose
chances differ for the question `q` and for no other. -/
theorem differ_off_the_rim (hE : FullList E) (q : Q) :
    ∃ r s : Matrix (Fin N) (Fin N) ℂ, r.PosDef ∧ r.trace = 1 ∧ s.PosDef ∧ s.trace = 1 ∧
      chances E r q ≠ chances E s q ∧ ∀ p, p ≠ q → chances E r p = chances E s p := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr hE.nonempty
  obtain ⟨r, s, hr, hs, h1, h2⟩ := differ_in_one hE q
  have half : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have hd : ∀ {t : Matrix (Fin N) (Fin N) ℂ}, Density t →
      ((1 / 2 : ℝ) • t + (1 - 1 / 2 : ℝ) • middle N).PosDef := fun ht =>
    ((posDef_middle hN).smul half).posSemidef_add (ht.not_below.smul (by norm_num))
  have ht : ∀ {t : Matrix (Fin N) (Fin N) ℂ}, Density t →
      ((1 / 2 : ℝ) • t + (1 - 1 / 2 : ℝ) • middle N).trace = 1 := fun ht =>
    (ht.mix (density_middle hN) (by norm_num) (by norm_num)).trace_one
  refine ⟨_, _, hd hr, ht hr, hd hs, ht hs, fun h => h1 ?_, fun p hp => ?_⟩
  · funext a
    have h3 := congrFun h a
    rw [chances_toss, chances_toss] at h3
    simp only [tossOne] at h3
    linarith
  · funext a
    rw [chances_toss, chances_toss]
    simp only [tossOne, h2 p hp]

/-- **Each question asks for something of its own** (the demand 1), if the list is full and each way
of a quantum thing that is off the rim is there. -/
theorem demand_one_off_the_rim (hE : FullList E) {K : KindOfThing Q}
    (h : ∀ r : Matrix (Fin N) (Fin N) ℂ, r.PosDef → r.trace = 1 → chances E r ∈ K.ways) :
    Asks K 1 := by
  intro q
  obtain ⟨r, s, hr, hr1, hs, hs1, h1, h2⟩ := differ_off_the_rim hE q
  exact ⟨_, h r hr hr1, _, h s hs hs1, h1, h2⟩

end Differ

/-! ## Several as one -/

section Main

variable {Q : Type} [Nonempty Q] {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- If the table of each matrix off the rim comes about for `n` things, then each way off the rim
of the one quantum thing with `N ^ n` levels comes about for the `n` taken as one. -/
theorem several_off_the_rim {K : KindOfThing Q}
    (h : ∀ R : Mat N n, R.PosDef → R.trace = 1 → ComesAbout K n (tableOfRow E R))
    {r : Matrix (Fin (N ^ n)) (Fin (N ^ n)) ℂ} (hr : r.PosDef) (hr1 : r.trace = 1) :
    chances (severalList E n) r ∈ severalAsOne '' {w | ComesAbout K n w} := by
  have h1 : (r.submatrix (rowsOf N n).symm (rowsOf N n).symm).PosDef :=
    hr.submatrix (rowsOf N n).symm.injective
  have h2 : (r.submatrix (rowsOf N n).symm (rowsOf N n).symm).trace = 1 :=
    (density_submatrix (rowsOf N n).symm ⟨hr.posSemidef, hr1⟩).trace_one
  refine ⟨_, h _ h1 h2, ?_⟩
  rw [several_of_table_list E h2, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
    Matrix.submatrix_id_id]

end Main

/-- **Several quantum things, half traded.** Given is claim O of part 4
(`TheListIsEnough`). Take any kind of thing with a finite list of questions, one at least, that
meets the four demands. Then there are a number `N` of levels, two or more, and a full list `E` of
questions such that the things are quantum things, half traded, and for each number `n` (nought,
too) there is a kind of thing whose ways are just what can come about for `n` of the things, taken
as one, such that: it is a quantum thing with `N ^ n` levels, half traded, that is asked the full
list `severalList E n`; and it meets the four demands. -/
theorem several_half_traded (h : TheListIsEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
        ∀ n, FullList (severalList E n) ∧ ∃ K' : KindOfThing (OfSeveral Q n),
          K'.ways = severalAsOne '' {w | ComesAbout K n w} ∧
            HalfTradedAs (severalList E n) K' ∧ ∀ i, Asks K' i := by
  intro Q _ _ K hK
  obtain ⟨N, hN, E, hE, h1, h2⟩ := off_the_rim_comes_about h Q K hK
  refine ⟨N, hN, E, hE, h1, fun n => ?_⟩
  have hF := fullList_severalList hE n
  obtain ⟨T, hT⟩ := exists_step hF
  have h3 : HalfTradedAs (severalList E n) ⟨severalAsOne '' {w | ComesAbout K n w}, T⟩ := by
    refine ⟨?_, hT⟩
    rintro _ ⟨w, hw, rfl⟩
    exact several_mem ((h2 n).1 w hw)
  exact ⟨hF, _, rfl, h3, demands_of_quantum hF h3
    (demand_one_off_the_rim hF fun r hr hr1 => several_off_the_rim (h2 n).2 hr hr1)⟩

/-- **W. Things of things are things, if claim O of part 4 holds.** Given is claim O
(`TheListIsEnough`): the eight demands of part 4 alone are enough. Take any kind of thing
with a finite list of questions, one at least, that meets the four demands. Take any number of the
things as one, one at least, in the ways that can come about by steps of any two, by tosses, and by
asking some of the things. What the whole can be asked is a question each for some of them, one at
least, and yes stands for: each one who is asked says yes. Then this is again a kind of thing that
meets the four demands, with a step of its own. -/
theorem things_of_things_are_things_of (h : TheListIsEnough) : SeveralAreAThing := by
  intro Q _ _ K hK n _
  obtain ⟨N, -, E, -, -, h1⟩ := several_half_traded h Q K hK
  obtain ⟨-, K', h2, -, h3⟩ := h1 n
  exact ⟨K', h2, h3⟩

end HalfATrade
