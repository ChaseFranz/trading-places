import TradingPlaces.Proof.FourDemandsGatheredDemands
import TradingPlaces.Proof.ThreeDemandsEnough
import TradingPlaces.Proof.ThreeDemandsGroupsDoings
import TradingPlaces.Proof.ThreeDemandsGroupsExact

/-!
# Three demands: the step of pairs is not made of steps of single things (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

By *things of things are things* pairs of the things have a step *of their own*. Is it perhaps made
of steps of the single things? The words of the claim are in `ThreeDemandsGroupsOwnWords.lean`. They
were written before any proof of it was begun.

What is proved here, in plain words:

* `pairs_have_a_step_of_their_own` (the claim `PairsHaveAStepOfTheirOwn`), **with nothing taken as
  given**: no. Whichever step the pairs have with which two steps are the trade and with which
  nothing happens where there is nothing to trade: no doing of the four single things among
  themselves, by steps of any two of them and by tosses, does what this step does, and none comes
  nearer to it than some fixed distance. (Nothing is said of what could be done with the help of
  further things.)

The way: suppose there were doings as near as one likes. In matrices each of them is a mean of turns
that keep what steps of single things keep (`among_rule`). Such means are a closed and bounded set
(`isCompact_hull`, `isCompact_kept`), so there would be one that does just what the step of the
pairs does, for all four single things that are each on their own. But there is none
(`no_rule_does_it`).

(For four demands `wholes_have_a_step_of_their_own` in `FourDemandsSeveralOwnStep.lean` says that no
row of steps does the same as one step of the pairs, the usual one. New here: the three demands;
tosses are allowed; none comes near, either; and it holds for each step that the demands allow for
the pairs. What the steps of single things keep is that of `Pairs.no_product`: two determinants that
are the same.)
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several Three
open scoped Kronecker ComplexOrder Topology

namespace Three

section Limit

variable {Q : Type} [Nonempty Q] {N : ℕ}

omit [Nonempty Q] in
/-- What a rule makes of a matrix of four things, told of the two pairs, goes along with nearness.
-/
theorem continuous_told (F : OfSeveral Q 2 → Matrix (Fin (N ^ 2)) (Fin (N ^ 2)) ℂ) (R : Mat N 4)
    (o : Fin 2 → OfSeveral Q 2) (a : Fin 2 → Bool) :
    Continuous fun t : LinearRule (Fin 4 → Fin N) =>
      rowOfTwo (table F (asPairs (ruled t R))) o a := by
  have h1 : Continuous fun t : LinearRule (Fin 4 → Fin N) => asPairs (ruled t R) :=
    ((continuous_ruled R).matrix_submatrix _ _).matrix_submatrix _ _
  have h2 : Continuous fun s : OfSeveral Q 2 → Bool → OfSeveral Q 2 → Bool → ℝ =>
      s (o 0) (a 0) (o 1) (a 1) := by fun_prop
  exact h2.comp ((continuous_table F).comp h1)

end Limit

end Three

/-- **Pairs have a step of their own.** Let the three demands be met for single things, with a
finite list of questions, one at least, and let a thing be in more than one way. Take pairs of the
things as things. At the beginning let a single pair be there in just the ways that can come about
for two of the things, and let several pairs be there together as one likes. Let the pairs have any
step for which two steps are the trade, for any two pairs that are each on their own, and which
changes nothing where a toss has settled which of two pairs is in which way. Then there is a number
above nought, such that this holds: whatever the four single things of two pairs do among
themselves, by steps of any two of them and by tosses, there is a way of the four things that can
come about, and there are questions to the two pairs and answers, for which the chance after this
doing differs by this number or more from the chance after a step of the two pairs. Nothing is taken
as given here. -/
theorem pairs_have_a_step_of_their_own : PairsHaveAStepOfTheirOwn := by
  intro Q _ _ W hW hm V hV d1 d2
  obtain ⟨N, hN, E, hE, hT, hc⟩ := three_are_enough_for_one Q W hW hm
  have hspan := single_ways_enough hE (by omega) hc
  by_contra hno
  push Not at hno
  -- doings as near as one likes, and the means of turns that go with them
  have h1 : ∀ k : ℕ, ∃ f, AmongThemselves W 4 f ∧ ∀ w, CanComeAbout W 4 w → ∀ o a,
      |readWholes 2 2 (f w) o a - stepAmong V.step 0 1 (readWholes 2 2 w) o a| <
        1 / ((k : ℝ) + 1) := fun k => hno _ (by positivity)
  choose f hf hnear using h1
  choose t ht htf using fun k => among_rule hE.not_below hT (hf k)
  have hC : IsCompact (convexHull ℝ (turnRule '' keptBySteps hN)) :=
    isCompact_hull ((isCompact_kept hN).image continuous_turnRule)
  obtain ⟨t0, ht0, φ, hφ, hlim⟩ := hC.tendsto_subseq fun k =>
    convexHull_mono (Set.image_mono (rowsOfHalves_kept hN)) (ht k)
  -- the limit does just what the step of the pairs does
  refine no_rule_does_it hE hN hspan hV d1 d2 ht0 fun r hr => rowOfTwo_injective ?_
  funext o a
  have hR : (product r : Mat N 4).IsHermitian :=
    product_isHermitian fun i => (hr i).1.not_below.isHermitian
  have hw : CanComeAbout W 4 (tableOfRow E (product r : Mat N 4)) := by
    obtain ⟨X, Y, hX, hY, h2⟩ := pairs_of_four hE.not_below hr
    rw [h2]
    exact pairs_come hE.not_below hX.density.not_below.isHermitian
      hY.density.not_below.isHermitian hX.comes hY.comes
  have h2 : ∀ k, |rowOfTwo (table (severalList E 2) (asPairs (ruled (t k) (product r)))) o a -
      rowOfTwo (V.step (table (severalList E 2) (asPairs (product r)))) o a| <
        1 / ((k : ℝ) + 1) := by
    intro k
    have h3 := hnear k _ hw o a
    rwa [(htf k _ hR).2, read_asPairs, read_asPairs, Gather.stepAmong_two] at h3
  have h3 := ((continuous_told (severalList E 2) (product r) o a).tendsto t0).comp hlim
  refine tendsto_nhds_unique h3 ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [Real.dist_eq]
  exact (h2 (φ k)).le

end HalfATrade
