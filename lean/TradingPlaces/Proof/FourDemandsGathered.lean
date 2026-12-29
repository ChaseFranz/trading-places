import TradingPlaces.Proof.FourDemandsGatheredWorld
import TradingPlaces.Proof.JustQuantumSettled

/-!
# Any two things can trade places in two equal steps, whatever else there is: claims S and T
(part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The words are in `FourDemandsWords.lean` and were saved before any proof was begun. This is steps 4
and 5 of the argument by hand (a note that is not here).

What is proved here, in plain words:

* `four_demands_are_enough` (claim S, `FourAreEnough`): if a kind of thing with a finite list of
  questions, one at least, meets the four demands, then for some number `N` of levels, two or more,
  and some full list of questions each way of one thing is a way of a quantum thing, and a step is
  half the trade. This rests on the theorem of part 2 (`no_others`) and on nothing else that
  is not proved here.
* `one_thing_comes_about`: the same, and what can come about for *one* thing comes as near as one
  likes to each way of one quantum thing and to no other. This does not need claim O either.
* `everything_comes_about_of` (claim T, `EverythingComesAbout`): the same, and what can come about
  for `n` of the things comes as near as one likes to each way of `n` quantum things and to no
  other. **This takes claim O of part 4 (`TheListIsEnough`) as given.**
* `half_trade_on_all`: if a step is half the trade for two things that are each on their own in a
  way that is given, then it is half the trade on the tables of all Hermitian matrices.

The way: all that comes about meets the eight demands. So the theorem of part 2 (for one and
two), or claim O of part 4 (for any number), gives the levels, the list, and what a step
does to two that are each on their own. Such tables make up all tables of Hermitian matrices, and
both a step and half the trade go along with sums.
-/

namespace HalfATrade

open Gather AnyNumber Matrix Levels
open scoped ComplexOrder

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## Half the trade on all tables -/

namespace Gather

/-- The table of a matrix of pairs, as a rule that goes along with sums and with real factors. -/
def tableMap (E : Q → Matrix (Fin N) (Fin N) ℂ) : PairMat N →ₗ[ℝ] Both Q where
  toFun := table E
  map_add' R S := by
    funext p a q b
    simp only [table, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Pi.add_apply]
  map_smul' c R := by
    funext p a q b
    simp only [table_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem tableMap_apply (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : PairMat N) :
    tableMap E R = table E R := rfl

/-- Half the trade of a matrix of pairs, as a rule that goes along with sums and with real factors.
-/
noncomputable def turnMap (N : ℕ) : PairMat N →ₗ[ℝ] PairMat N where
  toFun R := halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ
  map_add' R S := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c R := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem turnMap_apply (R : PairMat N) :
    turnMap N R = halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ := rfl

/-- The table of any matrix of pairs is a steady pair. -/
theorem table_steady (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : PairMat N) :
    table E R ∈ steadyPairs Q := by
  refine steady_of_row ?_
  rw [← table_ofTwo]
  exact others_tableOfRow E _

/-- The tables that some Hermitian matrix has such that half the trade of it has the table after a
step. They are a space. -/
def halfTradedTables (E : Q → Matrix (Fin N) (Fin N) ℂ) (T : Both Q →ₗ[ℝ] Both Q) :
    Submodule ℝ (Both Q) where
  carrier := {s | ∃ R : PairMat N, R.IsHermitian ∧ tableMap E R = s ∧
    tableMap E (turnMap N R) = T s}
  zero_mem' := ⟨0, Matrix.isHermitian_zero, map_zero _, by simp only [map_zero]⟩
  add_mem' := by
    rintro s t ⟨R, hR, h1, h2⟩ ⟨S, hS, h3, h4⟩
    exact ⟨R + S, hR.add hS, by rw [map_add, h1, h3], by simp only [map_add, h2, h4]⟩
  smul_mem' := by
    rintro c s ⟨R, hR, h1, h2⟩
    refine ⟨c • R, ?_, by rw [map_smul, h1], by simp only [map_smul, h2]⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hR.eq, star_trivial]

end Gather

/-- **Half the trade on all tables.** Conditions: a full and finite list of questions, one at
least; in each way of one thing the chances add up to one, and after one step of two that were each
on their own how likely an answer of the one is does not hang on what the other is asked; each
question asks for something of its own; and for two things that are each on their own in ways that
are given there is a Hermitian matrix that has their table and that half the trade turns into one
with the table after a step. Then a step does what half the trade does on the tables of all
Hermitian matrices. -/
theorem half_trade_on_all [Fintype Q] [Nonempty Q] (hE : FullList E) {K : KindOfThing Q}
    (he : SteadyAtFirst K) (d1 : Asks K 1)
    (h : ∀ x ∈ K.ways, ∀ y ∈ K.ways, ∃ R : PairMat N, R.IsHermitian ∧ table E R = onTheirOwn x y ∧
      table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = K.step (onTheirOwn x y)) :
    ∀ R : PairMat N, R.IsHermitian →
      K.step (table E R) = table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) := by
  have h1 : steadyPairs Q ≤ halfTradedTables E K.step := by
    refine (pairs_enough he d1).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  intro R hR
  obtain ⟨R', hR', h2, h3⟩ := h1 (table_steady E R)
  obtain rfl := pair_table_tells hE hR' hR h2
  exact h3.symm

/-! ## Claim S -/

/-- **One thing.** Take any kind of thing with a finite list of questions, one at least, that meets
the four demands. Then for some number `N` of levels, two or more, and some full list of questions
each way of one thing is a way of a quantum thing with `N` levels, a step does what half the trade
does, and the ways of one thing that come about by steps, by tosses and by asking other things, the
rim counted in, are just the ways of one quantum thing. (This is claim S, and claim T for one thing.
It needs the theorem of part 2, and not claim O of part 4.) -/
theorem one_thing_comes_about : ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q),
    (∀ i, Asks K i) → ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      HalfTradedAs E K ∧ closure {w : Row Q 1 | ComesAbout K 1 w} = quantumRows E 1 := by
  intro Q _ _ K h
  obtain ⟨N, hN, -, E, hE, h1, h2⟩ := no_others Q (oneAndTwo (whatComesAbout K))
    (demands_of_asked (meets_the_eight h))
  refine ⟨N, hN, E, hE, ⟨?_, ?_⟩, ?_⟩
  · exact (ways_subset_one.trans subset_closure).trans h1.subset
  · refine half_trade_on_all hE (steady_at_first (h 0)) (h 1) fun x hx y hy => ?_
    exact h2 _ (own_comes_about hx hy)
  · ext w
    have h3 := mem_closure_one (whatComesAbout K) fun q a => w (fun _ => q) fun _ => a
    rw [rowOfOne_back] at h3
    refine h3.symm.trans ?_
    change _ ∈ closure (oneAndTwo (whatComesAbout K)).one ↔ _
    rw [h1]
    constructor
    · rintro ⟨r, hr, h4⟩
      refine ⟨ofOne r, ofOne_density.mpr hr, ?_⟩
      rw [table_ofOne, h4, rowOfOne_back]
    · rintro ⟨R, hR, rfl⟩
      refine ⟨toOne R, toOne_density.mpr hR, rowOfOne_injective ?_⟩
      rw [table_toOne, rowOfOne_back]

/-- **S. Four demands are enough.** Take any kind of thing with a finite list of questions, one at
least. Let the four demands be met: whatever steps are taken by any two of any number of things
that begin each on its own, all answers come by chance; each question asks for something of its
own; two steps are the trade for two that are each on their own; and if a toss has settled which of
the two is in which way, a step changes nothing. Then for some number `N` of levels, two or more,
and some full list of questions each way of one thing is a way of a quantum thing with `N` levels,
and a step does what half the trade does. -/
theorem four_demands_are_enough : FourAreEnough := by
  intro Q _ _ K h
  obtain ⟨N, hN, E, hE, h1, -⟩ := one_thing_comes_about Q K h
  exact ⟨N, hN, E, hE, h1⟩

/-! ## Claim T -/

/-- **T. Everything comes about, if claim O of part 4 holds.** Given is claim O
(`TheListIsEnough`): the eight demands of part 4 alone are enough. Then for any kind of
thing with a finite list of questions, one at least, that meets the four demands there are a number
`N` of levels, two or more, and a full list of questions such that each way of one thing is a way
of a quantum thing, a step does what half the trade does, and for each `n` the rows that come about
for `n` things by steps, by tosses and by asking some of them, the rim counted in, are just the
ways of `n` quantum things. -/
theorem everything_comes_about_of (h : TheListIsEnough) : EverythingComesAbout := by
  intro Q _ _ K hK
  obtain ⟨N, hN, E, hE, h1, h2⟩ := h Q (whatComesAbout K) (meets_the_eight hK)
  have h3 : ∀ {n : ℕ} {w : Row Q n}, ComesAbout K n w → w ∈ quantumRows E n := fun {n w} hw => by
    rw [← h1 n]
    exact subset_closure hw
  refine ⟨N, hN, E, hE, ⟨?_, ?_⟩, h1⟩
  · intro x hx
    obtain ⟨R, hR, h4⟩ := h3 (way_comes_about hx)
    refine ⟨toOne R, toOne_density.mpr hR, rowOfOne_injective ?_⟩
    rw [table_toOne, h4]
  · refine half_trade_on_all hE (steady_at_first (hK 0)) (hK 1) fun x hx y hy => ?_
    obtain ⟨R, hR, h4⟩ := h3 (own_comes_about hx hy)
    have h5 : table E (toTwo R) = onTheirOwn x y := rowOfTwo_injective (by rw [table_toTwo, h4])
    have h6 := h2 _ (own_comes_about hx hy)
    refine ⟨toTwo R, (toTwo_density.mpr hR).not_below.isHermitian, h5, ?_⟩
    rw [← step_table hE (toTwo_density.mpr hR), h5]
    exact h6.symm

end HalfATrade
