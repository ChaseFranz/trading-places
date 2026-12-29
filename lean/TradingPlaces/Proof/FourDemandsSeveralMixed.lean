import TradingPlaces.Proof.FourDemandsSeveralRead

/-!
# Four demands: single things and wholes side by side (part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Claim W gives wholes of several things a step of their own. Can single things and wholes both take
steps, in one and the same world?

What is proved here, in plain words:

* `single_things_and_wholes`: yes. There is a step for wholes as in claim W with which this holds.
  Begin with any number of wholes, all single things each on its own. Let any two single things take
  a step, or any two wholes, then again any two single things or any two wholes, as often as one
  likes, in any order. All answers of all single things still come by chance. **Nothing is taken as
  given here.**
* `wholes_can_step`: and a step of two wholes can be taken each time, and it settles how likely each
  row of answers of the single things is after it.
* `read_for_the_wholes`: **with claim O of part 4 (`TheListIsEnough`) taken as given,** what
  can come about for `m` wholes by steps of wholes, by tosses and by asking wholes, is just what the
  single things tell of the wholes, if only single things take steps, are tossed and are asked, the
  rim counted in.

The way: what is told of the wholes is told by the same matrix as what is told of the single things
(`Several.readWholes_table`). A step of two wholes turns this matrix by half the trade of the two.
So one stays among the ways of so many quantum things, whichever steps are taken.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped ComplexOrder

section Words

variable {Q : Type*} [Nonempty Q]

/-- **What comes of steps of single things and of steps of wholes.** There are `m` wholes of `n`
things each, and `T` is a step of two wholes. One begins with all single things each on its own, in
ways of one thing. Then any two single things take a step, or any two wholes, as often as one likes
and in any order. After a step of two wholes the single things answer so that how likely an answer
of the others is does not hang on what the one is asked, and so that what they tell of the wholes is
what the step `T` of the two makes of what they told of the wholes before. -/
inductive ComesOfAllSteps (K : KindOfThing Q) (m n : ℕ)
    (T : Both (OfSeveral Q n) →ₗ[ℝ] Both (OfSeveral Q n)) : Row Q (m * n) → Prop
  | apart (x : Fin (m * n) → Way Q) (h : ∀ i, x i ∈ K.ways) : ComesOfAllSteps K m n T (allApart x)
  | single {w : Row Q (m * n)} (i j : Fin (m * n)) (hij : i ≠ j)
      (h : ComesOfAllSteps K m n T w) : ComesOfAllSteps K m n T (stepAmong K.step i j w)
  | wholes {w w' : Row Q (m * n)} (i j : Fin m) (hij : i ≠ j) (h : ComesOfAllSteps K m n T w)
      (hs : OthersByThemselves w')
      (h' : readWholes m n w' = stepAmong T i j (readWholes m n w)) : ComesOfAllSteps K m n T w'

end Words

section Mixed

variable {Q : Type} [Fintype Q] [Nonempty Q] {K : KindOfThing Q} {N m n : ℕ}
  {E : Q → Matrix (Fin N) (Fin N) ℂ} {K' : KindOfThing (OfSeveral Q (n + 1))}

/-- **A step of two wholes, told by the single things.** The list `E` is full and finite, one
question at least, and the wholes, of one thing or more, are half traded with the list for several.
If the single things are in the way of a density matrix, then
there is just one row for the single things, among those in which how likely an answer of the others
is does not hang on what the one is asked, that tells of the wholes what a step of the two makes of
them; and it is a way of so many quantum things. -/
theorem wholes_can_step (hE : FullList E) (hKE' : HalfTradedAs (severalList E (n + 1)) K')
    {w : Row Q (m * (n + 1))} (hw : w ∈ quantumRows E (m * (n + 1))) {i j : Fin m} (hij : i ≠ j) :
    ∃ w' ∈ quantumRows E (m * (n + 1)),
      readWholes m (n + 1) w' = stepAmong K'.step i j (readWholes m (n + 1) w) ∧
        ∀ v, OthersByThemselves v →
          readWholes m (n + 1) v = stepAmong K'.step i j (readWholes m (n + 1) w) → v = w' := by
  obtain ⟨R, hR, rfl⟩ := hw
  have hF := fullList_severalList hE (n + 1)
  have h1 : Density (R.submatrix (wholesRows N m (n + 1)).symm (wholesRows N m (n + 1)).symm) :=
    density_submatrix _ hR
  have h2 := stepAmong_table hF hKE' h1.not_below.isHermitian hij
  have h3 := density_halfAt_turn i j h1
  have h4 : readWholes m (n + 1) (tableOfRow E ((halfAt i j *
      R.submatrix (wholesRows N m (n + 1)).symm (wholesRows N m (n + 1)).symm *
        (halfAt i j)ᴴ).submatrix (wholesRows N m (n + 1)) (wholesRows N m (n + 1)))) =
      stepAmong K'.step i j (readWholes m (n + 1) (tableOfRow E R)) := by
    rw [readWholes_table, readWholes_table, h2, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  refine ⟨_, ⟨_, density_submatrix (wholesRows N m (n + 1)) h3, rfl⟩, h4, fun v hv h5 => ?_⟩
  obtain ⟨S, hS, rfl⟩ := exists_matrix hE v hv
  rw [readWholes_tells hE hS (density_submatrix (wholesRows N m (n + 1)) h3).not_below.isHermitian
    (h5.trans h4.symm)]

/-- What comes of steps of single things and of steps of wholes is a way of so many quantum things.
The list `E` is full and finite, one question at least, the single things are half traded with it,
and the wholes, of one thing or more, with the list for several. -/
theorem quantum_of_all_steps (hE : FullList E) (hKE : HalfTradedAs E K)
    (hKE' : HalfTradedAs (severalList E (n + 1)) K') {w : Row Q (m * (n + 1))}
    (h : ComesOfAllSteps K m (n + 1) K'.step w) : w ∈ quantumRows E (m * (n + 1)) := by
  induction h with
  | apart x h => exact allApart_mem hE fun i => hKE.1 (h i)
  | single i j hij _ ih => exact stepAmong_mem hE hKE ih hij
  | wholes i j hij _ hs h' ih =>
    obtain ⟨w', h1, -, h2⟩ := wholes_can_step hE hKE' ih hij
    rw [h2 _ hs h']
    exact h1

end Mixed

/-- **Single things and wholes side by side, with nothing taken as given.** Take any kind of thing
with a finite list of questions, one at least, that meets the four demands, and wholes of `n + 1` of
the things, in the ways that can come about for them. There is a step for the wholes with which they
meet the four demands and with which for each number `m` this holds. Begin with `m` wholes, all
single things each on its own in one of its ways. Let any two single things take a step, or any two
wholes, as often as one likes, in any order. Then all answers of the single things come by chance,
and so do all answers of the wholes. -/
theorem single_things_and_wholes :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) → ∀ n : ℕ,
      ∃ K' : KindOfThing (OfSeveral Q (n + 1)),
        K'.ways = severalAsOne '' {w | ComesAbout K (n + 1) w} ∧ (∀ i, Asks K' i) ∧
          ∀ (m : ℕ) (w : Row Q (m * (n + 1))), ComesOfAllSteps K m (n + 1) K'.step w →
            ChancesOfRow w ∧ ChancesOfRow (readWholes m (n + 1) w) := by
  intro Q _ _ K hK n
  obtain ⟨N, -, E, hE, hKE, h1⟩ := several_half_traded_free Q K hK
  obtain ⟨hF, K', h2, h3, h4⟩ := h1 (n + 1)
  refine ⟨K', h2, h4, fun m w hw => ?_⟩
  obtain ⟨R, hR, rfl⟩ := quantum_of_all_steps hE hKE h3 hw
  refine ⟨chances_of_row hE hR, ?_⟩
  rw [readWholes_table]
  exact chances_of_row hF (density_submatrix _ hR)

/-- **What comes about for the wholes is what the single things tell of them.** Given is claim O of
part 4 (`TheListIsEnough`). Take any kind of thing with a finite list of questions, one at
least, that meets the four demands, and wholes of `n + 1` of the things, in the ways that can come
about for them. There is a step for the wholes with which they meet the four demands and with which
for each number `m` this holds: what can come about for `m` wholes by steps of wholes, by tosses and
by asking wholes, the rim counted in, is just what is told of the wholes by what can come about for
the `m * (n + 1)` single things by steps of single things, by tosses and by asking single things,
the rim counted in. -/
theorem read_for_the_wholes (h : TheListIsEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) → ∀ n : ℕ,
      ∃ K' : KindOfThing (OfSeveral Q (n + 1)),
        K'.ways = severalAsOne '' {w | ComesAbout K (n + 1) w} ∧ (∀ i, Asks K' i) ∧ ∀ m : ℕ,
          closure {v : Row (OfSeveral Q (n + 1)) m | ComesAbout K' m v} =
            readWholes m (n + 1) '' closure {w | ComesAbout K (m * (n + 1)) w} := by
  intro Q _ _ K hK n
  obtain ⟨N, -, E, hE, hKE, h1⟩ := several_half_traded_free Q K hK
  obtain ⟨hF, K', h2, h3, h4⟩ := h1 (n + 1)
  refine ⟨K', h2, h4, fun m => ?_⟩
  rw [everything_comes_about_whichever_list h h4 hF h3 m,
    everything_comes_about_whichever_list h hK hE hKE _]
  ext v
  constructor
  · rintro ⟨R, hR, rfl⟩
    refine ⟨_, ⟨_, density_submatrix (wholesRows N m (n + 1)) hR, rfl⟩, ?_⟩
    rw [readWholes_table, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
    exact ⟨_, density_submatrix _ hR, (readWholes_table E R).symm⟩

end HalfATrade
