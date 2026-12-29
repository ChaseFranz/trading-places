import TradingPlaces.Proof.JustQuantumTools

/-!
# Just the quantum things: from the sheets to the words of chance (part 2)

The words are those of `JustQuantumWords.lean`; they were saved before any proof was begun. This
file has the last part of the proof. It takes the third joint, the sentence `CoreOfSheets` in
`JustQuantumSheets.lean`, as a condition where it needs it. That sentence is not shown here.

*What is proved.*

* `just_the_quantum_things` (claim F), given the joint: if all demands but the last are met, one
  thing is a quantum thing with `N` levels for some `N` from two on, there are `N` times `N` less
  one questions, and a step is half a trade.
* `each_of_them` (claim G), without the joint: for each `N` from two on there are full lists of
  questions, and for each of these there is such a world.
* `just_these`, given the joint: which closed sets of ways can be those of a thing that is traded by
  halves.
* `names_leave_two` (claim H), without this joint: with the names of yes and no there are two
  levels.
* `none_of_the_eight` (claim I), without the joint: none of the first eight demands can go.

*The way, in plain words.*

1. In a world that meets all demands but the last, the leanings of the ways of one thing, with the
   rim, are a body `S`, and one linear map `T` of all sheets does what the step does
   (`body_and_step`). The joint says of these two that `S` is what density matrices give, and that
   `T` turns the matrix of pairs by half the trade.
2. Chances and leanings tell each other, and so do tables and sheets. So this is said of the ways
   and of the step (`what_the_joint_gives`).
3. The number of questions: the matrix one and the matrices of the questions are a basis of all
   matrices with `N` rows, and these have `N` times `N` dimensions.
4. For G: the world of the density matrices meets the demands (`Levels.quantum_meets`), and the ways
   which density matrices give are a closed set, so the rim adds nothing.
5. For H: all nine demands leave three questions (`just_three`), and `3 + 1 = N * N` leaves `N = 2`.
6. For I: the eight worlds of `HalfATradeCanBe.lean` have one question or four, and neither 2 nor
   5 is a square. -/

namespace HalfATrade
namespace JustWorld

open Matrix
open Levels
open World_ hiding answer table
open Worlds hiding table sheet_trade sheet_toss leaning_otherNames
open scoped Kronecker ComplexOrder

/-- The body of the joint, said of the ways: the ways which density matrices give are those whose
leanings density matrices give. -/
theorem ways_of_leanings {Q : Type*} {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    leansBy '' {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re} =
      quantumWays E := by
  ext x
  constructor
  · rintro ⟨X, ⟨r, hr, hX⟩, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [← leansBy_of_matrix E hr.trace_one, funext hX]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨r, hr, fun q => rfl⟩, leansBy_of_matrix E hr.trace_one⟩

/-- **What the joint gives for a world.** Let the joint (`CoreOfSheets`) hold. Let a world with a
finite list of questions, not empty, meet all demands but the names of yes and no, where *still a
thing* need be met only after one step of two that were each on its own. Then for some `N` from
two on there are `N` times `N` less one questions and a full list of matrices with `N` rows for
them; the ways of one thing, with the rim, are those which density matrices give; and one linear
map of all sheets does what the step does and turns the matrix of pairs by half the trade. -/
theorem what_the_joint_gives (core : CoreOfSheets) {Q : Type} [Fintype Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, i ≠ 4 → i ≠ 8 → Demand W i) (h4 : StillAfterOneStep W) :
    ∃ N, 2 ≤ N ∧ Fintype.card Q + 1 = N ^ 2 ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      closure W.one = quantumWays E ∧ ∃ T : Sheet Q →ₗ[ℝ] Sheet Q,
        (∀ s ∈ W.two, T (sheet s) = sheet (W.step s)) ∧
        ∀ F : Sheet Q, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian ∧
          sheetOf E R = F ∧ sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = T F := by
  classical
  obtain ⟨h1, h2, h3, h5, T, hT, h6, h7, h8⟩ := body_and_step h h4
  obtain ⟨N, hN, E, hE, hS, hR⟩ := core Q (closure (leanings W)) T h1 h2 h3 h5 h6 h7 h8
  have hcard := hE.card_add_one
  rw [Fintype.card_fin] at hcard
  refine ⟨N, hN, hcard, E, hE, ?_, T, hT, hR⟩
  have d0 := h 0 (by decide) (by decide)
  rw [closure_of_ways fun x hx => (d0.1 x hx).add_up]
  change leansBy '' closure (leanings W) = _
  rw [hS, ways_of_leanings]

/-- The same in the words of `QuantumThingsHalfTraded`. -/
theorem half_traded_of_sheets {Q : Type*} {N : ℕ} {W : World Q}
    (h0 : ∀ s ∈ W.two, ChancesOfTwo s) (h5 : ∀ s ∈ W.two, W.step s ∈ W.two)
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) (hone : closure W.one = quantumWays E)
    {T : Sheet Q →ₗ[ℝ] Sheet Q} (hT : ∀ s ∈ W.two, T (sheet s) = sheet (W.step s))
    (hR : ∀ F : Sheet Q, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian ∧
      sheetOf E R = F ∧ sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = T F) :
    QuantumThingsHalfTraded N W := by
  refine ⟨E, hE, hone, fun s hs => ?_⟩
  obtain ⟨R, hR1, hR2, hR3⟩ := hR (sheet s)
  refine ⟨R, hR1, ?_, ?_⟩
  · rw [table_of_sheet, hR2, unsheet_sheet (tells_of (h0 s hs))]
  · rw [table_of_sheet, hR3, hT s hs, unsheet_sheet (tells_of (h0 _ (h5 s hs)))]

end JustWorld

open JustWorld Levels Worlds
open scoped ComplexOrder

/-- **F. Just the quantum things, given the joint.** Let the joint (`CoreOfSheets`) hold. Let a
world with a finite list of questions, not empty, meet all demands but the last, that yes and no
are only names. Then for some `N` from two on there are `N` times `N` less one questions, the ways
of one thing, with the rim, are those which the density matrices with `N` rows give for a full
list of questions, and a step turns the matrix of pairs by half the trade. -/
theorem just_the_quantum_things (core : CoreOfSheets) : JustTheQuantumThings := by
  intro Q _ _ W h
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  obtain ⟨N, hN, hcard, E, hE, hone, T, hT, hR⟩ :=
    what_the_joint_gives core (fun i _ hi => h i hi) (World_.still_after_one_step h3 h4 h5)
  exact ⟨N, hN, hcard, half_traded_of_sheets (h 0 (by decide)).2 h5 hE hone hT hR⟩

/-- The world of the density matrices for a full list of questions is one of quantum things, half
traded. -/
theorem JustWorld.quantum_half_traded {Q : Type*} [Fintype Q] {N : ℕ}
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) :
    QuantumThingsHalfTraded N (quantum E) := by
  refine ⟨E, hE, (quantumWays_closed hE).closure_eq, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact ⟨R, hR.not_below.isHermitian, rfl, (step_table hE hR).symm⟩

/-- **G. Each of them.** For each `N` from two on there is a full list of `N` times `N` less one
questions with matrices with `N` rows. And for each full list of questions, finite in number, with
matrices with `N` rows, there is a world in which one thing can be in just the ways that density
matrices give, in which all demands but the last are met, and in which a step is half a trade. -/
theorem each_of_them : EachOfThem := by
  intro N hN
  refine ⟨?_, fun Q _ E hE => ⟨quantum E, rfl, quantum_meets hE, quantum_half_traded hE⟩⟩
  obtain ⟨E, hE, -⟩ := exists_fullList N (by omega)
  exact ⟨E, hE⟩

/-- **Which things can be traded by halves, given the joint.** Let the joint (`CoreOfSheets`)
hold. Take a finite list of questions, not empty, and any closed set of ways. There is a world
whose things can be in just these ways and in which all demands but the last are met, if and only
if for some `N` from two on these are the ways which the density matrices with `N` rows give for a
full list of questions. -/
theorem just_these (core : CoreOfSheets) : JustThese := by
  intro Q _ _ X hX
  constructor
  · rintro ⟨W, rfl, h⟩
    obtain ⟨N, hN, -, E, hE, hone, -⟩ := just_the_quantum_things core Q W h
    exact ⟨N, hN, E, hE, by rw [← hone, hX.closure_eq]⟩
  · rintro ⟨N, hN, E, hE, rfl⟩
    obtain ⟨W, h1, h2, -⟩ := (each_of_them N hN).2 Q E hE
    exact ⟨W, h1, h2⟩

/-- **H. The names leave two levels.** Let a world with a finite list of questions, not empty,
meet all nine demands, so that yes and no are only names, too. If its things are quantum things
with `N` levels, half traded, then `N` is two. -/
theorem names_leave_two : NamesLeaveTwo := by
  intro Q _ _ W h N hN
  obtain ⟨E, hE, -⟩ := hN
  have h1 := (just_three Q W h).1
  have h2 := hE.card_add_one
  rw [Fintype.card_fin, h1] at h2
  have h3 : N ^ 2 = 2 ^ 2 := by omega
  exact Nat.pow_left_injective (n := 2) (by norm_num) h3

/-- If the number of questions and one is no square, the things are no quantum things. -/
theorem JustWorld.no_quantum_things {n : ℕ} {W : World (Fin (n + 1))}
    (h : ∀ N, n + 2 ≠ N ^ 2) (N : ℕ) :
    ¬QuantumThingsHalfTraded N W := by
  rintro ⟨E, hE, -⟩
  have h1 := hE.card_add_one
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  exact h N h1

/-- **I. None of the eight can go.** Whichever of the first eight demands is left out, there is a
world with finitely many questions, at least one, that meets all the others, the last one too, and
whose things are no quantum things, half traded, with any number of levels. -/
theorem none_of_the_eight : NoneOfTheEight := by
  have h2 : ∀ N, 0 + 2 ≠ N ^ 2 := by
    intro N hN
    rcases le_or_gt N 1 with h | h
    · interval_cases N <;> omega
    · nlinarith
  have h5 : ∀ N, 3 + 2 ≠ N ^ 2 := by
    intro N hN
    rcases le_or_gt N 2 with h | h
    · interval_cases N <;> omega
    · nlinarith
  intro i hi
  fin_cases i
  · exact ⟨3, noBound, noBoundOf_meets roundFive_pairing, no_quantum_things h5⟩
  · exact ⟨0, byJumps, byJumps_meets, no_quantum_things h2⟩
  · exact ⟨0, evenOdds (Fin 1), evenOdds_meets, no_quantum_things h2⟩
  · exact ⟨0, onlyEven (Fin 1), onlyEven_meets, no_quantum_things h2⟩
  · exact ⟨3, smallLeanings, smallLeaningsOf_meets roundFive_pairing, no_quantum_things h5⟩
  · exact ⟨0, outAndBack, outAndBack_meets, no_quantum_things h2⟩
  · exact ⟨0, nothingDone (Fin 1), nothingDone_meets, no_quantum_things h2⟩
  · exact ⟨3, leaningsMoved, leaningsMovedOf_meets roundFive_pairing, no_quantum_things h5⟩
  · exact absurd rfl hi

end HalfATrade
