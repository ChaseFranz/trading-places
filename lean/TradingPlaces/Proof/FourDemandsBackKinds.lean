import TradingPlaces.Proof.FourDemandsBack

/-!
# Four demands: just these kinds of thing (part 5)

**What is proved here.**

* `exists_map_of_tables`: whatever a linear map does to the matrices of pairs, a linear map of all
  tables of two does to the tables of the Hermitian ones, for each full list of questions.
* `exists_step`: for each full list of questions there is a linear map of all tables of two that
  does half the trade to the table of each Hermitian matrix of pairs.
* `quantumKind` and `quantumKind_meets`: so for each full list there is a kind of thing that has
  all the ways of a quantum thing, that is half traded, and that meets the four demands.
* `just_these_kinds_of`: claim U (`JustTheseKinds`), if claim S (`FourAreEnough`) is given.

**The way, in plain words.** The table of a Hermitian matrix of pairs is linear in the matrix, for
real factors, and it tells the matrix. So on these tables one can go back to the matrix, turn it
by half the trade, and take the table again, all by a linear map. A linear map on a part of a
space goes on to the whole space. What it does to tables that no Hermitian matrix has does not
matter.
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- The table of two as a linear map, for real factors, of the matrices of pairs. -/
noncomputable def tableMap (E : Q → Matrix (Fin N) (Fin N) ℂ) : PairMat N →ₗ[ℝ] Both Q where
  toFun R := table E R
  map_add' R S := by
    funext p a q b
    simp only [table, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Pi.add_apply]
  map_smul' c R := by
    funext p a q b
    simp only [table, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, Pi.smul_apply,
      RingHom.id_apply]

theorem tableMap_apply (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : PairMat N) :
    tableMap E R = table E R := rfl

/-- What half the trade makes of a matrix of pairs, as a linear map for real factors. -/
noncomputable def turnMap (N : ℕ) : PairMat N →ₗ[ℝ] PairMat N where
  toFun R := halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ
  map_add' R S := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c R := by
    rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem turnMap_apply (R : PairMat N) :
    turnMap N R = halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ := rfl

/-- **From matrices of pairs to tables.** For each full list of questions and each linear map of
the matrices of pairs, for real factors, there is a linear map of all tables of two that does the
same to the tables of Hermitian matrices. -/
theorem exists_map_of_tables (hE : FullList E) (F : PairMat N →ₗ[ℝ] PairMat N) :
    ∃ T : Both Q →ₗ[ℝ] Both Q, ∀ R : PairMat N, R.IsHermitian →
      T (table E R) = table E (F R) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨0, fun R _ => funext fun p => hQ.elim p⟩
  let V := selfAdjoint.submodule ℝ (PairMat N)
  let t : V →ₗ[ℝ] Both Q := (tableMap E).comp V.subtype
  have ht : LinearMap.ker t = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    rintro ⟨R, hR⟩ ⟨S, hS⟩ h
    exact Subtype.ext (pair_table_tells hE hR hS h)
  obtain ⟨g, hg⟩ := t.exists_leftInverse_of_injective ht
  refine ⟨((tableMap E).comp F).comp (V.subtype.comp g), fun R hR => ?_⟩
  have h1 : g (table E R) = ⟨R, hR⟩ := LinearMap.congr_fun hg ⟨R, hR⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1]
  rfl

/-- **There is such a step.** For each full list of questions there is a linear map of all tables
of two that takes the table of each Hermitian matrix of pairs to the table of this matrix turned
by half the trade. -/
theorem exists_step (hE : FullList E) : ∃ T : Both Q →ₗ[ℝ] Both Q, ∀ R : PairMat N, R.IsHermitian →
    T (table E R) = table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) :=
  exists_map_of_tables hE (turnMap N)

/-- **The quantum kind** of a full list of questions: one thing can be in all the ways of a
quantum thing, and a step is a linear map that does half the trade to the tables of Hermitian
matrices. -/
noncomputable def quantumKind (hE : FullList E) : KindOfThing Q where
  ways := quantumWays E
  step := (exists_step hE).choose

/-- The quantum kind of a full list is half traded as quantum things are. -/
theorem quantumKind_half (hE : FullList E) : HalfTradedAs E (quantumKind hE) :=
  ⟨subset_rfl, (exists_step hE).choose_spec⟩

/-- Each question of a full list asks for something of its own: there are two ways of a quantum
thing that differ in this question alone. -/
theorem quantumWays_differ (hE : FullList E) (q : Q) : ∃ x ∈ quantumWays E, ∃ y ∈ quantumWays E,
    x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p := by
  obtain ⟨r, s, hr, hs, h1, h2⟩ := differ_in_one hE q
  exact ⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, h1, h2⟩

/-- **The quantum kind of a full list meets the four demands,** for any number of levels. -/
theorem quantumKind_meets (hE : FullList E) : ∀ i, Asks (quantumKind hE) i :=
  demands_of_quantum hE (quantumKind_half hE) (quantumWays_differ hE)

/-- **Claim U from claim S.** Let it be given that the four demands are enough (`FourAreEnough`).
Then a kind of thing with a finite list of questions, one at least, meets the four demands if and
only if each question asks for something of its own and the things are quantum things, half
traded, with some number of levels from two on. And for each number of levels from two on and each
full list of questions there is such a kind that has all the ways of a quantum thing. -/
theorem just_these_kinds_of (h : FourAreEnough) : JustTheseKinds := by
  refine ⟨fun Q _ _ K => ⟨fun hK => ⟨hK 1, h Q K hK⟩, ?_⟩, fun N _ Q _ E hE => ?_⟩
  · rintro ⟨h1, N, -, E, hE, hK⟩
    exact demands_of_quantum hE hK h1
  · exact ⟨quantumKind hE, rfl, quantumKind_half hE, quantumKind_meets hE⟩

/-- The half of claim U that does not need claim S. For a finite list of questions, one at least:
if each question asks for something of its own and the things are quantum things, half traded,
with some number of levels, then the four demands are met. And for each full list of questions
there is such a kind that has all the ways of a quantum thing. -/
theorem quantum_things_meet_the_four :
    (∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (Asks K 1 ∧
      ∃ N, ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K) → ∀ i, Asks K i) ∧
    ∀ N, ∀ (Q : Type) [Fintype Q] (E : Q → Matrix (Fin N) (Fin N) ℂ), FullList E →
      ∃ K : KindOfThing Q, K.ways = quantumWays E ∧ HalfTradedAs E K ∧ ∀ i, Asks K i := by
  refine ⟨?_, fun N Q _ E hE => ⟨quantumKind hE, rfl, quantumKind_half hE, quantumKind_meets hE⟩⟩
  rintro Q _ _ K ⟨h1, N, E, hE, hK⟩
  exact demands_of_quantum hE hK h1

end HalfATrade
