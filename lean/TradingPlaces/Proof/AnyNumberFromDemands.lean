import TradingPlaces.Proof.AnyNumberAskedWhatever
import TradingPlaces.Proof.JustQuantumSettled

/-!
# Any number of things: from the demands to the cones, and the joining of all parts (part 4)

**What is proved here,** in the words of `AnyNumberWords.lean` and `AnyNumberJoint.lean`:

* `HalfATrade.AnyNumber.from_the_demands` (joint 4): from the eight demands for any number of
  things to cones of matrices for any number of things.
* `HalfATrade.AnyNumber.whatever_else_of`: claim N follows from joint 1 and joint 3.
* `HalfATrade.AnyNumber.list_is_enough_of`: claim O follows from joint 2 and joint 3.
* `HalfATrade.AnyNumber.just_these_rows_of`: claim R follows from claims O and P.

**What is taken for granted here.** The joints 1, 2 and 3 and claim P are hypotheses of the last
three theorems. They are proved in other files. Joint
4 has no such hypothesis.

**The way, in plain words.** One and two of the things are a world of part 1 that meets the
first eight demands (`AnyNumberFirstEight.lean`). So by part 2 one thing is a quantum thing
with `N` levels, `N` from two on, the rim counted in, and a step of two is half the trade. The
table of `n` things is then the table of just one Hermitian matrix. All sizes of these matrices,
the rim counted in, are the cones (`AnyNumberConeParts.lean`, `AnyNumberConesMeet.lean`,
`AnyNumberAskedWhatever.lean`). If the cones hold just the matrices that are not below nought,
then the ways of `n` things, the rim counted in, are those of density matrices, and a step does to
each what half the trade does.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

/-! ## Joint 4 -/

/-- **Joint 4. From the demands to the cones.** Take a finite list of questions, one at least, and
a kind of thing that meets the eight demands for any number of things. Then there are a number `N`
of levels, two at least, a full list of matrices with `N` rows for the questions, and cones for
any number of things, heard with the answers of the list. The ways of `n` things, the rim counted
in, are the tables of the matrices with the trace one in the cone of `n` things. Each way of two
is the table of a Hermitian matrix, and a step makes of it the table of half the trade. And if the
others are still such things whatever the one is asked, the cones are heard with all matrices
between nought and one. -/
theorem from_the_demands : FromTheDemands := by
  intro Q _ _ M h
  obtain ⟨N, hN, -, E, hE, hone, hs⟩ := no_others Q (oneAndTwo M) (first_eight M h)
  exact ⟨N, hN, E, hE, coneOf E M, cones_of_demands hE M h hone hs,
    fun n => closure_of_allSizes hE (h 0 n), hs, fun hw => cones_whatever_asked hE M h hw hone hs⟩

/-! ## There are enough answers -/

/-- The answers of a full list with one question at least are enough. -/
theorem listed_are_enough {Q : Type} [Nonempty Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (hE : FullList E) : EnoughAnswers (listed E) where
  some_answer := by
    obtain ⟨q⟩ := ‹Nonempty Q›
    exact ⟨_, q, true, rfl⟩
  not_below := by
    rintro _ ⟨q, b, rfl⟩
    exact hE.not_below q b
  opposite := by
    rintro _ ⟨q, b, rfl⟩
    refine ⟨q, !b, ?_⟩
    cases b <;> simp [answer]
  enough := by
    rw [← answers_enough hE]
    refine Submodule.span_mono ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩

/-- All matrices between nought and one are enough answers, if there is a level at least. -/
theorem between_are_enough {N : ℕ} (hN : 1 ≤ N) :
    EnoughAnswers {A : Matrix (Fin N) (Fin N) ℂ | A.PosSemidef ∧ (1 - A).PosSemidef} where
  some_answer := ⟨1, Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
  not_below := fun _ hA => hA.1
  opposite := fun A hA => ⟨hA.2, by rw [sub_sub_cancel]; exact hA.1⟩
  enough := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [← span_evenOnes (n := Fin N)]
    exact Submodule.span_mono fun A hA => ⟨hA.1, hA.2.1⟩

/-! ## The joining -/

/-- **From cones that hold just the matrices not below nought to quantum things.** Take a full
list with one question at least and `N` levels, `N` from two on, and sets `K n` that hold just the
matrices that are not below nought. Let the ways of `n` things, the rim counted in, be the tables
of the matrices with the trace one in `K n`, and let a step of two make of each way of two, which
is the table of a Hermitian matrix, the table of half the trade. Then any number of these things
can be together in just the ways of so many quantum things, the rim counted in, and a step is that
of quantum things. -/
theorem as_quantum_things_of {Q : Type} [Nonempty Q] (M : Many Q) {N : ℕ} (hN : 2 ≤ N)
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) {K : (n : ℕ) → Set (Mat N n)}
    (hK : ∀ n R, R ∈ K n ↔ R.PosSemidef)
    (hrows : ∀ n, closure (M.rows n) = {w | ∃ R ∈ K n, R.trace = 1 ∧ tableOfRow E R = w})
    (hs : ∀ s ∈ M.two, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian ∧
      table E R = s ∧ table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = M.step s) :
    AsQuantumThings M := by
  have h1 : ∀ n, closure (M.rows n) = quantumRows E n := by
    intro n
    rw [hrows n]
    ext w
    constructor
    · rintro ⟨R, hR, ht, hw⟩
      exact ⟨R, ⟨(hK n R).mp hR, ht⟩, hw⟩
    · rintro ⟨R, hR, hw⟩
      exact ⟨R, (hK n R).mpr hR.not_below, hR.trace_one, hw⟩
  refine ⟨N, hN, E, hE, h1, fun s hs' => ?_⟩
  obtain ⟨R, hR, rfl, h2⟩ := hs s hs'
  have h3 : rowOfTwo (table E R) ∈ quantumRows E 2 := by
    rw [← h1 2]
    exact subset_closure hs'
  obtain ⟨S, hS, h4⟩ := h3
  have h5 : S = ofTwo R := by
    refine table_tells hE hS.not_below.isHermitian (ofTwo_isHermitian.mpr hR) ?_
    rw [h4, table_ofTwo]
  rw [h5] at hS
  rw [← h2, step_table hE (ofTwo_density.mp hS)]

/-- **Claim N from its parts.** If one hand can do by itself all that `OneHand` says as soon as
whatever one could think of may be asked (joint 1), and if one hand by itself and half the trade
of any two reach everything (joint 3), then this holds: a kind of thing with a finite list of
questions, one at least, that meets the eight demands for any number of things, and of which the
others are still such things whatever the one was asked, is a quantum thing with `N` levels for
some `N` from two on, any number of them, the rim counted in, and a step is half the trade. -/
theorem whatever_else_of (h1 : HandWhateverAsked) (h3 : AllReached) : WhateverElse := by
  intro Q _ _ M h hw
  obtain ⟨N, hN, E, hE, K, -, hrows, hs, hK'⟩ := from_the_demands Q M h
  have hK := hK' hw
  have hF := between_are_enough (N := N) (by omega)
  have hand := h1 N hN _ K hK hF fun A hA hA' => ⟨hA, hA'⟩
  exact as_quantum_things_of M hN hE (h3 N hN _ K hK hF hand) hrows hs

/-- **Claim O from its parts.** If one hand can do by itself all that `OneHand` says with the
answers of a list alone (joint 2), and if one hand by itself and half the trade of any two reach
everything (joint 3), then this holds: a kind of thing with a finite list of questions, one at
least, that meets the eight demands for any number of things is a quantum thing with `N` levels
for some `N` from two on, any number of them, the rim counted in, and a step is half the trade. -/
theorem list_is_enough_of (h2 : HandFromTheList) (h3 : AllReached) : TheListIsEnough := by
  intro Q _ _ M h
  obtain ⟨N, hN, E, hE, K, hK, hrows, hs, -⟩ := from_the_demands Q M h
  have hF := listed_are_enough hE
  exact as_quantum_things_of M hN hE (h3 N hN _ K hK hF (h2 N hN _ K hK hF)) hrows hs

/-- **Claim R from claims O and P.** If the eight demands alone are enough (claim O) and quantum
things meet them (claim P), then this holds for each finite list of questions, one at least, and
each row of closed sets of ways, one set for each number of things: there is a step of two with
which all eight demands are met if and only if they are the ways of any number of quantum things
with `N` levels for some `N` from two on, asked some full list of questions. -/
theorem just_these_rows_of (o : TheListIsEnough) (p : QuantumThingsMeetIt) : JustTheseRows := by
  intro Q _ _ X hX
  constructor
  · rintro ⟨step, h⟩
    obtain ⟨N, hN, E, hE, h1, -⟩ := o Q ⟨X, step⟩ h
    exact ⟨N, hN, E, hE, fun n => (hX n).closure_eq.symm.trans (h1 n)⟩
  · rintro ⟨N, hN, E, hE, h1⟩
    obtain rfl : X = quantumRows E := funext h1
    exact ⟨_, (p N hN Q E hE).1⟩

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
