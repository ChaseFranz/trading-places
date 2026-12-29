import TradingPlaces.Proof.AnyNumberTableMore

/-!
# Any two things can trade places in two equal steps, whatever else there is: it can be
(part 4, claim P)

**What is proved here.** `HalfATrade.quantum_things_meet_it`: any number of quantum things with any
number of levels from two on, asked any full list of questions, meet the eight demands with half the
trade as the step of two, and the demand *still things, whatever was asked*, too.

**The way, in plain words.** What the demands say of one thing and of two is known already
(`Levels.quantum_meets`). For any number of things it is said with density matrices:

* a toss between two ways is a mixture of the two density matrices;
* one more, on its own, is a product of the two matrices;
* once the one at a place has given an answer, what is left for the others is a matrix that is not
  below nought; divided by its trace it is a density matrix. This holds for the answers of the list
  and for the yes to any question one could think of: if the chance of yes lies from nought to one
  in each density matrix, then the matrix of the question is not below nought, and neither is what
  is missing to one;
* a step of two among many is half the trade at the two places. Half the trade can be undone, so it
  takes density matrices to density matrices.
-/

namespace HalfATrade.AnyNumber.CanBe

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- A question one could think of has a matrix that is not below nought, if its yes has no chance
below nought in any way of one quantum thing. -/
theorem thought_posSemidef [Fintype Q] (hE : FullList E) (f : Option Q → ℝ)
    (h : ∀ x ∈ (quantumMany E).one, 0 ≤ thinkable f x) : (thought E f).PosSemidef := by
  refine posSemidef_of_density (thought_isHermitian hE f) fun r hr => ?_
  rw [← thinkable_chances E f hr.trace_one]
  refine h _ ?_
  rw [quantumMany_one]
  exact ⟨r, hr, rfl⟩

/-- The same for what is missing to one, if its yes has no chance above one. -/
theorem one_sub_thought_posSemidef [Fintype Q] (hE : FullList E) (f : Option Q → ℝ)
    (h : ∀ x ∈ (quantumMany E).one, thinkable f x ≤ 1) : (1 - thought E f).PosSemidef := by
  refine posSemidef_of_density (Matrix.isHermitian_one.sub (thought_isHermitian hE f))
    fun r hr => ?_
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hr.trace_one, Complex.sub_re,
    Complex.one_re, ← thinkable_chances E f hr.trace_one, sub_nonneg]
  refine h _ ?_
  rw [quantumMany_one]
  exact ⟨r, hr, rfl⟩

/-- **The eight demands** are met by any number of quantum things with half the trade as the step,
for any full list of questions. (Here nothing is asked of the number of levels.) -/
theorem quantum_asked (hE : FullList E) : ∀ i, Asked (quantumMany E) i := by
  have h1 := quantumMany_one E
  have h2 := quantumMany_two E
  intro i
  fin_cases i
  · rintro n _ ⟨R, hR, rfl⟩
    exact chances_of_row hE hR
  · refine ⟨?_, ?_⟩
    · rintro n _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩ c h0 h1
      exact ⟨_, hR.mix hS h0 h1, tableOfRow_toss E R S c⟩
    · intro s hs t ht c h0 h1
      rw [h2] at hs ht
      exact ((quantum_meets hE 1 (by decide)).2 s hs t ht c h0 h1).2
  · intro q
    rw [h1]
    exact quantum_meets hE 2 (by decide) q
  · rintro n _ ⟨R, hR, rfl⟩ c hc
    rw [h1] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    exact ⟨_, density_withOneMore hR hr,
      table_withOneMore hE hR.not_below.isHermitian hr.not_below.isHermitian⟩
  · rintro n _ ⟨R, hR, rfl⟩ i q b m hm hs
    have h3 := hs fun _ => q
    rw [sum_andTheOneAt] at h3
    subst h3
    exact ⟨_, density_leftOnce i hR.not_below (hE.not_below q b) hm,
      (andTheOneAt_scaled E i R q b _).symm⟩
  · rintro n _ ⟨R, hR, rfl⟩ i j hij
    exact ⟨_, density_halfAt_turn i j hR, (quantum_step_of_row hE hR.not_below hij).symm⟩
  · intro s hs
    rw [h2] at hs
    exact quantum_meets hE 6 (by decide) s hs
  · intro x hx
    rw [h1] at hx
    exact quantum_meets hE 7 (by decide) x hx

/-- **Whatever was asked:** when one of any number of quantum things has said yes to a question one
could think of, the others are in one of the ways in which so many quantum things can be. This holds
for any full list with finitely many questions. -/
theorem quantum_whatever_asked [Fintype Q] (hE : FullList E) :
    StillWhateverAsked (quantumMany E) := by
  rintro f hf n _ ⟨R, hR, rfl⟩ i q m hm hs
  have h3 := hs fun _ => q
  rw [sum_andYesAt] at h3
  subst h3
  exact ⟨_, density_leftOnce i hR.not_below (thought_posSemidef hE f fun x hx => (hf x hx).1) hm,
    (andYesAt_scaled E i R f q _).symm⟩

end HalfATrade.AnyNumber.CanBe

namespace HalfATrade

/-- **P. It can be.** For each number of levels from two on and each full list with finitely many
questions: any number of quantum things with so many levels, asked this list, with half the trade as
the step of two, meet all eight demands. And when one of them has been asked any question one could
think of, on the list or not, and has said yes, the others are still in one of the ways in which so
many of these things can be. -/
theorem quantum_things_meet_it : QuantumThingsMeetIt :=
  fun _ _ _ _ _ hE =>
    ⟨AnyNumber.CanBe.quantum_asked hE, AnyNumber.CanBe.quantum_whatever_asked hE⟩

end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
