import TradingPlaces.Proof.AnyNumberSomeOfThem

/-!
# Any number of things: if the rim is counted in from the start (part 4)

**What is proved here.** More than the claims need. Let the ways of `n` things be a closed set for
each `n`.

* `AnyNumber.whatever_asked_follows_of`: if claim O holds, then the extra demand of claim N, that
  the others are still such things whatever the one was asked, follows from the eight demands.
  (Without the rim it does not, see `AnyNumberRimNeeded.lean` (not here).)
* `AnyNumber.just_these_rows_if_asked`: claim R with the extra demand beside the eight, from claim
  N alone.

**The way, in plain words.** Closed ways are just the ways of quantum things, by the claims. For
these the extra demand was shown in `AnyNumberSomeOfThem.lean`, and it speaks of the ways only,
not of the step.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels

/-- The demand on whatever is asked speaks of the ways only and not of the step. -/
theorem still_whatever_of_rows {Q : Type*} [Fintype Q] {X : (n : ℕ) → Set (Row Q n)}
    {step step' : Both Q → Both Q} (h : StillWhateverAsked ⟨X, step⟩) :
    StillWhateverAsked ⟨X, step'⟩ := h

/-- **Whatever is asked, it follows if the rim is counted in (from claim O).** Claim O is taken
for granted here. Take a finite list of questions, one at least, and a kind of thing that meets
the eight demands for any number of things, and let the ways of `n` things be a closed set for
each `n`. Then the others are still such things whatever the one was asked. -/
theorem whatever_asked_follows_of (o : TheListIsEnough) {Q : Type} [Fintype Q] [Nonempty Q]
    (M : Many Q) (h : ∀ i, Asked M i) (hc : ∀ n, IsClosed (M.rows n)) : StillWhateverAsked M := by
  obtain ⟨X, step⟩ := M
  obtain ⟨N, hN, E, hE, h1, -⟩ := o Q ⟨X, step⟩ h
  obtain rfl : X = quantumRows E := funext fun n => (hc n).closure_eq.symm.trans (h1 n)
  exact still_whatever_of_rows (any_number_meets_it N hN Q E hE).2

/-- **Just these, with the extra demand (from claim N).** Claim N is taken for granted here. Take
a finite list of questions, one at least, and any row of closed sets of ways, one set for each
number of things. There is a step of two with which all eight demands are met, and with which the
others are still such things whatever the one was asked, if and only if they are the ways of any
number of quantum things with `N` levels for some `N` from two on, asked some full list of
questions. -/
theorem just_these_rows_if_asked (c : WhateverElse) (Q : Type) [Fintype Q] [Nonempty Q]
    (X : (n : ℕ) → Set (Row Q n)) (hX : ∀ n, IsClosed (X n)) :
    (∃ step, (∀ i, Asked ⟨X, step⟩ i) ∧ StillWhateverAsked ⟨X, step⟩) ↔
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ ∀ n, X n = quantumRows E n := by
  constructor
  · rintro ⟨step, h, hw⟩
    obtain ⟨N, hN, E, hE, h1, -⟩ := c Q ⟨X, step⟩ h hw
    exact ⟨N, hN, E, hE, fun n => (hX n).closure_eq.symm.trans (h1 n)⟩
  · rintro ⟨N, hN, E, hE, h1⟩
    obtain rfl : X = quantumRows E := funext h1
    exact ⟨_, any_number_meets_it N hN Q E hE⟩

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
