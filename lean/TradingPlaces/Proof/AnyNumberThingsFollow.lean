import TradingPlaces.Proof.AnyNumberFromDemands
import TradingPlaces.Proof.ThingsOfThingsCanBe
import TradingPlaces.Proof.ThingsEverySizeCanBe
import TradingPlaces.Proof.ThingsEverySizeRim
import TradingPlaces.Proof.JustQuantumNoRim

/-!
# Any number of things: what else follows if they are quantum things (part 4)

**What is proved here.** More than the claims need. In each case `M` is a kind of thing of which it
is known that any number of them are together as quantum things are (`AsQuantumThings M`, the
outcome of the claims N and O), or the claim itself is a hypothesis.

* `AnyNumber.things_of_things_of`: if the ways of two are a closed set, then things of things are
  things, in the words of part 3. So `things_of_things_follow_of` (from claim O) and
  `things_of_things_follow_if_asked` (from claim N): what was asked for by itself in part 3
  follows from the eight demands for any number of things. That the ways of one are closed is not
  needed. That the ways of two are closed cannot be left out (`AnyNumberRimNeeded.lean` (not here)).
* `AnyNumber.with_the_rim`: with the rim counted in no such condition is needed, and it goes on to
  pairs of pairs and so on, for things of every size.
* `AnyNumber.closed_below`: if the ways of `m` things are a closed set, so are those of fewer
  things, and they are just the ways of quantum things.
* `AnyNumber.steps_among_many`: a step of any two among many does to the density matrix of all
  what half the trade of these two does.

**The way, in plain words.** What things of things are is told by the ways of two alone. If these
are closed, they are the ways of two quantum things, and of these it was shown in part 3.
For fewer things: put one more beside them, on its own. That is a way, since the ways of one more
are all there. When this one has answered, the others are left as they were.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## One and two, read off from the rows -/

theorem closure_one_of (M : Many Q) (h : closure (M.rows 1) = quantumRows E 1) :
    closure M.one = (quantum E).one := by
  ext x
  rw [mem_closure_one, h, ← quantumMany_one]
  rfl

theorem closure_two_of (M : Many Q) (h : closure (M.rows 2) = quantumRows E 2) :
    closure M.two = (quantum E).two := by
  ext s
  rw [mem_closure_two, h, ← quantumMany_two]
  rfl

theorem two_of_closed (M : Many Q) (h : closure (M.rows 2) = quantumRows E 2)
    (h2 : IsClosed (M.rows 2)) : M.two = (quantum E).two := by
  rw [← closure_two_of M h]
  ext s
  rw [mem_closure_two, h2.closure_eq]
  rfl

/-- A Hermitian matrix of pairs whose table is a way of two is a density matrix, if the ways of
two, the rim counted in, are those of two quantum things. -/
theorem density_of_mem_two [Nonempty Q] (hE : FullList E) (M : Many Q)
    (h : closure M.two = (quantum E).two) {T : PairMat N} (hT : T.IsHermitian)
    (hw : table E T ∈ M.two) : Density T := by
  have h1 : table E T ∈ (quantum E).two := h ▸ subset_closure hw
  obtain ⟨S, hS, h2⟩ := h1
  have hS : Density S := hS
  rwa [pair_table_tells hE hS.not_below.isHermitian hT h2] at hS

/-! ## Things of things are things -/

/-- What things of things are is told by the ways of two alone. -/
theorem things_of_things_congr {W V : World Q} (h : W.two = V.two) (hV : ThingsOfThings V) :
    ThingsOfThings W := by
  obtain ⟨P, hP, hD⟩ := hV
  exact ⟨P, by rw [hP, h], hD⟩

/-- **Things of things are things, if the ways of two are closed.** Let any number of the things
of `M` be together in just the ways of so many quantum things with `N` levels, `N` from two on,
asked some full list, the rim counted in, let a step be that of quantum things, and let the ways
of two be a closed set. Then two of these things, taken as one, are a thing, too: there is a world
whose things can be in just the ways in which two of them can be together, and which meets the
first eight demands of part 1. -/
theorem things_of_things_of (M : Many Q) (hM : AsQuantumThings M) (h2 : IsClosed (M.rows 2)) :
    ThingsOfThings ⟨M.one, M.two, M.step⟩ := by
  obtain ⟨N, -, E, hE, h, -⟩ := hM
  exact things_of_things_congr (two_of_closed M (h 2) h2) (PairsCanBe.things_of_quantum hE)

/-- **Things of things are things: it follows (from claim O).** Claim O is taken for granted here:
the eight demands for any number of things are enough. Take a finite list of questions, one at
least, and a kind of thing that meets the eight demands for any number of things, and let the ways
of two be a closed set. Then things of these things are things, in the words of part 3. -/
theorem things_of_things_follow_of (o : TheListIsEnough) {Q : Type} [Fintype Q] [Nonempty Q]
    (M : Many Q) (h : ∀ i, Asked M i) (h2 : IsClosed (M.rows 2)) :
    ThingsOfThings ⟨M.one, M.two, M.step⟩ :=
  things_of_things_of M (o Q M h) h2

/-- **Things of things are things: it follows (from claim N).** Claim N is taken for granted here.
Take a finite list of questions, one at least, and a kind of thing that meets the eight demands
for any number of things, and of which the others are still such things whatever the one was
asked. Let the ways of two be a closed set. Then things of these things are things, in the words
of part 3. -/
theorem things_of_things_follow_if_asked (c : WhateverElse) {Q : Type} [Fintype Q] [Nonempty Q]
    (M : Many Q) (h : ∀ i, Asked M i) (hw : StillWhateverAsked M) (h2 : IsClosed (M.rows 2)) :
    ThingsOfThings ⟨M.one, M.two, M.step⟩ :=
  things_of_things_of M (c Q M h hw) h2

/-- **With the rim counted in, for every size.** Let any number of the things of `M` be together
in just the ways of so many quantum things with `N` levels, `N` from two on, asked some full list,
the rim counted in, and let a step be that of quantum things. Then there is a row of worlds, each
of which meets the first eight demands of part 1. In the first, one thing can be in just
the ways of one thing of `M`, two in just the ways of two, the rim counted in each time, and a
step does to each way of two in `M` what it does there. And the things of each later world are the
pairs of things of the one before, taken as one. (Nothing is said of the rim of `M` itself.) -/
theorem with_the_rim {Q : Type} (M : Many Q) (hM : AsQuantumThings M) :
    ∃ W : (k : ℕ) → World (QuestionsFor Q k),
      (W 0).one = closure M.one ∧ (W 0).two = closure M.two ∧
        (∀ s ∈ M.two, (W 0).step s = M.step s) ∧ (∀ k i, i ≠ 8 → Demand (W k) i) ∧
          ∀ k, (W (k + 1)).one = asOne '' (W k).two := by
  obtain ⟨N, hN, E, hE, h, hs⟩ := hM
  obtain ⟨h1, h2⟩ := every_size_can_be N hN Q E hE
  exact ⟨fun k => quantum (listFor E k), (closure_one_of M (h 1)).symm,
    (closure_two_of M (h 2)).symm, fun s hs' => (hs s hs').symm, h1, h2⟩

/-! ## Fewer things -/

/-- One more, on its own, has answered: the others are left as they were, times the chance of the
answer. -/
theorem andTheOneAt_alone (w : Row Q n) (c : Way Q) (q : Q) (b : Bool) :
    andTheOneAt (Fin.last n) (oneMoreAlone w c) q b = fun x a => w x a * c q b := by
  funext x a
  simp [andTheOneAt, oneMoreAlone]

/-- **Fewer quantum things are there, too.** Take a full list with one question at least, and let
the demand number 4 be met: when one has answered, the others are still such things. If all ways
of `n + 1` quantum things are among the ways of `n + 1` things, then all ways of `n` quantum
things are among the ways of `n` things. -/
theorem all_there_below [Nonempty Q] (hE : FullList E) (M : Many Q) (d4 : Asked M 4)
    (h : quantumRows E (n + 1) ⊆ M.rows (n + 1)) : quantumRows E n ⊆ M.rows n := by
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨q⟩ := ‹Nonempty Q›
  have := hE.nonempty
  obtain ⟨r, hr⟩ : ∃ r : Matrix (Fin N) (Fin N) ℂ, Density r := ⟨_, (JustWorld.middle_inside).1⟩
  have h1 := (chances_of_one hE hr).add_up q
  obtain ⟨b, hb⟩ : ∃ b, chances E r q b ≠ 0 := by
    by_contra h2
    push Not at h2
    rw [h2 true, h2 false] at h1
    norm_num at h1
  have h3 : oneMoreAlone (tableOfRow E R) (chances E r) ∈ M.rows (n + 1) := by
    rw [← table_withOneMore hE hR.not_below.isHermitian hr.not_below.isHermitian]
    exact h ⟨_, density_withOneMore hR hr, rfl⟩
  have h4 := d4 n _ h3 (Fin.last n) q b (chances E r q b) hb fun x => by
    rw [andTheOneAt_alone, ← Finset.sum_mul, sum_tableOfRow, hR.trace_one, Complex.one_re, one_mul]
  rw [andTheOneAt_alone] at h4
  convert h4 using 1
  funext x a
  rw [mul_div_cancel_right₀ _ hb]

/-- **If the ways of so many are closed, so are those of fewer.** Let the demand number 4 be met,
take a full list with one question at least, and let any number of the things be together in just
the ways of so many quantum things asked this list, the rim counted in. If the ways of `m` things
are a closed set, then for each `n` up to `m` the ways of `n` things are just the ways of `n`
quantum things. -/
theorem closed_below [Nonempty Q] (hE : FullList E) (M : Many Q) (d4 : Asked M 4)
    (h : ∀ n, closure (M.rows n) = quantumRows E n) {m : ℕ} (hm : IsClosed (M.rows m)) :
    ∀ n ≤ m, M.rows n = quantumRows E n := by
  have key : ∀ k n, n + k = m → quantumRows E n ⊆ M.rows n := by
    intro k
    induction k with
    | zero =>
      intro n hn
      obtain rfl : n = m := by omega
      rw [← h n, hm.closure_eq]
    | succ k ih =>
      intro n hn
      exact all_there_below hE M d4 (ih (n + 1) (by omega))
  intro n hn
  refine Set.Subset.antisymm ?_ (key (m - n) n (by omega))
  rw [← h n]
  exact subset_closure

/-! ## A step of any two among many -/

/-- **A step of any two among many.** Take a finite list of questions, one at least, and a kind of
thing that meets the eight demands for any number of things, and let any number of the things be
together in just the ways of so many quantum things, the rim counted in, with a step as that of
quantum things. Then there are a number `N` of levels, two at least, and a full list, such that
for each `n` the following holds. The ways of `n` things, the rim counted in, are those of `n`
quantum things. And each way of `n` things is the table of a density matrix, and a step of any two
different ones makes of it the table of this density matrix turned by half the trade of these two.
-/
theorem steps_among_many [Fintype Q] [Nonempty Q] (M : Many Q) (h : ∀ i, Asked M i)
    (hM : AsQuantumThings M) : ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      ∀ n, closure (M.rows n) = quantumRows E n ∧ ∀ w ∈ M.rows n, ∃ R, Density R ∧
        tableOfRow E R = w ∧ ∀ i j, i ≠ j →
          stepOfTwo M.step i j w = tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) := by
  obtain ⟨N, hN, E, hE, h1, hs⟩ := hM
  refine ⟨N, hN, E, hE, fun n => ⟨h1 n, fun w hw => ?_⟩⟩
  have h2 : w ∈ quantumRows E n := h1 n ▸ subset_closure hw
  obtain ⟨R, hR, rfl⟩ := h2
  refine ⟨R, hR, rfl, fun i j hij => ?_⟩
  refine (step_in_many hE M (h 0) (h 4) (h 5) (h 6) (fun T hT hT2 => ?_) hR.not_below.isHermitian hw
    hij).1
  rw [hs _ hT2]
  exact step_table hE (density_of_mem_two hE M (closure_two_of M (h1 2)) hT hT2)

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
