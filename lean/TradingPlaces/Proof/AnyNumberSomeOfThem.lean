import TradingPlaces.Proof.AnyNumberThingsFollow

/-!
# Any number of things: some of the ways of quantum things (part 4)

**What is proved here.** More than the claims need; needed for `AnyNumberRimNeeded.lean` (not here).

* `AnyNumber.SomeOf E S`: sets `S n` of density matrices of `n` things that go along with tosses,
  with one more on its own, with an answer of one of them and with half the trade of two, and in
  which each question asks for something of its own.
* `AnyNumber.someOf_meets`: with these as the ways of `n` things and half the trade as the step,
  the eight demands are met for any number of things.
* `AnyNumber.all_of_them`: all density matrices are such sets. So quantum things meet the eight
  demands for any number of things. (This is the first half of claim P.)
* `AnyNumber.any_number_meets_it`: claim P, a second proof beside the one in
  `AnyNumberCanBe.lean`.

**The way, in plain words.** Each demand is what is asked of the sets, said in chances. The
demands 6 and 7 and the second half of 1 speak of the step only, and there each way of two is a
way of two quantum things, for which they were shown in part 1.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- **Some of the ways of quantum things.** `S n` holds density matrices of `n` things. With two
of them it holds each mixture; with one of `n` things and one of a single thing it holds the two
side by side; when one of the things has answered a question of the list, what is left, scaled, is
held, if the chance is not nought; and half the trade of two different ones leads from `S n` to
`S n`. And to each question `S 1` holds two that differ in this question alone. -/
structure SomeOf (E : Q → Matrix (Fin N) (Fin N) ℂ) (S : (n : ℕ) → Set (Mat N n)) : Prop where
  density : ∀ n, ∀ R ∈ S n, Density R
  mix : ∀ n, ∀ R ∈ S n, ∀ R' ∈ S n, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c • R + (1 - c) • R' ∈ S n
  differ : ∀ q, ∃ r r', ofOne r ∈ S 1 ∧ ofOne r' ∈ S 1 ∧ chances E r q ≠ chances E r' q ∧
    ∀ p, p ≠ q → chances E r p = chances E r' p
  alone : ∀ n, ∀ R ∈ S n, ∀ r, ofOne r ∈ S 1 → withOneMore R r ∈ S (n + 1)
  heard : ∀ n, ∀ R ∈ S (n + 1), ∀ i q b, (leftOnce i R (answer E q b)).trace.re ≠ 0 →
    (leftOnce i R (answer E q b)).trace.re⁻¹ • leftOnce i R (answer E q b) ∈ S n
  step : ∀ n, ∀ R ∈ S n, ∀ i j, i ≠ j → halfAt i j * R * (halfAt i j)ᴴ ∈ S n

/-- The kind of thing whose ways are the tables of the matrices in `S n`, with half the trade as
the step. -/
noncomputable def someOf (E : Q → Matrix (Fin N) (Fin N) ℂ) (S : (n : ℕ) → Set (Mat N n)) :
    Many Q where
  rows n := {w | ∃ R ∈ S n, tableOfRow E R = w}
  step := (quantum E).step

theorem someOf_one (S : (n : ℕ) → Set (Mat N n)) (x : Way Q) :
    x ∈ (someOf E S).one ↔ ∃ r, ofOne r ∈ S 1 ∧ chances E r = x :=
  (mem_one (someOf E S) x).trans (one_of_rows E rfl x)

theorem someOf_two (S : (n : ℕ) → Set (Mat N n)) (s : Both Q) :
    s ∈ (someOf E S).two ↔ ∃ R, ofTwo R ∈ S 2 ∧ table E R = s :=
  (mem_two (someOf E S) s).trans (two_of_rows E rfl s)

/-- **Some of the ways are enough for the demands.** Take a full list of questions and sets of
density matrices as in `SomeOf`. If their tables are the ways of any number of things and half the
trade is the step, then the eight demands are met for any number of things. -/
theorem someOf_meets (hE : FullList E) {S : (n : ℕ) → Set (Mat N n)} (hS : SomeOf E S) :
    ∀ i, Asked (someOf E S) i := by
  have hq := quantum_meets hE
  have h1 : ∀ x ∈ (someOf E S).one, x ∈ (quantum E).one := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := (someOf_one S x).mp hx
    exact ⟨r, ofOne_density.mp (hS.density 1 _ hr), rfl⟩
  have h2 : ∀ s ∈ (someOf E S).two, s ∈ (quantum E).two := by
    intro s hs
    obtain ⟨R, hR, rfl⟩ := (someOf_two S s).mp hs
    exact ⟨R, ofTwo_density.mp (hS.density 2 _ hR), rfl⟩
  intro i
  fin_cases i
  · rintro n _ ⟨R, hR, rfl⟩
    exact chances_of_row hE (hS.density n R hR)
  · refine ⟨?_, fun s hs t ht c h0 h3 => ((hq 1 (by decide)).2 s (h2 s hs) t (h2 t ht) c h0 h3).2⟩
    rintro n _ ⟨R, hR, rfl⟩ _ ⟨R', hR', rfl⟩ c h0 h3
    exact ⟨_, hS.mix n R hR R' hR' c h0 h3, tableOfRow_toss E R R' c⟩
  · intro q
    obtain ⟨r, r', hr, hr', h3, h4⟩ := hS.differ q
    exact ⟨_, (someOf_one S _).mpr ⟨r, hr, rfl⟩, _, (someOf_one S _).mpr ⟨r', hr', rfl⟩, h3, h4⟩
  · rintro n _ ⟨R, hR, rfl⟩ c hc
    obtain ⟨r, hr, rfl⟩ := (someOf_one S c).mp hc
    exact ⟨_, hS.alone n R hR r hr, table_withOneMore hE (hS.density n R hR).not_below.isHermitian
      (ofOne_density.mp (hS.density 1 _ hr)).not_below.isHermitian⟩
  · rintro n _ ⟨R, hR, rfl⟩ i q b m hm hsum
    have h3 : (leftOnce i R (answer E q b)).trace.re = m := by
      rw [← sum_andTheOneAt E i R q b fun _ => q]
      exact hsum _
    refine ⟨_, hS.heard n R hR i q b (by rwa [h3]), ?_⟩
    rw [h3, andTheOneAt_scaled]
  · rintro n _ ⟨R, hR, rfl⟩ i j hij
    exact ⟨_, hS.step n R hR i j hij,
      (quantum_step_of_row hE (hS.density n R hR).not_below hij).symm⟩
  · exact fun s hs => hq 6 (by decide) s (h2 s hs)
  · exact fun x hx => hq 7 (by decide) x (h1 x hx)

/-- All density matrices are such sets. -/
theorem all_someOf (hE : FullList E) : SomeOf E fun n => {R : Mat N n | Density R} where
  density _ _ hR := hR
  mix _ _ hR _ hR' _ h0 h1 := hR.mix hR' h0 h1
  differ q := by
    obtain ⟨r, r', hr, hr', h⟩ := differ_in_one hE q
    exact ⟨r, r', ofOne_density.mpr hr, ofOne_density.mpr hr', h⟩
  alone _ _ hR _ hr := density_withOneMore hR (ofOne_density.mp hr)
  heard _ _ hR i q b h := density_leftOnce i hR.not_below (hE.not_below q b) h
  step _ _ hR i j _ := density_halfAt_turn i j hR

/-- **Any number of quantum things meet the eight demands.** This holds for any number of levels
and any full list of questions. -/
theorem all_of_them (hE : FullList E) : ∀ i, Asked (quantumMany E) i :=
  someOf_meets hE (all_someOf hE)

/-- If a question one could think of has a chance of yes from nought to one in each way of a
quantum thing, then its matrix is not below nought, for a full list. -/
theorem thought_posSemidef [Fintype Q] (hE : FullList E) {f : Option Q → ℝ}
    (h : ∀ x ∈ (quantum E).one, 0 ≤ thinkable f x) : (thought E f).PosSemidef := by
  refine posSemidef_of_density (thought_isHermitian hE f) fun r hr => ?_
  rw [← thinkable_chances E f hr.trace_one]
  exact h _ ⟨r, hr, rfl⟩

/-- **Claim P, once more.** Any number of quantum things with any number of levels from two on,
asked any full list of questions, meet the eight demands for any number of things, and the others
are still such things whatever the one was asked. (This was asked of another part of the proof. It
is proved here a second time, on its own, because little is missing.) -/
theorem any_number_meets_it : QuantumThingsMeetIt := by
  intro N _ Q _ E hE
  refine ⟨all_of_them hE, ?_⟩
  rintro f hf n _ ⟨R, hR, rfl⟩ i q m hm hsum
  have hA : (thought E f).PosSemidef := thought_posSemidef hE fun x hx =>
    (hf x (by rw [quantumMany_one]; exact hx)).1
  have h1 : (leftOnce i R (thought E f)).trace.re = m := by
    rw [← sum_andYesAt E i R f q fun _ => q]
    exact hsum _
  refine ⟨m⁻¹ • leftOnce i R (thought E f), ?_, (andYesAt_scaled E i R f q m).symm⟩
  rw [← h1] at hm ⊢
  exact density_leftOnce i hR.not_below hA hm

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
