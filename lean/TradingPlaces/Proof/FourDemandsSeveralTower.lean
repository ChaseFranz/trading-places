import TradingPlaces.Proof.FourDemandsSeveralGroups

/-!
# Four demands: round after round (part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Things of things are things. So one can take several of the things of things as one, and so on.

What is proved here, in plain words:

* `round_after_round`: begin with a kind of thing that meets the four demands. In each round take
  some number of the things of the round before as one, one at least, a number for each round as one
  likes, in the ways that can come about for them by steps of theirs. This goes on without end, and
  in each round it is a kind of thing that meets the four demands, with a step of its own. **Nothing
  is taken as given here.**
* `levels_after_rounds`: if the single things are quantum things with `N` levels, those of a later
  round have `N` to the power of the number of the single things in one of them.
* `all_come_about_in_each_round`: **with claim O of part 4 (`TheListIsEnough`) taken as
  given,** the things of each round but the round nought can be in all ways of such a quantum thing,
  the rim counted in.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several

namespace Several

section Rounds

variable {Q : Type} {N : ℕ}

/-- **What a thing of the round `k` can be asked.** In the round nought there are the single things.
A thing of the round `k + 1` is made of `s k + 1` things of the round `k`, taken as one. -/
def RoundQuestions (Q : Type) (s : ℕ → ℕ) : ℕ → Type
  | 0 => Q
  | k + 1 => OfSeveral (RoundQuestions Q s k) (s k + 1)

noncomputable instance roundFintype [Fintype Q] (s : ℕ → ℕ) :
    (k : ℕ) → Fintype (RoundQuestions Q s k)
  | 0 => inferInstanceAs (Fintype Q)
  | k + 1 =>
    letI := roundFintype s k
    inferInstanceAs (Fintype (OfSeveral (RoundQuestions Q s k) (s k + 1)))

instance roundNonempty [Nonempty Q] (s : ℕ → ℕ) : (k : ℕ) → Nonempty (RoundQuestions Q s k)
  | 0 => inferInstanceAs (Nonempty Q)
  | k + 1 =>
    haveI := roundNonempty s k
    inferInstanceAs (Nonempty (OfSeveral (RoundQuestions Q s k) (s k + 1)))

/-- How many levels a thing of the round `k` has, if the single things have `N`. -/
def roundLevels (N : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => roundLevels N s k ^ (s k + 1)

/-- The matrices of the questions to a thing of the round `k`. -/
noncomputable def roundList (E : Q → Matrix (Fin N) (Fin N) ℂ) (s : ℕ → ℕ) : (k : ℕ) →
    RoundQuestions Q s k → Matrix (Fin (roundLevels N s k)) (Fin (roundLevels N s k)) ℂ
  | 0 => E
  | k + 1 => severalList (roundList E s k) (s k + 1)

/-- A thing of the round `k` has `N` to the power of the number of single things in it. -/
theorem levels_after_rounds (N : ℕ) (s : ℕ → ℕ) (k : ℕ) :
    roundLevels N s k = N ^ ∏ j ∈ Finset.range k, (s j + 1) := by
  induction k with
  | zero => simp [roundLevels]
  | succ k ih => rw [roundLevels, ih, Finset.prod_range_succ, pow_mul]

theorem fullList_roundList [Fintype Q] {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E)
    (s : ℕ → ℕ) : ∀ k, FullList (roundList E s k)
  | 0 => hE
  | k + 1 => fullList_severalList (fullList_roundList hE s k) (s k + 1)

end Rounds

end Several

/-- **Round after round, without end.** Take any kind of thing with a finite list of questions, one
at least, that meets the four demands. Then there are a number `N` of levels, two or more, and a
full list `E` of questions with which the things are quantum things, half traded, and for each row
`s` of numbers this holds. There is a row of kinds of thing that begins with the kind given; the
things of the round `k + 1` are `s k + 1` things of the round `k`, taken as one, in just the ways
that can come about for these; and in each round it is a kind of thing that meets the four demands,
half traded as a quantum thing with as many levels as `levels_after_rounds` says. -/
theorem round_after_round :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
        ∀ s : ℕ → ℕ, ∃ W : (k : ℕ) → KindOfThing (RoundQuestions Q s k), W 0 = K ∧
          (∀ k, (W (k + 1)).ways = severalAsOne '' {w | ComesAbout (W k) (s k + 1) w}) ∧
            ∀ k, HalfTradedAs (roundList E s k) (W k) ∧ ∀ i, Asks (W k) i := by
  intro Q _ _ K hK
  obtain ⟨N, hN, E, hE, h1⟩ := four_demands_are_enough Q K hK
  refine ⟨N, hN, E, hE, h1, fun s => ?_⟩
  have next : ∀ k (V : {V : KindOfThing (RoundQuestions Q s k) //
      HalfTradedAs (roundList E s k) V ∧ ∀ i, Asks V i}),
      ∃ V' : {V : KindOfThing (RoundQuestions Q s (k + 1)) //
        HalfTradedAs (roundList E s (k + 1)) V ∧ ∀ i, Asks V i},
        V'.1.ways = severalAsOne '' {w | ComesAbout V.1 (s k + 1) w} := by
    rintro k ⟨V, h2, h3⟩
    obtain ⟨V', h4, h5, h6⟩ :=
      several_of_half_traded (fullList_roundList hE s k) h2 (h3 1) (s k + 1)
    exact ⟨⟨V', h5, h6⟩, h4⟩
  choose g hg using next
  let W : (k : ℕ) → {V : KindOfThing (RoundQuestions Q s k) //
      HalfTradedAs (roundList E s k) V ∧ ∀ i, Asks V i} :=
    fun k => Nat.rec ⟨K, h1, hK⟩ (fun k V => g k V) k
  exact ⟨fun k => (W k).1, rfl, fun k => hg k (W k), fun k => (W k).2⟩

/-- **In each round all ways come about.** Given is claim O of part 4 (`TheListIsEnough`).
Take a kind of thing with a finite list of questions, one at least, that meets the four demands, and
a row of kinds of thing as in `round_after_round`, that goes with a full list `E`. Then for each
round but the round nought the ways of its things, the rim counted in, are all the ways of one
quantum thing that is asked the list of this round. (In the round nought the ways are those that are
given, and they may be fewer.) -/
theorem all_come_about_in_each_round (h : TheListIsEnough) {Q : Type} [Fintype Q] [Nonempty Q]
    {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) {s : ℕ → ℕ}
    {W : (k : ℕ) → KindOfThing (RoundQuestions Q s k)}
    (hW : ∀ k, (W (k + 1)).ways = severalAsOne '' {w | ComesAbout (W k) (s k + 1) w})
    (hD : ∀ k, HalfTradedAs (roundList E s k) (W k) ∧ ∀ i, Asks (W k) i) (k : ℕ) :
    closure (W (k + 1)).ways = quantumWays (roundList E s (k + 1)) := by
  rw [hW]
  exact closure_several (everything_comes_about_whichever_list h (hD k).2
    (fullList_roundList hE s k) (hD k).1 (s k + 1))

end HalfATrade
