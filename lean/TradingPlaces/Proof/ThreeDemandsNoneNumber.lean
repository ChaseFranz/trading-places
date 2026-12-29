import TradingPlaces.Proof.ThreeDemandsNone
import TradingPlaces.Proof.ThreeDemandsNoneCount
import TradingPlaces.Proof.FourDemandsGatheredNoNumber

/-!
# Three demands: no fixed number of things is enough (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The first demand speaks of whatever can come about, with as many things as one likes. Would it do to
ask it for what can come about with three things in all, or with a hundred? No.

**What is said and proved here.** `NoNumberIsEnoughForThree`, and `no_number_is_enough_for_three`:
for each number `m` there is a beginning with four questions that meets the second and the third
demand, in which a thing can be in more than one way, and for which all answers come by chance in
all that can come about with no more than `m` things in all (`WithNoMoreThan`). But these are not
quantum things: not all ways in which one of them can come about are ways of a quantum thing that is
asked a list which tells all, with no number of levels. `below_nought_with_more`: with more things a
chance does fall below nought.

**The way, in plain words.** The things are those of `FourDemandsGatheredNoNumber.lean`: they lean
by very little, and the step goes round a clock with five hours. For them it is known that no chance
falls below nought by steps alone, as long as there are no more than `m` things. By
`ThreeDemandsNoneCount` the same holds with tosses, with putting side by side and with asking. If
they were quantum things asked a list that tells all, then this list would be full, for each of the
four questions asks for something of its own. But no full list has just four questions.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels

/-- **No fixed number of things is enough.** For each number `m` there is a beginning with four
questions that meets the second and the third demand, in which a thing can be in more than one way,
and for which all answers come by chance in whatever can come about with no more than `m` things in
all. The ways in which one of the things can come about are not all among those of a quantum thing
that is asked a list which tells all, with no number of levels. -/
def NoNumberIsEnoughForThree : Prop :=
  ∀ m : ℕ, ∃ W : Beginning (Fin 4), (∀ j, j ≠ 0 → AsksOfAny W j) ∧ MoreThanOneWay W ∧
    (∀ (n : ℕ) (w : Row (Fin 4) n), WithNoMoreThan W m n w → ChancesOfRow w) ∧
      ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧
        ∀ w, CanComeAbout W 1 w → byItself w ∈ quantumWays E

namespace Three.LeftOut

variable {Q : Type*} {K : KindOfThing Q}

/-- Things that are each on their own, one at least, each in a way of the kind `K`, can come about
if there are single things only at the beginning, those of this kind. It takes no more than so many
things in all. -/
theorem count_of_apart {n : ℕ} (hn : 1 ≤ n) : ∀ x : Fin n → Way Q, (∀ i, x i ∈ K.ways) →
    WithNoMoreThan (singles K) n n (allApart x) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx
    have e : allApart x = rowOfOne (x 0) := by
      rw [← allApart_one]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
    rw [e]
    exact .there (W := singles K) (n := 1) (w := rowOfOne (x 0)) (hx 0) le_rfl
  | succ n _ ih =>
    intro x hx
    have e : allApart x = sideBySideRows (allApart fun i => x (Fin.castAdd 1 i))
        (rowOfOne (x (Fin.last n))) := by
      funext y a
      simp only [allApart, Fin.prod_univ_castSucc]
      rfl
    rw [e]
    exact .beside (ih _ fun i => hx _)
      (.there (W := singles K) (n := 1) (w := rowOfOne (x (Fin.last n))) (hx _) le_rfl)

/-- **From steps alone to all that can come about.** Take one thing at least, each in a way of the
kind `K` and on its own, and let any two take a step, as often as one likes. What comes of it can
come about if there are single things only at the beginning, those of this kind, and it takes no
more than so many things in all. -/
theorem count_of_steps {n : ℕ} {w : Row Q n} (hn : 1 ≤ n) (h : ComesOfSteps K w) :
    WithNoMoreThan (singles K) n n w := by
  induction h with
  | apart x hx => exact count_of_apart hn x hx
  | step i j hij _ ih => exact .step i j hij ih

/-- **Things with four questions that lean by little are no quantum things,** also if some of the
questions could be told by the others. -/
theorem little_not_told {δ : ℝ} (hδ : 0 < δ) : ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
    TellsAll E ∧ ∀ w, CanComeAbout (singles (leanLittle δ)) 1 w → byItself w ∈ quantumWays E := by
  rintro ⟨N, E, hE, hW⟩
  refine four_never_full N E (fullList_of_tellsAll hE fun q => ?_)
  obtain ⟨x, hx, y, hy, h⟩ := little_questions hδ q
  exact ⟨x, hW _ (single_comes_about hx), y, hW _ (single_comes_about hy), h⟩

/-- Things that lean by little have steady sums at first. -/
theorem little_steady (δ : ℝ) : SteadyAtFirst (leanLittle δ) :=
  ⟨fun _ hx => little_one hx, fun _ _ _ _ => fiveStep_mem _⟩

/-- All that can come about with things that lean by little is steady. -/
theorem little_all_steady {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {w : Row (Fin 4) n}
    (h : CanComeAbout (singles (leanLittle δ)) n w) : Steady w := by
  refine steady_of_groups (keeps_sums (little_steady δ) (little_questions hδ) (little_twice δ)
    (little_either_way δ)) (singles_all fun x hx => ?_) h
  rw [← allApart_one]
  exact ⟨others_allApart fun _ p q => by rw [little_one hx, little_one hx],
    total_allApart fun _ => little_one hx⟩

/-- Things that lean by little meet the second and the third demand, and one of them can be in more
than one way. -/
theorem little_meets {δ : ℝ} (hδ : 0 < δ) :
    (∀ j, j ≠ 0 → AsksOfAny (singles (leanLittle δ)) j) ∧
      MoreThanOneWay (singles (leanLittle δ)) := by
  have h1 := trade_demands_of_kind (W := singles (leanLittle δ)) (little_steady δ)
    (little_questions hδ) (little_twice δ) (little_either_way δ) rfl
    fun n w hw => little_all_steady hδ (.there hw)
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j
    · exact absurd rfl hj
    · exact h1.1
    · exact h1.2
  · obtain ⟨x, hx, y, hy, h, -⟩ := little_questions hδ 0
    exact ⟨_, _, single_comes_about hx, single_comes_about hy,
      fun e => h (congrFun (congrArg byItself e) 0)⟩

end Three.LeftOut

open Three.LeftOut

/-- **No fixed number of things is enough.** For each number `m` there is a beginning with four
questions that meets the second and the third demand, in which a thing can be in more than one way,
and for which all answers come by chance in whatever can come about with no more than `m` things in
all. The ways in which one of the things can come about are not all among those of a quantum thing
that is asked a list which tells all, with no number of levels. -/
theorem no_number_is_enough_for_three : NoNumberIsEnoughForThree := by
  intro m
  obtain ⟨δ, hδ, hc⟩ := well_if_little m
  refine ⟨singles (leanLittle δ), (little_meets hδ).1, (little_meets hδ).2, fun n w hw => ?_,
    little_not_told hδ⟩
  have h1 := little_all_steady hδ (count_iff.mpr ⟨m, hw⟩)
  exact ⟨not_below_with (fun k hk v hv => (hc k (by omega) v hv).not_below) hw, h1.2, h1.1⟩

/-- **It goes well with up to `m` things in all, and not with more.** For each number `m` there is a
beginning with four questions that meets the second and the third demand, for which all answers come
by chance in whatever can come about with no more than `m` things in all. But something can come
about, with more things than `m` in all, in which a number is below nought. (This rests on the
theorem of part 2.) -/
theorem below_nought_with_more (m : ℕ) : ∃ W : Beginning (Fin 4), (∀ j, j ≠ 0 → AsksOfAny W j) ∧
    (∀ (n : ℕ) (w : Row (Fin 4) n), WithNoMoreThan W m n w → ChancesOfRow w) ∧
      ∃ (k n : ℕ) (w : Row (Fin 4) n), m < k ∧ WithNoMoreThan W k n w ∧ ∃ y a, w y a < 0 := by
  obtain ⟨δ, hδ, hc⟩ := well_if_little m
  have h0 : ∀ (n : ℕ) (w : Row (Fin 4) n), WithNoMoreThan (singles (leanLittle δ)) m n w →
      ChancesOfRow w := fun n w hw => by
    have h1 := little_all_steady hδ (count_iff.mpr ⟨m, hw⟩)
    exact ⟨not_below_with (fun k hk v hv => (hc k (by omega) v hv).not_below) hw, h1.2, h1.1⟩
  refine ⟨singles (leanLittle δ), (little_meets hδ).1, h0, ?_⟩
  by_contra h
  have h1 : NeverBelow (leanLittle δ) := by
    intro n w hw y a
    by_contra h2
    push Not at h h2
    by_cases hn : n ≤ m
    · exact absurd ((hc n (by omega) w hw).not_below y a) (not_le.mpr h2)
    · exact absurd (h n n w (by omega) (count_of_steps (by omega) hw) y a) (not_le.mpr h2)
  obtain ⟨N, -, E, hE, -⟩ := less_is_enough (Fin 4) (leanLittle δ) (little_steady δ) h1
    (little_questions hδ) (little_twice δ) (little_either_way δ)
  exact four_never_full N E hE

end HalfATrade
