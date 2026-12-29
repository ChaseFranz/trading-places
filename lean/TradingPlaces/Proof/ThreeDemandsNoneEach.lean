import TradingPlaces.Proof.ThreeDemandsNoneNumber
import TradingPlaces.Proof.FourDemandsGathered

/-!
# Three demands: the one that is left out is not met (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

**What is proved here.**

* `the_one_left_out_is_not_met`: in each of the three worlds of `ThreeDemandsNone.lean` just the two
  others are met. So each of the three demands says something that the two others do not say.
* `four_of_three`: let there be single things only at the beginning, those of a kind of thing in
  which each question asks for something of its own. If the three demands are met, so are the four.

**The way, in plain words.** What the demands say of any two single things, however they came to be
as they are, they say of those that are there at the beginning. So if the first demand were met in
the world with all chances and the step of the quantum bit, the four demands would be met there.
Then its ways would be ways of a quantum thing that is asked a full list (part 2 is used
here), and these are never sure of all answers.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels

namespace Three.LeftOut

variable {Q : Type*} {K : KindOfThing Q}

theorem two_of_one (h : AsksOfAny (singles K) 1) : Asks K 2 := fun _ hx _ hy =>
  h _ _ (single_comes_about hx) (single_comes_about hy)

theorem three_of_two (h : AsksOfAny (singles K) 2) : Asks K 3 := fun _ hx _ hy =>
  h _ _ (single_comes_about hx) (single_comes_about hy)

theorem zero_of_zero (h : AsksOfAny (singles K) 0) : Asks K 0 := by
  intro n w hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · induction hw with
    | apart x h => exact chances_of_allApart fun i => i.elim0
    | step i j _ _ _ => exact i.elim0
  · exact h n w (count_iff.mpr ⟨n, count_of_steps hn hw⟩)

/-- **From the three demands to the four.** Let there be single things only at the beginning, those
of the kind `K`, and let each question ask for something of its own among them. If the three demands
are met, then the kind `K` meets the four demands. -/
theorem four_of_three (h : ∀ i, AsksOfAny (singles K) i) (d1 : Asks K 1) : ∀ i, Asks K i := by
  intro i
  fin_cases i
  · exact zero_of_zero (h 0)
  · exact d1
  · exact two_of_one (h 1)
  · exact three_of_two (h 2)

/-- One thing: how likely the answers of the others are does not hang on what the one is asked, if
the sum of yes and no is the same for each question. -/
theorem others_of_single {x : Way Q} (h : ∀ p q, x p true + x p false = x q true + x q false) :
    OthersByThemselves (rowOfOne x) := by
  rw [← allApart_one]
  exact others_allApart fun _ => h

/-- No thing at all: this can come about as well, by asking a single thing and going by an answer
that does not have the chance nought. -/
theorem none_comes_about {x : Way Q} (hx : x ∈ K.ways) {q : Q} (h : x q true + x q false = 1)
    (x' : Fin 0 → Way Q) : CanComeAbout (singles K) 0 (allApart x') := by
  obtain ⟨b, hb⟩ : ∃ b, x q b ≠ 0 := by
    by_contra h1
    push Not at h1
    rw [h1, h1, add_zero] at h
    exact zero_ne_one h
  have e : ∀ (y : Fin 0 → Q) (a : Fin 0 → Bool), andTheOneAt 0 (rowOfOne x) q b y a = x q b := by
    intro y a
    simp only [andTheOneAt, rowOfOne, Fin.insertNth_apply_same]
  have h1 := CanComeAbout.heard (n := 0) 0 q b (x q b) hb (single_comes_about hx) (by
    intro y
    simp only [e, Finset.univ_unique, Finset.sum_singleton])
  have e1 : (fun y a => andTheOneAt 0 (rowOfOne x) q b y a / x q b) = allApart x' := by
    funext y a
    rw [e, div_self hb]
    simp [allApart]
  rwa [e1] at h1

/-- **The same can come about.** Let there be single things only at the beginning, those of the kind
`K`, one at least, and let there be a question. In each row that comes about with `K` in the sense
of the four demands let the chances add up to one. Then what can come about in the sense of the
three demands is just what comes about in the sense of the four, for any number of things. -/
theorem singles_iff [Nonempty Q] (hne : K.ways.Nonempty)
    (h1 : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ∀ y, ∑ a, w y a = 1) {n : ℕ} {w : Row Q n} :
    CanComeAbout (singles K) n w ↔ ComesAbout K n w := by
  refine ⟨comes_about_of_singles h1, fun h => ?_⟩
  induction h with
  | @apart n x hx =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨q⟩ := ‹Nonempty Q›
      exact none_comes_about hz (byItself_steady (w := rowOfOne z) ⟨others_of_single fun p q => by
        have a1 := h1 1 _ (way_comes_about hz)
        have a2 := a1 fun _ => p
        have a3 := a1 fun _ => q
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at a2 a3
        exact a2.trans a3.symm, h1 1 _ (way_comes_about hz)⟩ q) x
    · exact count_iff.mpr ⟨n, count_of_apart hn x hx⟩
  | step i j hij _ ih => exact .step i j hij ih
  | toss c h0 h1 _ _ ih1 ih2 => exact .toss c h0 h1 ih1 ih2
  | heard i q b m hm _ hs ih => exact .heard i q b m hm ih hs

end Three.LeftOut

open Three.LeftOut

/-- **Just the two others are met.** Whichever of the three demands one takes, there are things with
three questions, as many as a quantum bit has, that meet the two others and do not meet this one,
that can be in more than one way, and the ways in which one of them can come to be are not all among
those of a quantum thing that is asked a list which tells all, with no number of levels. (That the
first demand is not met in the first of these worlds rests on the theorem of part 2.) -/
theorem the_one_left_out_is_not_met : ∀ i : Fin 3, ∃ W : Beginning (Fin 3),
    (∀ j, AsksOfAny W j ↔ j ≠ i) ∧ MoreThanOneWay W ∧
      ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧
        ∀ w, CanComeAbout W 1 w → byItself w ∈ quantumWays E := by
  intro i
  fin_cases i
  · -- all chances, and the step of the quantum bit
    obtain ⟨E, hE, -⟩ :
        ∃ E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, FullList E ∧ ∀ q, (E q).trace = (2 : ℕ) / 2 :=
      exists_fullList 2 (by norm_num)
    have h1 : ∀ k, CanComeAbout (allChances (quantumKind hE)) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (chances_of_faceUp k)
    have hK := quantumKind_meets hE
    have h2 := trade_demands_of_kind (W := allChances (quantumKind hE)) (steady_at_first (hK 0))
      (hK 1) (hK 2) (hK 3) rfl (singles_all fun x hx => steady_of_chances (chances_rowOfOne hx))
    have h3 : ¬AsksOfAny (allChances (quantumKind hE)) 0 := by
      intro h0
      have h4 := four_of_three (K := ⟨{x | ChancesOfOne x}, (quantumKind hE).step⟩) (fun i => by
        fin_cases i
        · exact h0
        · exact h2.1
        · exact h2.2) (asks_one_of_faces chances_of_faceUp)
      obtain ⟨N, -, E', hE', h5⟩ := four_demands_are_enough _ _ h4
      exact faces_not_quantum (k := 0) (chances_of_faceUp 0) ⟨N, E', hE', h5.1⟩
    refine ⟨_, fun j => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact ⟨fun h => absurd h h3, fun h => absurd rfl h⟩
    · exact ⟨fun _ => by decide, fun _ => h2.1⟩
    · exact ⟨fun _ => by decide, fun _ => h2.2⟩
  · -- all chances, and a step that does nothing
    have h1 : ∀ k, CanComeAbout (singles (allStill 2)) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (chances_of_faceUp k)
    refine ⟨_, fun j => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact ⟨fun _ => by decide, fun _ n w hw =>
        chances_of_still rfl (singles_all fun x hx => chances_rowOfOne hx) hw⟩
    · exact ⟨fun h => absurd rfl ((allStill_meets 2 2).mp (two_of_one h)), fun h => absurd rfl h⟩
    · exact ⟨fun _ => by decide, fun _ _ _ _ _ => rfl⟩
  · -- the die with four faces
    have h1 : ∀ k, CanComeAbout (singles fourFaces) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (sure_is_way goOver ⟨k, rfl⟩)
    have h2 := dice_meet goOver_twice
    refine ⟨_, fun j => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact ⟨fun _ => by decide, fun _ => h2.1⟩
    · exact ⟨fun _ => by decide, fun _ => h2.2⟩
    · exact ⟨fun h => absurd rfl ((four_faces.1 3).mp (three_of_two h)), fun h => absurd rfl h⟩

end HalfATrade
