import TradingPlaces.Proof.ThreeDemandsNoneTells
import TradingPlaces.Proof.FourDemandsBackKinds
import TradingPlaces.Proof.FourDemandsWorldsAllOdds
import TradingPlaces.Proof.FourDemandsWorldsNone

/-!
# Three demands: none of the three can go (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The words are in `ThreeDemandsWords.lean` and were saved before any proof was begun. This is the
second point of step 12 of the argument by hand (a note that is not here).

**What is proved here.** `none_of_the_three_can_go` (`NoneOfTheThree`): whichever of the three
demands is left out, there are things with three questions that meet the two others and can be in
more than one way, and not all ways of one of them are ways of a quantum thing that is asked a list
which tells all, with no number of levels. The three worlds begin with single things only:

* *Without the first demand* (by chance, whatever happens): all chances are ways of one thing, and
  the step is that of a quantum bit with three questions, half the trade.
* *Without the second* (two steps are the trade): all chances are ways, and a step does nothing.
* *Without the third* (nothing to trade, nothing happens): a die with four faces, asked for three of
  them, with all odds as ways. In a step two that show unlike faces go over to the two faces that
  neither of them shows.

**The way, in plain words.** In each of the three worlds there are four ways in which all answers
are sure: one yes, or none. A list that tells all and can tell these four apart is a full list, and
a quantum thing that is asked a full list is never sure of all its answers. In the first world
numbers below nought can come about. There the two demands on the trade are met for all rows whose
numbers add up to one and in which how likely the answers of the others are does not hang on what
the one is asked (`Steady`). In the two other worlds all that comes about comes by chance.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels

namespace Three.LeftOut

variable {Q : Type*}

/-- If one thing answers by chance, so does the row that holds it alone. -/
theorem chances_rowOfOne {x : Way Q} (h : ChancesOfOne x) : ChancesOfRow (rowOfOne x) := by
  rw [← allApart_one]
  exact chances_of_allApart fun _ => h

/-! ## Without the first demand -/

/-- **The two demands on the trade say nothing of chances below nought.** Take a kind of thing with
a finite list of questions, one at least. Let its ways and one step of two of them be steady
(`SteadyAtFirst`), let each question ask for something of its own, let two steps be the trade, and
let a step leave alone a toss that has settled which is which. (These are the demands 1, 2 and 3 of
the four.) Take its step, and let the groups that are there at the beginning be any steady rows:
their numbers add up to one, and how likely the answers of the others are does not hang on what the
one is asked. Then the second and the third of the three demands are met. -/
theorem trade_demands_of_kind [Fintype Q] [Nonempty Q] {K : KindOfThing Q} (he : SteadyAtFirst K)
    (d1 : Asks K 1) (d2 : Asks K 2) (d3 : Asks K 3) {W : Beginning Q} (hT : W.step = K.step)
    (hg : ∀ n, ∀ w ∈ W.groups n, Steady w) : AsksOfAny W 1 ∧ AsksOfAny W 2 := by
  have hs : ∀ v, CanComeAbout W 1 v → byItself v ∈ steadySums Q := fun v hv p q => by
    have h1 := byItself_steady
      (steady_of_groups (by rw [hT]; exact keeps_sums he d1 d2 d3) hg hv)
    rw [h1, h1]
  constructor
  · intro v w hv hw
    rw [hT, twice_on_pairs he d1 d2 _ (own_mem (hs v hv) (hs w hw)), trade_own]
  · intro v w hv hw
    have h1 := either_way_on_pairs he d1 d3 _ (own_mem (hs v hv) (hs w hw))
    rw [trade_own] at h1
    rw [hT, eitherWay_eq, map_smul, h1]

/-- **All chances as ways, and the step of a kind of thing.** There are single things only. -/
def allChances (K : KindOfThing Q) : Beginning Q :=
  singles ⟨{x | ChancesOfOne x}, K.step⟩

/-! ## Without the second demand -/

/-- If a step does nothing and all groups that are there at the beginning answer by chance, then all
that can come about answers by chance. -/
theorem chances_of_still {W : Beginning Q} (hT : W.step = LinearMap.id)
    (hg : ∀ n, ∀ w ∈ W.groups n, ChancesOfRow w) {n : ℕ} {w : Row Q n} (h : CanComeAbout W n w) :
    ChancesOfRow w := by
  induction h with
  | there h => exact hg _ _ h
  | beside _ _ h1 h2 => exact chances_beside h1 h2
  | step i j _ _ ih =>
    rw [hT, stepAmong_nothing]
    exact ih
  | toss c h0 h1 _ _ h2 h3 => exact chances_tossed h2 h3 h0 h1
  | heard i q b m hm _ hs ih => exact chances_heard ih i q b hm hs

/-! ## Without the third demand -/

section Dice

variable {d : ℕ} {g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)}

/-- What comes about with dice answers by chance, whatever the rule is by which a step moves the
faces. -/
theorem dice_by_chance {n : ℕ} {w : Row (Fin (d + 1)) n} (h : ComesAbout (die g) n w) :
    ChancesOfRow w := by
  obtain ⟨m, hm, rfl⟩ := odds_of_what_comes_about h
  exact chances_of_mix hm.1 hm.2 fun f => chances_of_allApart fun i => chances_of_faceUp (f i)

/-- **Dice meet the first two of the three demands.** Let two moves by the rule `g` be the trade.
Let single dice be there at the beginning, with all odds of their faces, and let a step move the
faces by this rule. Then whatever comes about, all answers come by chance, and two steps are the
trade for any two dice that are each on their own, however they came to be as they are. -/
theorem dice_meet (hg : ∀ k l, g (g k l) (g l k) = l) :
    AsksOfAny (singles (die g)) 0 ∧ AsksOfAny (singles (die g)) 1 := by
  have h0 : AsksOfAny (singles (die g)) 0 := fun n w hw =>
    dice_by_chance (comes_about_of_singles (fun m v hv => (dice_by_chance hv).add_up) hw)
  refine ⟨h0, fun v w hv hw => ?_⟩
  have h1 := byOdds_readFace (byItself_steady (steady_of_chances (h0 1 v hv)))
  have h2 := byOdds_readFace (byItself_steady (steady_of_chances (h0 1 w hw)))
  have h3 := twice_byOdds (die_twice hg) (fun k => readFace k (byItself v))
    fun k => readFace k (byItself w)
  rwa [h1, h2] at h3

end Dice

end Three.LeftOut

open Three.LeftOut

/-- **None of the three can go.** Whichever of the three demands is left out, there are things with
three questions, as many as a quantum bit has, that meet the two others and can be in more than one
way, and the ways in which one of them can come to be are not all among those of a quantum thing
that is asked a list which tells all, with no number of levels. -/
theorem none_of_the_three_can_go : NoneOfTheThree := by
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
    refine ⟨_, fun j hj => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h2.1
    · exact h2.2
  · -- all chances, and a step that does nothing
    have h1 : ∀ k, CanComeAbout (singles (allStill 2)) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (chances_of_faceUp k)
    refine ⟨_, fun j hj => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact fun n w hw => chances_of_still rfl (singles_all fun x hx => chances_rowOfOne hx) hw
    · exact absurd rfl hj
    · exact fun _ _ _ _ => rfl
  · -- the die with four faces
    have h1 : ∀ k, CanComeAbout (singles fourFaces) 1 (rowOfOne (faceUp k)) := fun k =>
      single_comes_about (sure_is_way goOver ⟨k, rfl⟩)
    have h2 := dice_meet goOver_twice
    refine ⟨_, fun j hj => ?_, faces_more_than_one h1, faces_not_told h1⟩
    fin_cases j
    · exact h2.1
    · exact h2.2
    · exact absurd rfl hj

end HalfATrade
