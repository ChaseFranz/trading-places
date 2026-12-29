import TradingPlaces.Proof.FourDemandsWorldsCoins
import TradingPlaces.Proof.FourDemandsWorldsSure
import TradingPlaces.Proof.FourDemandsWorldsApart

/-!
# Four demands: none of the four can go (part 5)

**What is proved here.**

* `none_of_the_four_can_go`: claim V (`NoneOfTheFour`). Without the demand 0: four questions, all
  chances, and a step that moves only what sets the two apart. Without the demand 1: one question,
  always at even odds. Without the demand 2: one question, all chances, and a step that does
  nothing. Without the demand 3: the die with five faces.
* `none_can_go_with_three_questions`: the same with three questions each time, as many as a full
  list has for two levels. There the count of the questions settles nothing. In each of the four
  worlds there is a way in which all answers are sure, and no quantum thing that is asked a full
  list of questions, one at least, has such a way.
* `fiveFaces`, `fourFaces` and the same with sure ways only, `fiveFacesSure`, `fourFacesSure`: the
  dice as worlds of their own, and what they meet and what not.
* `alike_alone_is_not_enough`: the demand 3 cannot be put in the weaker form that speaks only of
  two that are alike.

**The two rules.** *Five faces* stand in a ring. Where the one shows `k` and the other `l`, each
leaps over the other and lands as far beyond it as it was before it: the one on `2 l - k`, the
other on `2 k - l`, counted round the ring. A second step brings the one to `5 k - 4 l`, and on a
ring of five that is `l`. So two steps are the trade. *Four faces:* two that show unlike faces go
over to the two faces that neither of them shows, in such an order that a second step brings them
back, traded. In both cases equal faces stay.
-/

namespace HalfATrade

open Matrix Levels

/-! ## Two rules that move faces -/

/-- **Each leaps over the other.** Five faces stand in a ring. The one that is at `k`, with the
other at `l`, lands as far beyond the other as it was before it: at `2 l - k`, counted round the
ring. -/
def leap (k l : Fin 5) : Fin 5 := 2 * l - k

/-- If each leaps over the other twice, the two have traded places. -/
theorem leap_twice : ∀ k l, leap (leap k l) (leap l k) = l := by decide

/-- Two on the same face stay there. -/
theorem leap_alike : ∀ k, leap k k = k := by decide

/-- **They go over to the two other faces.** Of four faces, the one die shows `k` and the other
`l`. This is where the one goes: if the two faces are unlike, to one of the two that neither
shows; if they are equal, it stays. -/
def goOver (k l : Fin 4) : Fin 4 :=
  (![![0, 2, 3, 2], ![3, 1, 0, 0], ![1, 3, 2, 1], ![1, 2, 0, 3]] : Fin 4 → Fin 4 → Fin 4) k l

/-- If the two go over twice, they have traded places. -/
theorem goOver_twice : ∀ k l, goOver (goOver k l) (goOver l k) = l := by decide

/-- Two on the same face stay there. -/
theorem goOver_alike : ∀ k, goOver k k = k := by decide

/-- If the two faces are unlike, they go to two unlike faces that neither of them shows. -/
theorem goOver_other : ∀ k l, k ≠ l →
    goOver k l ≠ k ∧ goOver k l ≠ l ∧ goOver l k ≠ k ∧ goOver l k ≠ l ∧
      goOver k l ≠ goOver l k := by
  decide

/-! ## The dice as worlds of their own -/

/-- **The die with five faces.** Four questions, *is it this face?* for each face but the last.
All odds of the faces are ways. In a step each leaps over the other, round the ring of the faces.
-/
noncomputable def fiveFaces : KindOfThing (Fin 4) := die leap

/-- **The die with four faces.** Three questions, as many as for a quantum bit. All odds of the
faces are ways. In a step two that show unlike faces go over to the two faces that neither shows.
-/
noncomputable def fourFaces : KindOfThing (Fin 3) := die goOver

/-- The die with five faces that always shows one of them for sure. -/
noncomputable def fiveFacesSure : KindOfThing (Fin 4) := sureDie leap

/-- The die with four faces that always shows one of them for sure. -/
noncomputable def fourFacesSure : KindOfThing (Fin 3) := sureDie goOver

/-- **What the die with five faces meets, and what not.** All odds of its five faces are ways. It
meets the demands 0, 1 and 2: whatever steps are taken, all answers come by chance, each question
asks for something of its own, and two steps are the trade. It does not meet the demand 3. Not
even two that are alike are always left as they are. And its ways are not among those of a quantum
thing that is asked a full list of questions, with any number of levels. -/
theorem five_faces : (∀ i, Asks fiveFaces i ↔ i ≠ 3) ∧
    (∃ x ∈ fiveFaces.ways, fiveFaces.step (onTheirOwn x x) ≠ onTheirOwn x x) ∧
    ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
      FullList E ∧ fiveFaces.ways ⊆ quantumWays E :=
  ⟨die_meets leap_twice, die_not_alike leap_twice, faces_not_quantum (sure_is_way leap ⟨0, rfl⟩)⟩

/-- **What the die with four faces meets, and what not.** The same as for the one with five faces,
though it is asked three questions, as many as a full list has for two levels: the demands 0, 1
and 2 are met, the demand 3 is not, not even two that are alike are always left as they are, and
its ways are not among those of a quantum thing that is asked a full list of questions, with any
number of levels. -/
theorem four_faces : (∀ i, Asks fourFaces i ↔ i ≠ 3) ∧
    (∃ x ∈ fourFaces.ways, fourFaces.step (onTheirOwn x x) ≠ onTheirOwn x x) ∧
    ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ),
      FullList E ∧ fourFaces.ways ⊆ quantumWays E :=
  ⟨die_meets goOver_twice, die_not_alike goOver_twice,
    faces_not_quantum (sure_is_way goOver ⟨0, rfl⟩)⟩

/-- **The die with five faces, with sure ways only.** The only ways are the five sure faces. The
demands 0, 1 and 2 are met, and the demand 3 is not. Two that are surely alike are left as they
are. But if a toss has settled which of two is in the way `x` and which in the way `y`, a step
changes something, for each two different ways. And its ways are not among those of a quantum thing
that is asked a full list of questions, with any number of levels. -/
theorem five_faces_sure : (∀ i, Asks fiveFacesSure i ↔ i ≠ 3) ∧
    (∀ x ∈ fiveFacesSure.ways, fiveFacesSure.step (onTheirOwn x x) = onTheirOwn x x) ∧
    (∀ x ∈ fiveFacesSure.ways, ∀ y ∈ fiveFacesSure.ways, x ≠ y →
      fiveFacesSure.step (eitherWay x y) ≠ eitherWay x y) ∧
    ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
      FullList E ∧ fiveFacesSure.ways ⊆ quantumWays E :=
  ⟨sureDie_meets leap_twice, sureDie_alike leap_alike, sureDie_settled leap_twice,
    faces_not_quantum (k := 0) ⟨0, rfl⟩⟩

/-- **The die with four faces, with sure ways only.** The same as for the one with five faces,
with three questions. -/
theorem four_faces_sure : (∀ i, Asks fourFacesSure i ↔ i ≠ 3) ∧
    (∀ x ∈ fourFacesSure.ways, fourFacesSure.step (onTheirOwn x x) = onTheirOwn x x) ∧
    (∀ x ∈ fourFacesSure.ways, ∀ y ∈ fourFacesSure.ways, x ≠ y →
      fourFacesSure.step (eitherWay x y) ≠ eitherWay x y) ∧
    ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ),
      FullList E ∧ fourFacesSure.ways ⊆ quantumWays E :=
  ⟨sureDie_meets goOver_twice, sureDie_alike goOver_alike, sureDie_settled goOver_twice,
    faces_not_quantum (k := 0) ⟨0, rfl⟩⟩

/-- **Two that are alike are not enough for the demand 3.** There is a kind of thing with three
questions that meets the demands 0, 1 and 2, in which two that are in the same way, each on its
own, are always left as they are, and whose ways are not among those of a quantum thing that is
asked a full list of questions, with any number of levels. (So the demand 3 has to speak of the
toss, as long as nothing is said of tosses between ways of one thing.) -/
theorem alike_alone_is_not_enough : ∃ K : KindOfThing (Fin 3), Asks K 0 ∧ Asks K 1 ∧ Asks K 2 ∧
    (∀ x ∈ K.ways, K.step (onTheirOwn x x) = onTheirOwn x x) ∧
    ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ), FullList E ∧ K.ways ⊆ quantumWays E :=
  ⟨fourFacesSure, (four_faces_sure.1 0).mpr (by decide), (four_faces_sure.1 1).mpr (by decide),
    (four_faces_sure.1 2).mpr (by decide), four_faces_sure.2.1, four_faces_sure.2.2.2⟩

/-! ## None of the four can go -/

/-- **Claim V. None of the four can go.** Whichever of the four demands is left out, there is a
kind of thing with finitely many questions, one at least, that meets the three others and whose
ways are not those of a quantum thing asked a full list of questions, with no number of levels,
not even some of them. -/
theorem none_of_the_four_can_go : NoneOfTheFour := by
  intro i
  fin_cases i
  · exact ⟨3, apartKind leap, apartKind_meets leap_twice,
      fun ⟨_, E, hE, _⟩ => not_four_questions E hE⟩
  · exact ⟨0, evenCoin, fun j hj => (evenCoin_meets j).mpr hj,
      fun ⟨_, E, hE, _⟩ => not_one_question E hE⟩
  · exact ⟨0, stillCoin, fun j hj => (stillCoin_meets j).mpr hj,
      fun ⟨_, E, hE, _⟩ => not_one_question E hE⟩
  · exact ⟨3, fiveFaces, fun j hj => (five_faces.1 j).mpr hj, five_faces.2.2⟩

/-- **One way only:** the last face for sure, so each answer is no, and a step that does nothing. -/
def oneWay (d : ℕ) : KindOfThing (Fin (d + 1)) where
  ways := {faceUp (Fin.last (d + 1))}
  step := LinearMap.id

/-- One way only meets all demands but the demand 1. -/
theorem oneWay_meets (d : ℕ) (i : Fin 4) : Asks (oneWay d) i ↔ i ≠ 1 := by
  have h : ∀ x ∈ (oneWay d).ways, x = faceUp (Fin.last (d + 1)) := fun x hx => hx
  constructor
  · rintro h1 rfl
    obtain ⟨x, hx, y, hy, hxy, -⟩ := h1 0
    exact hxy (by rw [h x hx, h y hy])
  · intro hi
    fin_cases i
    · refine asks_zero_of_nothing (fun x hx => ?_) rfl
      rw [h x hx]
      exact chances_of_faceUp _
    · exact absurd rfl hi
    · intro x hx y hy
      rw [h x hx, h y hy]
      rfl
    · exact asks_three_of_nothing rfl

/-- **All chances, and nothing happens:** all chances are ways, and a step does nothing. -/
def allStill (d : ℕ) : KindOfThing (Fin (d + 1)) where
  ways := {x | ChancesOfOne x}
  step := LinearMap.id

/-- All chances with a step that does nothing meet all demands but the demand 2. -/
theorem allStill_meets (d : ℕ) (i : Fin 4) : Asks (allStill d) i ↔ i ≠ 2 := by
  constructor
  · rintro h rfl
    have h1 := h _ (chances_of_faceUp 0) _ (chances_of_faceUp (Fin.last (d + 1)))
    have h2 := congrFun (congrFun (congrFun (congrFun h1 0) true) 0) false
    have h3 : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 := Fin.last_pos.ne'
    simp [allStill, onTheirOwn, faceUp_yes, faceUp_no, h3] at h2
  · intro hi
    fin_cases i
    · exact asks_zero_of_nothing (fun x hx => hx) rfl
    · exact asks_one_of_faces chances_of_faceUp
    · exact absurd rfl hi
    · exact asks_three_of_nothing rfl

/-- **None of the four can go, also with three questions each time.** Whichever of the four
demands is left out, there is a kind of thing with three questions, as many as a full list has for
two levels, that meets the three others and not the one left out, and whose ways are not among
those of a quantum thing that is asked a full list of questions, with any number of levels. -/
theorem none_can_go_with_three_questions : ∀ i : Fin 4, ∃ K : KindOfThing (Fin 3),
    (∀ j, Asks K j ↔ j ≠ i) ∧
      ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ), FullList E ∧ K.ways ⊆ quantumWays E := by
  intro i
  fin_cases i
  · refine ⟨apartKind goOver, fun j => ⟨?_, apartKind_meets goOver_twice j⟩,
      faces_not_quantum (faceUp_mem_apart goOver 0)⟩
    rintro h rfl
    exact apartKind_fails goOver_twice (a := 0) (b := 1) (by decide) h
  · exact ⟨oneWay 2, oneWay_meets 2, faces_not_quantum (k := Fin.last 3) rfl⟩
  · exact ⟨allStill 2, allStill_meets 2, faces_not_quantum (k := 0) (chances_of_faceUp 0)⟩
  · exact ⟨fourFaces, four_faces.1, four_faces.2.2⟩

end HalfATrade
