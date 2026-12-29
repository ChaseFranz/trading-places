import TradingPlaces.Proof.FourDemandsWorlds

/-!
# Four demands: two worlds with one question and a step that does nothing (part 5)

**What is proved here.**

* `evenCoin`: one question, always answered at even odds, and a step that does nothing. It meets
  the demands 0, 2 and 3 and not 1 (`evenCoin_meets`).
* `stillCoin`: one question, all chances, and a step that does nothing. It meets the demands 0, 1
  and 3 and not 2 (`stillCoin_meets`).

**The way, in plain words.** Where the step does nothing, all that comes of steps are things that
are each on their own. These answer by chance, and where nothing happens at all, nothing happens
to a toss that has settled which is which. If all things are in one and the same way, a trade does
not show either. If the one says yes and the other no, for sure, it does.
-/

namespace HalfATrade

variable {Q : Type*} {K : KindOfThing Q}

/-- If all ways of one thing come by chance and the step does nothing, the demand 0 is met. -/
theorem asks_zero_of_nothing (h : ∀ x ∈ K.ways, ChancesOfOne x) (hs : K.step = LinearMap.id) :
    Asks K 0 := by
  intro n w hw
  induction hw with
  | apart x hx => exact chances_of_allApart fun i => h _ (hx i)
  | step i j _ _ ih =>
    rw [hs, stepAmong_nothing]
    exact ih

/-- If the step does nothing, the demand 3 is met. -/
theorem asks_three_of_nothing (hs : K.step = LinearMap.id) : Asks K 3 := by
  intro x _ y _
  rw [hs]
  rfl

/-- **Always at even odds:** one question, one way, and a step that does nothing. -/
noncomputable def evenCoin : KindOfThing (Fin 1) where
  ways := {fun _ _ => 1 / 2}
  step := LinearMap.id

/-- **A coin that is left alone:** one question, all chances, and a step that does nothing. -/
def stillCoin : KindOfThing (Fin 1) where
  ways := {x | ChancesOfOne x}
  step := LinearMap.id

/-- The way that says yes for sure, or no for sure, to the one question. -/
def forSure (yes : Bool) : Way (Fin 1) := fun _ a => if a = yes then 1 else 0

theorem forSure_mem (yes : Bool) : forSure yes ∈ stillCoin.ways where
  not_below q a := by
    unfold forSure
    split_ifs <;> norm_num
  add_up q := by cases yes <;> simp [forSure]

/-- **Which demands the even coin meets:** all but the demand 1, that each question asks for
something of its own. (One question, always answered at even odds, and a step that does nothing.)
-/
theorem evenCoin_meets (i : Fin 4) : Asks evenCoin i ↔ i ≠ 1 := by
  have h : ∀ x ∈ evenCoin.ways, x = fun _ _ => 1 / 2 := fun x hx => hx
  constructor
  · rintro h1 rfl
    obtain ⟨x, hx, y, hy, hxy, -⟩ := h1 0
    exact hxy (by rw [h x hx, h y hy])
  · intro hi
    fin_cases i
    · refine asks_zero_of_nothing (fun x hx => ?_) rfl
      rw [h x hx]
      exact ⟨fun _ _ => by norm_num, fun _ => by norm_num⟩
    · exact absurd rfl hi
    · intro x hx y hy
      rw [h x hx, h y hy]
      rfl
    · exact asks_three_of_nothing rfl

/-- **Which demands the coin that is left alone meets:** all but the demand 2, that two steps are
the trade. (One question, all chances, and a step that does nothing.) -/
theorem stillCoin_meets (i : Fin 4) : Asks stillCoin i ↔ i ≠ 2 := by
  constructor
  · rintro h rfl
    have h1 := h _ (forSure_mem true) _ (forSure_mem false)
    have h2 := congrFun (congrFun (congrFun (congrFun h1 0) true) 0) false
    simp [stillCoin, onTheirOwn, forSure] at h2
  · intro hi
    fin_cases i
    · exact asks_zero_of_nothing (fun x hx => hx) rfl
    · intro q
      refine ⟨_, forSure_mem true, _, forSure_mem false, fun h => ?_, fun p hp => ?_⟩
      · have h1 := congrFun h true
        simp [forSure] at h1
      · exact absurd (Subsingleton.elim p q) hp
    · exact absurd rfl hi
    · exact asks_three_of_nothing rfl

end HalfATrade
