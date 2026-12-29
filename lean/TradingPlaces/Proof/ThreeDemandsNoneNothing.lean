import TradingPlaces.Proof.ThreeDemandsNoneRows
import TradingPlaces.Proof.FourDemandsWorlds

/-!
# Three demands: nothing to trade, nothing happens, for any two things (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

**What is proved here.** The third demand speaks only of two things for which a toss has settled
which is which. It says more:

* `third_demand_for_all_pairs`: let the first demand be met, for a finite list of questions. Then
  the third demand says the same as this: whatever two things that can come about together, each on
  its own or not, are left as they are by the whole trade, a step leaves them as they are, too. The
  second demand is not needed for this.
* `third_demand_of_all_pairs`: from the sentence on all pairs to the third demand not even the first
  is needed.
* `second_demand_for_all_pairs`: in the same way, if the first demand is met, for a finite list of
  questions, the second demand says the same as this: for whatever two things that can come about
  together, each on its own or not, two steps are the trade.

That the first demand cannot be left out is shown in `ThreeDemandsNoneFirst.lean` (not here).

**The way, in plain words.** Two things have come about together. Ask the one and go by its answer:
what is left of the other is a single thing that has come about, or nothing if the answer has the
chance nought. (Here the first demand is used: no chance is below nought.) So the table of the two
is a sum of tables of two that are each on their own in ways that can come about, each times a
number. If the trade leaves the table as it is, then the table is also the sum of the halves of
these tables and of their trades. Each of them is a toss that has settled which is which, and a step
goes along with sums.
-/

namespace HalfATrade

open AnyNumber Gather

namespace Three.LeftOut

variable {Q : Type*} {W : Beginning Q}

/-- The ways in which a single thing can come about. -/
def comeWays (W : Beginning Q) : Set (Way Q) := {x | CanComeAbout W 1 (rowOfOne x)}

theorem byItself_mem {w : Row Q 1} (h : CanComeAbout W 1 w) : byItself w ∈ comeWays W := by
  change CanComeAbout W 1 (rowOfOne (byItself w))
  rwa [rowOfOne_byItself]

/-- Two single things that can come about can come about side by side. -/
theorem own_comes {x y : Way Q} (hx : x ∈ comeWays W) (hy : y ∈ comeWays W) :
    CanComeAbout W 2 (rowOfTwo (onTheirOwn x y)) :=
  CanComeAbout.beside hx hy

/-- So can they after a toss has settled which of the two is which. -/
theorem either_comes {x y : Way Q} (hx : x ∈ comeWays W) (hy : y ∈ comeWays W) :
    CanComeAbout W 2 (rowOfTwo (eitherWay x y)) :=
  CanComeAbout.toss (1 / 2) (by norm_num) (by norm_num) (own_comes hx hy) (own_comes hy hx)

/-- The trade leaves alone a toss that has settled which is which. -/
theorem trade_either (x y : Way Q) : trade (eitherWay x y) = eitherWay x y := by
  rw [eitherWay_eq]
  funext p a q b
  simp only [trade, onTheirOwn, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- **What is left of the one when the other has answered** is a multiple of a way in which a single
thing can come about. Condition: two things that come about together answer by chance. -/
theorem left_of_one (h0 : ∀ w : Row Q 2, CanComeAbout W 2 w → ChancesOfRow w) {s : Both Q}
    (hs : CanComeAbout W 2 (rowOfTwo s)) (q : Q) (b : Bool) :
    (fun p a => s p a q b) ∈ Submodule.span ℝ (comeWays W) := by
  have hc := chances_two_of_row (h0 _ hs)
  by_cases hM : otherSays s q b = 0
  · have h1 : (fun p a => s p a q b) = (0 : Way Q) := by
      funext p a
      have h2 : s p true q b + s p false q b = 0 := (hc.other_by_itself q b p q).trans hM
      have h3 := hc.not_below p true q b
      have h4 := hc.not_below p false q b
      change s p a q b = 0
      cases a <;> linarith
    rw [h1]
    exact Submodule.zero_mem _
  · have e : ∀ (x : Fin 1 → Q) (a : Fin 1 → Bool), andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a =
        s (x 0) (a 0) q b := by
      intro x a
      simp only [andTheOneAt, rowOfTwo, Fin.insertNth_last']
      rfl
    have h1 := CanComeAbout.heard (n := 1) (Fin.last 1) q b (otherSays s q b) hM hs (by
      intro x
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
      simp only [e, Fintype.sum_bool]
      exact hc.other_by_itself q b (x 0) q)
    have h2 : onceHeard s q b ∈ comeWays W := by
      have h3 : (fun x a => andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a / otherSays s q b) =
          rowOfOne (onceHeard s q b) := by
        funext x a
        rw [e]
        rfl
      rw [h3] at h1
      exact h1
    have h3 : (fun p a => s p a q b) = otherSays s q b • onceHeard s q b := by
      funext p a
      simp only [Pi.smul_apply, smul_eq_mul, onceHeard]
      rw [mul_div_cancel₀ _ hM]
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h2)

/-- The same for the other one, when the one has answered. -/
theorem left_of_other (h0 : ∀ w : Row Q 2, CanComeAbout W 2 w → ChancesOfRow w) {s : Both Q}
    (hs : CanComeAbout W 2 (rowOfTwo s)) (p : Q) (a : Bool) :
    s p a ∈ Submodule.span ℝ (comeWays W) := by
  have hc := chances_two_of_row (h0 _ hs)
  by_cases hM : s p a p true + s p a p false = 0
  · have h1 : s p a = (0 : Way Q) := by
      funext q b
      have h2 : s p a q true + s p a q false = 0 := (hc.one_by_itself p a q p).trans hM
      have h3 := hc.not_below p a q true
      have h4 := hc.not_below p a q false
      change s p a q b = 0
      cases b <;> linarith
    rw [h1]
    exact Submodule.zero_mem _
  · have e : ∀ (x : Fin 1 → Q) (c : Fin 1 → Bool), andTheOneAt (0 : Fin 2) (rowOfTwo s) p a x c =
        s p a (x 0) (c 0) := by
      intro x c
      simp only [andTheOneAt, rowOfTwo, Fin.insertNth_zero']
      rfl
    have h1 := CanComeAbout.heard (n := 1) 0 p a _ hM hs (by
      intro x
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
      simp only [e, Fintype.sum_bool]
      exact hc.one_by_itself p a (x 0) p)
    have h2 : (fun q b => s p a q b / (s p a p true + s p a p false)) ∈ comeWays W := by
      have h3 : (fun x c => andTheOneAt (0 : Fin 2) (rowOfTwo s) p a x c /
          (s p a p true + s p a p false)) =
            rowOfOne fun q b => s p a q b / (s p a p true + s p a p false) := by
        funext x c
        rw [e]
        rfl
      rw [h3] at h1
      exact h1
    have h3 : s p a = (s p a p true + s p a p false) •
        (fun q b => s p a q b / (s p a p true + s p a p false) : Way Q) := by
      funext q b
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ hM]
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h2)

/-- **Tables made of single things.** For a finite list of questions: if whatever the one is asked
and answers, what is left of the other is made of ways of the set `X`, and the same the other way
round, then the table is made of tables of two that are each on their own in ways of `X`. -/
theorem made_of_own [Finite Q] {X : Set (Way Q)} {s : Both Q}
    (h1 : ∀ q b, (fun p a => s p a q b) ∈ Submodule.span ℝ X)
    (h2 : ∀ p a, s p a ∈ Submodule.span ℝ X) :
    s ∈ Submodule.span ℝ {t | ∃ x ∈ X, ∃ y ∈ X, onTheirOwn x y = t} := by
  classical
  have := Fintype.ofFinite Q
  -- a linear map onto the span that leaves the span as it is
  obtain ⟨g, hg⟩ := (Submodule.span ℝ X).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.span ℝ X).subtype_injective)
  let P : Way Q →ₗ[ℝ] Way Q := (Submodule.span ℝ X).subtype ∘ₗ g
  have hP : ∀ x ∈ Submodule.span ℝ X, P x = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)
  let u : Q × Bool → Way Q := fun c p a => if (p, a) = c then 1 else 0
  have hu : ∀ x : Way Q, x = ∑ c : Q × Bool, x c.1 c.2 • u c := by
    intro x
    funext p a
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (p, a), ite_eq_left (Finset.mem_univ _)]
  have h3 : s = ∑ c : Q × Bool, onTheirOwn (P (u c)) (s c.1 c.2) := by
    funext p a q b
    have h4 := hP _ (h1 q b)
    rw [hu fun p a => s p a q b, map_sum] at h4
    have h5 := congrFun (congrFun h4 p) a
    rw [← hu fun p a => s p a q b] at h5
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h5
    simp only [Finset.sum_apply, onTheirOwn]
    rw [← h5]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [h3]
  refine Submodule.sum_mem _ fun c _ => ?_
  exact LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (Submodule.span ℝ {t | ∃ x ∈ X, ∃ y ∈ X, onTheirOwn x y = t}) X X (ownMap Q)
    (fun x hx y hy => Submodule.subset_span ⟨x, hx, y, hy, rfl⟩) _ _ (g (u c)).2 (h2 c.1 c.2)

/-- **Each table of two that come about together is made of single things that come about.**
Conditions: a finite list of questions, and two things that come about together answer by chance. -/
theorem pair_made_of_own [Finite Q] (h0 : ∀ w : Row Q 2, CanComeAbout W 2 w → ChancesOfRow w)
    {s : Both Q} (hs : CanComeAbout W 2 (rowOfTwo s)) :
    s ∈ Submodule.span ℝ {t | ∃ x ∈ comeWays W, ∃ y ∈ comeWays W, onTheirOwn x y = t} :=
  made_of_own (left_of_one h0 hs) (left_of_other h0 hs)

/-- If the third demand is met, a step leaves alone each table that is made of single things that
can come about, taken together with its trade. -/
theorem leaves_with_trade (h2 : AsksOfAny W 2) {s : Both Q} (hs : s ∈ Submodule.span ℝ
    {t | ∃ x ∈ comeWays W, ∃ y ∈ comeWays W, onTheirOwn x y = t}) :
    W.step (s + trade s) = s + trade s := by
  refine LinearMap.eqOn_span' (f := W.step ∘ₗ (LinearMap.id + tradeMap Q))
    (g := LinearMap.id + tradeMap Q) ?_ hs
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h3 := h2 _ _ hx hy
  rw [byItself_rowOfOne, byItself_rowOfOne] at h3
  have h4 : onTheirOwn x y + trade (onTheirOwn x y) = (2 : ℝ) • eitherWay x y := by
    rw [trade_own, eitherWay_eq]
    module
  change W.step (onTheirOwn x y + trade (onTheirOwn x y)) = _
  rw [h4, map_smul, h3, ← h4]
  rfl

/-- If the second demand is met, two steps are the trade for each table that is made of single
things that can come about. -/
theorem twice_on_made (h1 : AsksOfAny W 1) {s : Both Q} (hs : s ∈ Submodule.span ℝ
    {t | ∃ x ∈ comeWays W, ∃ y ∈ comeWays W, onTheirOwn x y = t}) :
    W.step (W.step s) = trade s := by
  refine LinearMap.eqOn_span' (f := W.step ∘ₗ W.step) (g := tradeMap Q) ?_ hs
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change W.step (W.step (onTheirOwn x y)) = trade (onTheirOwn x y)
  rw [trade_own]
  exact h1 _ _ hx hy

end Three.LeftOut

open Three.LeftOut

variable {Q : Type*} {W : Beginning Q}

/-- **Nothing to trade, nothing happens, for any two things together.** Whatever two things that can
come about together, each on its own or not, are left as they are by the whole trade, a step leaves
them as they are, too. -/
def NothingToTradeNothingHappens (W : Beginning Q) : Prop :=
  ∀ s : Both Q, CanComeAbout W 2 (rowOfTwo s) → trade s = s → W.step s = s

/-- **Two steps are the trade, for any two things together,** each on its own or not. -/
def TwoStepsAreTheTrade (W : Beginning Q) : Prop :=
  ∀ s : Both Q, CanComeAbout W 2 (rowOfTwo s) → W.step (W.step s) = trade s

/-- **What is said of all pairs holds for a toss that has settled which is which.** If a step leaves
alone whatever two things that can come about together are left alone by the whole trade, then the
third demand is met. (Neither of the two other demands is needed, nor that the list is finite.) -/
theorem third_demand_of_all_pairs (h : NothingToTradeNothingHappens W) : AsksOfAny W 2 :=
  fun _ _ hv hw => h _ (either_comes (byItself_mem hv) (byItself_mem hw)) (trade_either _ _)

/-- **The third demand says the same of all pairs.** Let the first demand be met: whatever comes
about, all answers come by chance. And let the list of questions be finite. Then the third demand is
met if and only if a step leaves as they are whatever two things that can come about together, each
on its own or not, are left as they are by the whole trade. (The second demand is not needed. Of the
first only this is used: two things that come about together answer by chance.) -/
theorem third_demand_for_all_pairs [Finite Q] (h0 : AsksOfAny W 0) :
    AsksOfAny W 2 ↔ NothingToTradeNothingHappens W := by
  refine ⟨fun h2 s hs ht => ?_, third_demand_of_all_pairs⟩
  have h3 := leaves_with_trade h2 (pair_made_of_own (h0 2) hs)
  rw [ht, ← two_smul ℝ, map_smul] at h3
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h3

/-- **The second demand says the same of all pairs.** Let the first demand be met, for a finite list
of questions. Then the second demand is met if and only if two steps are the trade for whatever two
things that can come about together, each on its own or not. -/
theorem second_demand_for_all_pairs [Finite Q] (h0 : AsksOfAny W 0) :
    AsksOfAny W 1 ↔ TwoStepsAreTheTrade W := by
  refine ⟨fun h1 s hs => twice_on_made h1 (pair_made_of_own (h0 2) hs), fun h v w hv hw => ?_⟩
  rw [h _ (own_comes (byItself_mem hv) (byItself_mem hw)), trade_own]

end HalfATrade
