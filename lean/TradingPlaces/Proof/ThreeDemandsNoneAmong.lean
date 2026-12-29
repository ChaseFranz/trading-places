import TradingPlaces.Proof.ThreeDemandsNoneNothing
import TradingPlaces.Proof.FourDemandsGatheredOrder

/-!
# Three demands: the same for any two things among others (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

**What is proved here.** The second and the third demand speak of two things that are each on their
own, with nothing else there. If the first demand is met, for a finite list of questions, they say
just as much of any two things in any group that can come about, whatever else there is in it and
however the things hang together:

* `second_demand_among_others`: two steps of the two are their trade.
* `third_demand_among_others`: if the trade of the two leaves the whole group as it is, so does a
  step of the two.

**The way, in plain words.** Whatever the others are asked and answer, the table of the two is made
of tables of two single things that are each on their own (`two_among_made`). To see this, let the
others answer one after the other until only the two are left. If an answer has the chance nought,
all is nought from there on. For two alone this is `pair_made_of_own`.
-/

namespace HalfATrade

open AnyNumber Gather

namespace Three.LeftOut

variable {Q : Type*} {W : Beginning Q} {n : ℕ}

/-- **The ones at `i` and `j` have traded places,** and all others stay. -/
def tradedAt (i j : Fin n) (w : Row Q n) : Row Q n :=
  fun y a => w (fun m => y (Equiv.swap i j m)) fun m => a (Equiv.swap i j m)

/-- What is written at two places, read with the two places traded. -/
theorem read_traded {γ : Type*} {i j : Fin n} (hij : i ≠ j) (z : Fin n → γ) (c d : γ) :
    (fun m => Function.update (Function.update z i c) j d (Equiv.swap i j m)) =
      Function.update (Function.update z i d) j c := by
  funext m
  by_cases h1 : m = i
  · subst h1
    rw [Equiv.swap_apply_left, Function.update_self, Function.update_of_ne hij,
      Function.update_self]
  · by_cases h2 : m = j
    · subst h2
      rw [Equiv.swap_apply_right, Function.update_of_ne hij, Function.update_self,
        Function.update_self]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2, Function.update_of_ne h1,
        Function.update_of_ne h2, Function.update_of_ne h1]

/-- If the two trade places, their table is traded. -/
theorem theTwoAt_traded {i j : Fin n} (hij : i ≠ j) (w : Row Q n) (y : Fin n → Q)
    (a : Fin n → Bool) : theTwoAt (tradedAt i j w) i j y a = trade (theTwoAt w i j y a) := by
  funext p b q d
  simp only [theTwoAt, tradedAt, trade, read_traded hij]

/-- After a step of the two their table is what the step makes of it. -/
theorem theTwoAt_stepped (T : Both Q →ₗ[ℝ] Both Q) {i j : Fin n} (hij : i ≠ j) (w : Row Q n)
    (y : Fin n → Q) (a : Fin n → Bool) :
    theTwoAt (stepAmong T i j w) i j y a = T (theTwoAt w i j y a) := by
  funext p b q d
  change stepAmong T i j w _ _ = _
  simp only [stepAmong, theTwoAt_question_other w hij, theTwoAt_answer_other w hij,
    theTwoAt_question_one, theTwoAt_answer_one, Function.update_self, Function.update_of_ne hij]

/-- A row is told by the tables of the two. -/
theorem eq_of_theTwoAt {i j : Fin n} {w v : Row Q n}
    (h : ∀ y a, theTwoAt w i j y a = theTwoAt v i j y a) : w = v := by
  funext y a
  have h1 := congrFun (congrFun (congrFun (congrFun (h y a) (y i)) (a i)) (y j)) (a j)
  simpa only [theTwoAt, written_again] using h1

/-- The one at `m`, neither of the two, has answered: the table of the two is the same as before. -/
theorem theTwoAt_heard (w : Row Q (n + 1)) (m : Fin (n + 1)) (i j : Fin n) (y : Fin (n + 1) → Q)
    (a : Fin (n + 1) → Bool) : theTwoAt (andTheOneAt m w (y m) (a m)) i j
      (fun k => y (m.succAbove k)) (fun k => a (m.succAbove k)) =
        theTwoAt w (m.succAbove i) (m.succAbove j) y a := by
  funext p b q d
  simp only [theTwoAt, andTheOneAt]
  rw [Fin.insertNth_update, Fin.insertNth_update, Fin.insertNth_update, Fin.insertNth_update,
    taken_back, taken_back]

/-- **Two among others are made of single things.** Let the first demand be met, for a finite list
of questions. Take a group that can come about, and two different ones of it. Whatever the others
are asked and answer, the table of the two is a sum of tables of two single things that can come
about and are each on their own, each table times a number. -/
theorem two_among_made [Finite Q] (h0 : AsksOfAny W 0) : ∀ {n : ℕ} {w : Row Q n},
    CanComeAbout W n w → ∀ {i j : Fin n}, i ≠ j → ∀ y a, theTwoAt w i j y a ∈
      Submodule.span ℝ {t | ∃ x ∈ comeWays W, ∃ y ∈ comeWays W, onTheirOwn x y = t}
  | 0, _, _, i, _, _, _, _ => i.elim0
  | 1, _, _, i, j, hij, _, _ => absurd (Subsingleton.elim i j) hij
  | 2, w, hw, i, j, hij, y, a => by
    obtain ⟨s, rfl⟩ : ∃ s, rowOfTwo s = w := by
      refine ⟨fun p b q d => w ![p, q] ![b, d], ?_⟩
      funext y a
      simp only [rowOfTwo]
      congr 1 <;> · funext m; fin_cases m <;> rfl
    have h1 := pair_made_of_own (h0 2) hw
    have h6 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [theTwoAt_two]
    · have h2 : theTwoAt (rowOfTwo s) 1 0 y a = tradeMap Q s := by
        funext p b q d
        simp [theTwoAt, rowOfTwo, tradeMap_apply, trade]
      rw [h2]
      have h3 : Submodule.span ℝ {t | ∃ x ∈ comeWays W, ∃ y ∈ comeWays W, onTheirOwn x y = t} ≤
          (Submodule.span ℝ {t | ∃ x ∈ comeWays W, ∃ y ∈ comeWays W, onTheirOwn x y = t}).comap
            (tradeMap Q) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact Submodule.subset_span ⟨y, hy, x, hx, (trade_own x y).symm⟩
      exact h3 h1
  | n + 3, w, hw, i, j, hij, y, a => by
    obtain ⟨m, hi, hj⟩ := exists_third (i := i) (j := j)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    have hij' : i ≠ j := fun e => hij (congrArg _ e)
    rw [← theTwoAt_heard]
    have hc := h0 _ _ hw
    set v := andTheOneAt m w (y m) (a m) with hv
    have h1 : OthersByThemselves v := others_andTheOneAt hc.others_by_themselves m _ _
    have h2 : ∀ x b, 0 ≤ v x b := fun _ _ => hc.not_below _ _
    have h3 : ∀ x, ∑ b, v x b = ∑ b, v (fun k => y (m.succAbove k)) b := fun x => total_same h1 _ _
    by_cases hM : ∑ b, v (fun k => y (m.succAbove k)) b = 0
    · have h4 : v = 0 := by
        funext x b
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => h2 x b).mp ((h3 x).trans hM) b
          (Finset.mem_univ b)
      rw [h4]
      exact Submodule.zero_mem _
    · have h4 := two_among_made h0 (.heard m (y m) (a m) _ hM hw h3) hij'
        (fun k => y (m.succAbove k)) fun k => a (m.succAbove k)
      have h5 : theTwoAt v i j (fun k => y (m.succAbove k)) (fun k => a (m.succAbove k)) =
          (∑ b, v (fun k => y (m.succAbove k)) b) • theTwoAt
            (fun x b => v x b / ∑ b, v (fun k => y (m.succAbove k)) b) i j
              (fun k => y (m.succAbove k)) fun k => a (m.succAbove k) := by
        funext p b q d
        simp only [theTwoAt, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_cancel₀ _ hM]
      rw [h5]
      exact Submodule.smul_mem _ _ h4

end Three.LeftOut

open Three.LeftOut

variable {Q : Type*} {W : Beginning Q}

/-- **Two steps are the trade, whatever else there is.** Let the first demand be met, for a finite
list of questions. Then the second demand is met if and only if in each group that can come about,
for any two different things in it, two steps of the two are their trade, and the others stay as
they are. -/
theorem second_demand_among_others [Finite Q] (h0 : AsksOfAny W 0) : AsksOfAny W 1 ↔
    ∀ (n : ℕ) (w : Row Q n) (i j : Fin n), i ≠ j → CanComeAbout W n w →
      stepAmong W.step i j (stepAmong W.step i j w) = tradedAt i j w := by
  constructor
  · intro h1 n w i j hij hw
    refine eq_of_theTwoAt (i := i) (j := j) fun y a => ?_
    rw [theTwoAt_stepped W.step hij, theTwoAt_stepped W.step hij, theTwoAt_traded hij]
    exact twice_on_made h1 (two_among_made h0 hw hij y a)
  · intro h
    refine (second_demand_for_all_pairs h0).mpr fun s hs => ?_
    obtain hQ | ⟨⟨q⟩⟩ := isEmpty_or_nonempty Q
    · exact funext fun p => hQ.elim p
    have h1 := congrArg (fun v => theTwoAt v 0 1 (fun _ => q) fun _ => true)
      (h 2 _ 0 1 zero_ne_one hs)
    rwa [theTwoAt_stepped _ zero_ne_one, theTwoAt_stepped _ zero_ne_one,
      theTwoAt_traded zero_ne_one, theTwoAt_two] at h1

/-- **Nothing to trade, nothing happens, whatever else there is.** Let the first demand be met, for
a finite list of questions. Then the third demand is met if and only if in each group that can come
about, for any two different things in it: if the trade of the two leaves the group as it is, so
does a step of the two. (The second demand is not needed.) -/
theorem third_demand_among_others [Finite Q] (h0 : AsksOfAny W 0) : AsksOfAny W 2 ↔
    ∀ (n : ℕ) (w : Row Q n) (i j : Fin n), i ≠ j → CanComeAbout W n w → tradedAt i j w = w →
      stepAmong W.step i j w = w := by
  constructor
  · intro h2 n w i j hij hw ht
    refine eq_of_theTwoAt (i := i) (j := j) fun y a => ?_
    rw [theTwoAt_stepped W.step hij]
    have h3 := leaves_with_trade h2 (two_among_made h0 hw hij y a)
    rw [← theTwoAt_traded hij, ht, ← two_smul ℝ, map_smul] at h3
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) h3
  · intro h
    refine (third_demand_for_all_pairs h0).mpr fun s hs ht => ?_
    obtain hQ | ⟨⟨q⟩⟩ := isEmpty_or_nonempty Q
    · exact funext fun p => hQ.elim p
    have h1 : tradedAt 0 1 (rowOfTwo s) = rowOfTwo s := by
      refine eq_of_theTwoAt (i := 0) (j := 1) fun y a => ?_
      rw [theTwoAt_traded zero_ne_one, theTwoAt_two, ht]
    have h2 := congrArg (fun v => theTwoAt v 0 1 (fun _ => q) fun _ => true)
      (h 2 _ 0 1 zero_ne_one hs h1)
    rwa [theTwoAt_stepped _ zero_ne_one, theTwoAt_two] at h2

end HalfATrade
