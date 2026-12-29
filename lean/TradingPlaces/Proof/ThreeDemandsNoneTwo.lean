import TradingPlaces.Proof.ThreeDemandsNoneEach

/-!
# Three demands: groups of two are enough, if there are always more things to be had (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

By `ThreeDemandsNoneNumber.lean` no fixed number of things *in all* is enough for the first demand.
Here it is shown that it is not large groups that are needed. It is enough to look at one thing and
at two things together, if they can be made from others that were together two by two before, again
and again.

**What is said and proved here.**

* `InGroupsUpTo W k n w`: the group of `n` things can come to be in the way `w`, and on the way
  there is never a group of more than `k` things. How many things are used in all is not counted.
  (Two groups that are made apart from each other are two groups, also if both have to be there at
  the same time.)
* `groups_of_two_are_enough`: let there be single things only at the beginning. Let all answers come
  by chance in all that can come about in groups of no more than two. For the single things that can
  come about so, let two steps be the trade, let a step leave alone a toss that has settled which is
  which, and let each question ask for something of its own. Then the things are quantum things, a
  step is half the trade, and all three demands are met for any number of things.
* `below_nought_in_groups_of_two`: for each number `m` there is a beginning with four questions that
  meets the second and the third demand and goes well with up to `m` things in all, but in which a
  number falls below nought already in groups of no more than two.

**The way, in plain words.** What can come about in groups of no more than two is a world of one
thing and of two in the sense of part 1, and it meets the first eight demands there. So by
the theorem of part 2 the ways of one thing are quantum ways, and a step is half the trade.
And all that comes about with quantum things by half trades is quantum, for any number of them.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels

variable {Q : Type*}

/-- **What can come about if there is never a group of more than `k` things.** This is as in
`CanComeAbout`, but a group that is there from the beginning counts only if it holds no more than
`k` things, and two groups are put side by side only if they hold no more than `k` things together.
How many things are used in all is not counted. -/
inductive InGroupsUpTo (W : Beginning Q) (k : ℕ) : (n : ℕ) → Row Q n → Prop
  | there {n : ℕ} {w : Row Q n} (h : w ∈ W.groups n) (hk : n ≤ k) : InGroupsUpTo W k n w
  | beside {n m : ℕ} {w : Row Q n} {v : Row Q m} (hw : InGroupsUpTo W k n w)
      (hv : InGroupsUpTo W k m v) (hk : n + m ≤ k) : InGroupsUpTo W k (n + m) (sideBySideRows w v)
  | step {n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : InGroupsUpTo W k n w) :
      InGroupsUpTo W k n (stepAmong W.step i j w)
  | toss {n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : InGroupsUpTo W k n w)
      (hv : InGroupsUpTo W k n v) : InGroupsUpTo W k n (tossRow c w v)
  | heard {n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : InGroupsUpTo W k (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      InGroupsUpTo W k n fun x a => andTheOneAt i w q b x a / m

namespace Three.LeftOut

/-- What can come about in groups up to a size can come about. -/
theorem comes_of_groups {W : Beginning Q} {k n : ℕ} {w : Row Q n} (h : InGroupsUpTo W k n w) :
    CanComeAbout W n w := by
  induction h with
  | there h _ => exact .there h
  | beside _ _ _ ih1 ih2 => exact .beside ih1 ih2
  | step i j hij _ ih => exact .step i j hij ih
  | toss c h0 h1 _ _ ih1 ih2 => exact .toss c h0 h1 ih1 ih2
  | heard i q b m hm _ hs ih => exact .heard i q b m hm ih hs

/-- The single things that can come about in groups of no more than two, as a kind of thing, with
the step that is given. -/
def oneInTwos (W : Beginning Q) : KindOfThing Q where
  ways := {x | InGroupsUpTo W 2 1 (rowOfOne x)}
  step := W.step

/-- One thing and two together, as they can come about in groups of no more than two: a world in the
sense of part 1. -/
def worldOfTwos (W : Beginning Q) : World Q where
  one := (oneInTwos W).ways
  two := {s | InGroupsUpTo W 2 2 (rowOfTwo s)}
  step := W.step

variable {W : Beginning Q}

theorem own_in_twos {x y : Way Q} (hx : x ∈ (oneInTwos W).ways) (hy : y ∈ (oneInTwos W).ways) :
    InGroupsUpTo W 2 2 (rowOfTwo (onTheirOwn x y)) :=
  InGroupsUpTo.beside hx hy le_rfl

theorem step_in_twos {s : Both Q} (hs : InGroupsUpTo W 2 2 (rowOfTwo s)) :
    InGroupsUpTo W 2 2 (rowOfTwo (W.step s)) := by
  rw [← Gather.stepAmong_two]
  exact .step 0 1 (by decide) hs

/-- By chance in groups of no more than two: then the ways of one thing and one step of two of them
are steady. -/
theorem steady_in_twos (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo W 2 n w → ChancesOfRow w) :
    SteadyAtFirst (oneInTwos W) where
  one _ hx := (chances_one_of_row (h0 1 _ hx)).add_up
  two _ hx _ hy := steady_of_row (h0 2 _ (step_in_twos (own_in_twos hx hy))).others_by_themselves

/-- **The world of one and two meets the first eight demands of part 1.** Conditions: a
finite list of questions, one at least; all that can come about in groups of no more than two
answers by chance; and for the single things that can come about so, each question asks for
something of its own, two steps are the trade, and a step leaves alone a toss that has settled which
is which. -/
theorem world_of_twos [Fintype Q] [Nonempty Q]
    (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo W 2 n w → ChancesOfRow w)
    (d1 : Asks (oneInTwos W) 1) (d2 : Asks (oneInTwos W) 2) (d3 : Asks (oneInTwos W) 3) :
    ∀ i, i ≠ 8 → Demand (worldOfTwos W) i := by
  have he := steady_in_twos h0
  have hs : ∀ s, InGroupsUpTo W 2 2 (rowOfTwo s) → s ∈ steadyPairs Q := fun s hs =>
    steady_of_row (h0 2 _ hs).others_by_themselves
  intro i hi
  fin_cases i
  · exact ⟨fun x hx => chances_one_of_row (h0 1 _ hx), fun s hs => chances_two_of_row (h0 2 _ hs)⟩
  · refine ⟨fun x hx y hy c hc hc' => InGroupsUpTo.toss c hc hc' hx hy, fun s hs t ht c hc hc' =>
      ⟨InGroupsUpTo.toss c hc hc' hs ht, ?_⟩⟩
    have e : ∀ s t : Both Q, toss c s t = c • s + (1 - c) • t := fun _ _ => rfl
    rw [e, e]
    exact (W.step.map_add _ _).trans (by rw [map_smul, map_smul]; rfl)
  · exact d1
  · exact fun x hx y hy => own_in_twos hx hy
  · intro s hs' q b hne
    have hc := chances_two_of_row (h0 2 _ hs')
    have e : ∀ (x : Fin 1 → Q) (a : Fin 1 → Bool), andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a =
        s (x 0) (a 0) q b := by
      intro x a
      simp only [andTheOneAt, rowOfTwo, Fin.insertNth_last']
      rfl
    have h3 := InGroupsUpTo.heard (n := 1) (Fin.last 1) q b (otherSays s q b) hne hs' (by
      intro x
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
      simp only [e, Fintype.sum_bool]
      exact hc.other_by_itself q b (x 0) q)
    have e1 : (fun x a => andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a / otherSays s q b) =
        rowOfOne (onceHeard s q b) := by
      funext x a
      rw [e]
      rfl
    rw [e1] at h3
    exact h3
  · exact fun s hs' => step_in_twos hs'
  · exact fun s hs' => twice_on_pairs he d1 d2 s (hs s hs')
  · exact fun x hx => alike_on_ways he d1 d3 (way_steady he hx)
  · exact absurd rfl hi

end Three.LeftOut

open Three.LeftOut

/-- **Groups of two are enough.** Let there be single things only at the beginning, those of the
kind `K`, with a finite list of questions, one at least. Of all that can come about look only at
what comes about without there ever being a group of more than two things, however many things are
used in all. Let all answers come by chance there. And for the single things that can come about so
let each question ask for something of its own (two of them differ in this question alone), let two
steps be the trade for any two that are each on their own, and let a step leave alone a toss that
has settled which is which. Then for some number `N` of levels, two or more, and some full list of
questions the things are quantum things and a step is half the trade. And all three demands are met,
whatever number of things there is in a group. (This rests on the theorem of part 2.) -/
theorem groups_of_two_are_enough {Q : Type} [Fintype Q] [Nonempty Q] (K : KindOfThing Q)
    (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo (singles K) 2 n w → ChancesOfRow w)
    (h1 : ∀ q, ∃ v w, InGroupsUpTo (singles K) 2 1 v ∧ InGroupsUpTo (singles K) 2 1 w ∧
      byItself v q ≠ byItself w q ∧ ∀ p, p ≠ q → byItself v p = byItself w p)
    (h2 : ∀ v w, InGroupsUpTo (singles K) 2 1 v → InGroupsUpTo (singles K) 2 1 w →
      K.step (K.step (onTheirOwn (byItself v) (byItself w))) = onTheirOwn (byItself w) (byItself v))
    (h3 : ∀ v w, InGroupsUpTo (singles K) 2 1 v → InGroupsUpTo (singles K) 2 1 w →
      K.step (eitherWay (byItself v) (byItself w)) = eitherWay (byItself v) (byItself w)) :
    (∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K) ∧
      ∀ i, AsksOfAny (singles K) i := by
  have d1 : Asks (oneInTwos (singles K)) 1 := by
    intro q
    obtain ⟨v, w, hv, hw, h⟩ := h1 q
    rw [← rowOfOne_byItself v] at hv
    rw [← rowOfOne_byItself w] at hw
    exact ⟨_, hv, _, hw, h⟩
  have d2 : Asks (oneInTwos (singles K)) 2 := fun x hx y hy => h2 _ _ hx hy
  have d3 : Asks (oneInTwos (singles K)) 3 := fun x hx y hy => h3 _ _ hx hy
  obtain ⟨N, hN, -, E, hE, h4, h5⟩ :=
    no_others Q (worldOfTwos (singles K)) (world_of_twos h0 d1 d2 d3)
  have hstep : ∀ R : PairMat N, R.IsHermitian →
      K.step (table E R) = table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) :=
    half_trade_on_all hE (K := oneInTwos (singles K)) (steady_in_twos h0) d1
      fun x hx y hy => h5 _ (own_in_twos hx hy)
  have hh : HalfTradedAs E K := by
    refine ⟨fun x hx => ?_, hstep⟩
    have h6 : x ∈ (worldOfTwos (singles K)).one :=
      InGroupsUpTo.there (W := singles K) (n := 1) (w := rowOfOne x) hx (by norm_num)
    exact h4.subset (subset_closure h6)
  refine ⟨⟨N, hN, E, hE, hh⟩, fun i => ?_⟩
  have hc : ∀ (n : ℕ) (w : Row Q n), CanComeAbout (singles K) n w → w ∈ quantumRows E n :=
    fun n w hw => quantum_of_what_comes_about hE hh (comes_about_of_singles
      (fun m v hv => (chances_of_what_comes_about hE hh hv).add_up) hw)
  have hq : HalfTradedAs E ⟨quantumWays E, K.step⟩ := ⟨subset_rfl, hstep⟩
  have h1 : ∀ v, CanComeAbout (singles K) 1 v → byItself v ∈ quantumWays E := by
    intro v hv
    obtain ⟨R, hR, rfl⟩ := hc 1 v hv
    rw [← table_toOne, byItself_rowOfOne]
    exact ⟨_, toOne_density.mpr hR, rfl⟩
  fin_cases i
  · intro n w hw
    obtain ⟨R, hR, rfl⟩ := hc n w hw
    exact chances_of_row hE hR
  · exact fun v w hv hw => demand_two_of_quantum hE hq _ (h1 v hv) _ (h1 w hw)
  · exact fun v w hv hw => demand_three_of_quantum hE hq _ (h1 v hv) _ (h1 w hw)

/-- **Large groups are not needed to see it.** For each number `m` there is a beginning with four
questions that meets the second and the third demand, for which all answers come by chance in
whatever can come about with no more than `m` things in all. But something can come about, without
there ever being a group of more than two things, in which a number is below nought. (This rests on
the theorem of part 2.) -/
theorem below_nought_in_groups_of_two (m : ℕ) : ∃ W : Beginning (Fin 4),
    (∀ j, j ≠ 0 → AsksOfAny W j) ∧
      (∀ (n : ℕ) (w : Row (Fin 4) n), WithNoMoreThan W m n w → ChancesOfRow w) ∧
        ∃ (n : ℕ) (w : Row (Fin 4) n), InGroupsUpTo W 2 n w ∧ ∃ y a, w y a < 0 := by
  obtain ⟨δ, hδ, hc⟩ := well_if_little m
  have hs : ∀ {n : ℕ} {w : Row (Fin 4) n}, CanComeAbout (singles (leanLittle δ)) n w → Steady w :=
    fun h => little_all_steady hδ h
  refine ⟨singles (leanLittle δ), (little_meets hδ).1, fun n w hw => ?_, ?_⟩
  · have h1 := hs (count_iff.mpr ⟨m, hw⟩)
    exact ⟨not_below_with (fun k hk v hv => (hc k (by omega) v hv).not_below) hw, h1.2, h1.1⟩
  · by_contra h
    push Not at h
    have h0 : ∀ (n : ℕ) (w : Row (Fin 4) n), InGroupsUpTo (singles (leanLittle δ)) 2 n w →
        ChancesOfRow w := fun n w hw =>
      ⟨h n w hw, (hs (comes_of_groups hw)).2, (hs (comes_of_groups hw)).1⟩
    have h1 : ∀ x ∈ (leanLittle δ).ways, InGroupsUpTo (singles (leanLittle δ)) 2 1 (rowOfOne x) :=
      fun x hx => .there (W := singles (leanLittle δ)) (n := 1) hx (by norm_num)
    have h2 := (little_meets hδ).1
    obtain ⟨⟨N, -, E, hE, -⟩, -⟩ := groups_of_two_are_enough (leanLittle δ) h0
      (fun q => by
        obtain ⟨x, hx, y, hy, h3⟩ := little_questions hδ q
        exact ⟨rowOfOne x, rowOfOne y, h1 x hx, h1 y hy, h3⟩)
      (fun v w hv hw => h2 1 (by decide) v w (comes_of_groups hv) (comes_of_groups hw))
      fun v w hv hw => h2 2 (by decide) v w (comes_of_groups hv) (comes_of_groups hw)
    exact four_never_full N E hE

end HalfATrade
