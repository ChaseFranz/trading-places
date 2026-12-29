import TradingPlaces.Proof.FourDemandsGatheredStep

/-!
# Four demands are enough: what the demands say of a step (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

`SteadyAtFirst K` holds the little that is used here of the first demand (*by chance, whatever
happens*): in each way of one thing the chances of yes and of no add up to one, and after *one*
step of two that were each on their own, how likely an answer of the one is does not hang on what
the other is asked, both ways round.

What is proved here, in plain words, for a finite list of questions, one at least:

* `steady_at_first`: the first demand says at least as much as `SteadyAtFirst`.
* `twice_on_pairs`, `either_way_on_pairs`, `alike_on_ways`: what the demands 2 and 3 say of two
  that are each on their own holds for each steady pair: two steps are the trade, a step leaves as
  it is what a trade leaves as it is, and two that are alike are left as they are.
* `keeps_sums`: a step keeps sums. That the four chances have the same sum after a step as before
  need not be asked for. It follows, because four steps bring back what was there.
* `steady_of_steps`: so in each row that comes of steps, for any number of things, the chances add
  up to one, and how likely the answers of the others are does not hang on what the one is asked.
-/

namespace HalfATrade

open AnyNumber

variable {Q : Type*}

namespace Gather

/-! ## Rows of one and of two that come of steps -/

theorem allApart_one (x : Way Q) : allApart (fun _ : Fin 1 => x) = rowOfOne x := by
  funext y a
  simp [allApart, rowOfOne]

theorem allApart_two (x y : Way Q) : allApart ![x, y] = rowOfTwo (onTheirOwn x y) := by
  funext p a
  simp [allApart, rowOfTwo, onTheirOwn, Fin.prod_univ_two]

theorem theTwoAt_two (s : Both Q) (y : Fin 2 → Q) (a : Fin 2 → Bool) :
    theTwoAt (rowOfTwo s) 0 1 y a = s := by
  funext p b q d
  simp [theTwoAt, rowOfTwo]

/-- A step of the two in a row of two is the step of the two. -/
theorem stepAmong_two (T : Both Q →ₗ[ℝ] Both Q) (s : Both Q) :
    stepAmong T 0 1 (rowOfTwo s) = rowOfTwo (T s) := by
  funext y a
  simp only [stepAmong, theTwoAt_two]
  rfl

end Gather

/-! ## What is used of the first demand -/

/-- **Steady at first.** In each way of one thing the chances of yes and of no add up to one for
each question. And after one step of two that were each on their own, how likely an answer of the
one is does not hang on what the other is asked, both ways round. -/
structure SteadyAtFirst (K : KindOfThing Q) : Prop where
  one : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1
  two : ∀ x ∈ K.ways, ∀ y ∈ K.ways, K.step (onTheirOwn x y) ∈ steadyPairs Q

namespace Gather

/-- By the first demand each way of one thing has chances. -/
theorem way_has_chances {K : KindOfThing Q} (d0 : Asks K 0) {x : Way Q} (hx : x ∈ K.ways) :
    ChancesOfOne x := by
  have h := d0 1 _ (ComesOfSteps.apart (fun _ => x) fun _ => hx)
  rw [allApart_one] at h
  exact chances_one_of_row h

/-- By the first demand two things that were each on their own have chances after a step. -/
theorem stepped_has_chances {K : KindOfThing Q} (d0 : Asks K 0) {x y : Way Q} (hx : x ∈ K.ways)
    (hy : y ∈ K.ways) : ChancesOfTwo (K.step (onTheirOwn x y)) := by
  have h1 : ComesOfSteps K (allApart ![x, y]) := ComesOfSteps.apart _ fun i => by
    fin_cases i
    · exact hx
    · exact hy
  have h := d0 2 _ (ComesOfSteps.step 0 1 (by decide) h1)
  rw [allApart_two, stepAmong_two] at h
  exact chances_two_of_row h

/-- The first demand says at least as much as `SteadyAtFirst`. -/
theorem steady_at_first {K : KindOfThing Q} (d0 : Asks K 0) : SteadyAtFirst K where
  one _ hx := (way_has_chances d0 hx).add_up
  two _ hx _ hy :=
    ⟨(stepped_has_chances d0 hx hy).one_by_itself, (stepped_has_chances d0 hx hy).other_by_itself⟩

/-! ## From two that are each on their own to all steady pairs -/

section Span

variable [Fintype Q] [Nonempty Q] {K : KindOfThing Q}

/-- The ways of one thing make up all steady sums, if in each way the chances add up to one and if
each question asks for something of its own. -/
theorem ways_enough (h : SteadyAtFirst K) (d1 : Asks K 1) :
    steadySums Q ≤ Submodule.span ℝ K.ways :=
  ways_span h.one d1

/-- Two things that are each on their own make up all steady pairs, under the same conditions. -/
theorem pairs_enough (h : SteadyAtFirst K) (d1 : Asks K 1) : steadyPairs Q ≤
    Submodule.span ℝ {s | ∃ x ∈ K.ways, ∃ y ∈ K.ways, onTheirOwn x y = s} := by
  obtain ⟨r⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, -⟩ := d1 r
  have : Nonempty Q := ⟨r⟩
  exact pairs_span (ways_enough h d1) (h.one x hx)

omit [Fintype Q] [Nonempty Q] in
/-- A way of one thing has steady sums. -/
theorem way_steady (h : SteadyAtFirst K) {x : Way Q} (hx : x ∈ K.ways) :
    x ∈ steadySums Q := fun p q => by
  rw [h.one x hx, h.one x hx]

/-- A step leads from steady pairs to steady pairs. Conditions: `SteadyAtFirst`, and that each
question asks for something of its own. -/
theorem steady_step (h : SteadyAtFirst K) (d1 : Asks K 1) :
    ∀ s ∈ steadyPairs Q, K.step s ∈ steadyPairs Q := by
  have h1 : Submodule.span ℝ {s | ∃ x ∈ K.ways, ∃ y ∈ K.ways, onTheirOwn x y = s} ≤
      (steadyPairs Q).comap K.step := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact h.two x hx y hy
  exact fun s hs => h1 (pairs_enough h d1 hs)

/-- **Two steps are the trade** for each steady pair, if they are the trade for two that are each on
their own. Conditions: `SteadyAtFirst` and the demands 1 and 2. -/
theorem twice_on_pairs (h : SteadyAtFirst K) (d1 : Asks K 1) (d2 : Asks K 2) :
    ∀ s ∈ steadyPairs Q, K.step (K.step s) = trade s :=
  agree_on_pairs (pairs_enough h d1) (f := K.step ∘ₗ K.step) (g := tradeMap Q) fun x hx y hy => by
    rw [tradeMap_apply, trade_own]
    exact d2 x hx y hy

/-- **Nothing to trade, nothing happens** for each steady pair together with its trade, if this is
so for two that are each on their own. Conditions: `SteadyAtFirst` and the demands 1 and 3. -/
theorem either_way_on_pairs (h : SteadyAtFirst K) (d1 : Asks K 1) (d3 : Asks K 3) :
    ∀ s ∈ steadyPairs Q, K.step (s + trade s) = s + trade s :=
  agree_on_pairs (pairs_enough h d1) (f := K.step ∘ₗ (LinearMap.id + tradeMap Q))
    (g := LinearMap.id + tradeMap Q) fun x hx y hy => by
    have h1 := d3 x hx y hy
    have h2 : onTheirOwn x y + trade (onTheirOwn x y) = (2 : ℝ) • eitherWay x y := by
      rw [trade_own]
      funext p a q b
      simp only [eitherWay, toss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, tradeMap_apply]
    rw [h2, map_smul, h1]

/-- **Two that are alike are left as they are,** for each list with steady sums. Conditions:
`SteadyAtFirst` and the demands 1 and 3. -/
theorem alike_on_ways (h : SteadyAtFirst K) (d1 : Asks K 1) (d3 : Asks K 3) {z : Way Q}
    (hz : z ∈ steadySums Q) : K.step (onTheirOwn z z) = onTheirOwn z z := by
  have h1 := either_way_on_pairs h d1 d3 _ (own_mem hz hz)
  rw [trade_own, ← two_smul ℝ, map_smul] at h1
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h1

/-- **A step keeps sums.** Conditions: `SteadyAtFirst` and the demands 1, 2 and 3. That the four
chances have the same sum after a step is not asked for. It follows: what a trade leaves as it is,
a step leaves as it is, and four steps bring back what was there. -/
theorem keeps_sums (h : SteadyAtFirst K) (d1 : Asks K 1) (d2 : Asks K 2) (d3 : Asks K 3) :
    KeepsSums K.step where
  steady := steady_step h d1
  four := by
    intro s hs p q
    have hs1 := steady_step h d1 s hs
    have e1 := twice_on_pairs h d1 d2 s hs
    have e2 := twice_on_pairs h d1 d2 _ hs1
    have e3 := twice_on_pairs h d1 d2 _ (trade_mem hs)
    have e4 := either_way_on_pairs h d1 d3 _ hs1
    rw [← e2, map_add, e1, e3] at e4
    have e5 := congrArg (fourTogether p q) e4
    rw [e1] at e2
    rw [e2] at e5
    simp only [map_add, fourTogether_trade] at e5
    have e6 := fourTogether_steady hs q p p q
    have e7 := fourTogether_steady hs1 q p p q
    have e8 : fourTogether p q (trade (trade s)) = fourTogether p q s := rfl
    linarith

end Span

/-! ## All rows that come of steps -/

/-- Things that are each on their own: how likely the answers of the others are does not hang on
what the one is asked, if each of the ways has steady sums. -/
theorem others_allApart {n : ℕ} {x : Fin n → Way Q} (hx : ∀ i, x i ∈ steadySums Q) :
    OthersByThemselves (allApart x) := by
  intro i y a q
  have h1 : ∀ (y' : Fin n → Q) (b : Bool), allApart x y' (Function.update a i b) =
      x i (y' i) b * ∏ j ∈ Finset.univ.erase i, x j (y' j) (a j) := by
    intro y' b
    rw [allApart, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : ∏ j ∈ Finset.univ.erase i, x j (Function.update y i q j) (a j) =
      ∏ j ∈ Finset.univ.erase i, x j (y j) (a j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [h1, h2, Function.update_self, ← Finset.sum_mul, Fintype.sum_bool]
  rw [hx i q (y i)]

/-- Things that are each on their own: the chances add up to one, if they do for each of them. -/
theorem total_allApart {n : ℕ} {x : Fin n → Way Q} (hx : ∀ i q, x i q true + x i q false = 1)
    (y : Fin n → Q) : ∑ a, allApart x y a = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    fun i b => x i (y i) b
  rw [Fintype.piFinset_univ] at h
  simp only [allApart]
  rw [← h]
  exact Finset.prod_eq_one fun i _ => by rw [Fintype.sum_bool, hx]

/-- **What comes of steps is steady,** for any number of things: how likely the answers of the
others are does not hang on what the one is asked, and the chances add up to one. Conditions: the
step keeps sums, and in each way of one thing the chances add up to one. -/
theorem steady_of_steps {K : KindOfThing Q} (hK : KeepsSums K.step)
    (h1 : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1) {n : ℕ} {w : Row Q n}
    (hw : ComesOfSteps K w) : OthersByThemselves w ∧ ∀ y, ∑ a, w y a = 1 := by
  induction hw with
  | apart x hx =>
    exact ⟨others_allApart fun i p q => by rw [h1 _ (hx i), h1 _ (hx i)],
      total_allApart fun i => h1 _ (hx i)⟩
  | step i j hij _ ih =>
    exact ⟨others_stepAmong hK.steady ih.1 hij, fun y => by rw [total_stepAmong hK ih.1 hij, ih.2]⟩

end Gather

end HalfATrade
