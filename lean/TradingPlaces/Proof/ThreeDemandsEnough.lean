import TradingPlaces.Proof.ThreeDemandsEnoughMatrices
import TradingPlaces.Proof.AnyNumberTableMore

/-!
# Any two things can trade places in two equal steps, whatever else there is: three demands are
enough (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The words are in `ThreeDemandsWords.lean` and were saved before any proof was begun. This is step 11
(f) and (g) of the argument by hand (a note that is not here).

What is proved here, in plain words:

* `three_are_enough_of` (`ThreeAreEnough`): for a finite list of questions, if the three demands are
  met and a thing can be in more than one way, then there are a number `N`, two or more, and a list
  of questions for quantum things with `N` levels that tells all, such that a step is half the
  trade, and for each `n` what can come about for `n` things comes as near as one likes to each way
  of `n` such quantum things, and to no other. **This takes claim O of part 4
  (`TheListIsEnough`) as given.**
* `three_are_enough_for_one`: the same for *one* thing. This does not need claim O. It rests on the
  theorem of part 2 (`no_others`).

The way: leave out the questions that are told by the others. Read with the short list that is left,
all that comes about meets the eight demands. So there are matrices for the short list. The matrix
of any other question is the same sum of these as its chance of yes is of theirs. It is not below
nought, for no chance of what comes about is, nor of what it comes near to.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels
open scoped ComplexOrder

namespace Three

variable {Q : Type*} {W : Beginning Q} {S : Finset Q} {k : Q → Bool → S → Bool → ℝ} {N n : ℕ}
  {E : S → Matrix (Fin N) (Fin N) ℂ}

/-! ## Reading and its way back are continuous -/

theorem continuous_readBy {P : Type*} (ι : P → Q) :
    Continuous (readBy ι : Row Q n → Row P n) := by
  refine continuous_pi fun y => continuous_pi fun a => ?_
  exact (continuous_apply a).comp (continuous_apply fun i => ι (y i))

theorem continuous_spread (k : Q → Bool → S → Bool → ℝ) :
    Continuous (spread k : Row S n → Row Q n) := by
  refine continuous_pi fun y => continuous_pi fun a => ?_
  refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun c _ => ?_
  exact continuous_const.mul ((continuous_apply c).comp (continuous_apply z))

theorem continuous_spreadWay (k : Q → Bool → S → Bool → ℝ) (q : Q) (b : Bool) :
    Continuous fun x : Way S => spreadWay k x q b := by
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun c _ => ?_
  exact continuous_const.mul ((continuous_apply c).comp (continuous_apply p))

/-! ## From the short list back to all questions -/

/-- **What comes about, with all questions.** Conditions: whatever comes about has chances, `S` is a
short list, the sums keep the sum of yes and no, and what comes about for `n` things, read with the
short list, comes as near as one likes to the ways of `n` quantum things and to no other. Then this
holds with all questions, too. -/
theorem closure_longList (d0 : AsksOfAny W 0) (hk : ShortList W S k) (h1 : KeepsOne S k)
    (h : closure ((readWorld W S k).rows n) = quantumRows E n) :
    closure {w : Row Q n | CanComeAbout W n w} = quantumRows (longList k E) n := by
  have : Nonempty S := hk.nonempty.to_subtype
  have hback : ∀ w ∈ {w : Row Q n | CanComeAbout W n w}, spread k (readBy Subtype.val w) = w :=
    fun w hw => spread_read hk.told (sliced_of_comes_about d0 hw)
  have hsub : {w : Row Q n | CanComeAbout W n w} ⊆
      {w : Row Q n | spread k (readBy (Subtype.val : S → Q) w) = w} := hback
  have hclosed : IsClosed {w : Row Q n | spread k (readBy (Subtype.val : S → Q) w) = w} :=
    isClosed_eq ((continuous_spread k).comp (continuous_readBy _)) continuous_id
  apply Set.Subset.antisymm
  · intro w hw
    have h2 : spread k (readBy (Subtype.val : S → Q) w) = w := closure_minimal hsub hclosed hw
    have h3 : readBy (Subtype.val : S → Q) w ∈ closure ((readWorld W S k).rows n) :=
      image_closure_subset_closure_image (continuous_readBy _) ⟨w, hw, rfl⟩
    rw [h] at h3
    obtain ⟨R, hR, h4⟩ := h3
    exact ⟨R, hR, by rw [table_longList h1, h4, h2]⟩
  · rintro _ ⟨R, hR, rfl⟩
    have h2 : tableOfRow E R ∈ closure ((readWorld W S k).rows n) := by
      rw [h]
      exact ⟨R, hR, rfl⟩
    have h3 := image_closure_subset_closure_image (continuous_spread k) ⟨_, h2, rfl⟩
    rw [table_longList h1]
    refine closure_mono ?_ h3
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hback w hw]
    exact hw

/-- **The list of all questions tells all.** Conditions: whatever comes about has chances, `S` is a
short list with a full list of matrices, the sums keep the sum of yes and no, and the ways of one
thing that come about, read with the short list, come as near as one likes to each way of a quantum
thing. -/
theorem tellsAll_longList (d0 : AsksOfAny W 0) (hk : ShortList W S k) (h1 : KeepsOne S k)
    (hE : FullList E) (h : quantumWays E ⊆ closure (readWorld W S k).one) :
    TellsAll (longList k E) := by
  have : Nonempty S := hk.nonempty.to_subtype
  constructor
  · intro q b
    refine posSemidef_of_density ?_ fun r hr => ?_
    · rw [answer_longList h1, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_smul, (answer_isHermitian hE p c).eq, star_trivial]
    · have h2 : chances E r ∈ closure (readWorld W S k).one := h ⟨r, hr, rfl⟩
      have h3 : closure (readWorld W S k).one ⊆ {x : Way S | 0 ≤ spreadWay k x q b} := by
        refine closure_minimal ?_ (isClosed_le continuous_const (continuous_spreadWay k q b))
        intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
        change 0 ≤ spreadWay k (readWay _ v) q b
        rw [hk.told v (Submodule.subset_span hv)]
        exact (chances_oneWays d0 hv).not_below q b
      have h4 : 0 ≤ spreadWay k (chances E r) q b := h3 h2
      rw [← chances_longList h1] at h4
      exact h4
  · refine hE.enough.trans (Submodule.span_mono ?_)
    rintro _ ⟨_ | p, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some p.1, longList_short h1 E p⟩

/-- **A step is half the trade, with all questions.** Conditions: the three demands are met, `S` is
a short list, and a step read with the short list is half the trade on the tables of all Hermitian
matrices. -/
theorem half_longList (d : ∀ i, AsksOfAny W i) (hk : ShortList W S k)
    (h : ∀ R : PairMat N, R.IsHermitian → stepBy (Subtype.val : S → Q) k W.step (table E R) =
      table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ)) :
    StepIsHalfTheTrade (longList k E) W.step := by
  have : Nonempty S := hk.nonempty.to_subtype
  have h1 := keepsOne_of_short d hk
  obtain ⟨hsteady, h2, -, -⟩ := shortKind_asks d hk
  have h3 : ∀ s ∈ steadyPairs S, W.step (spreadPair k s) =
      spreadPair k (stepBy (Subtype.val : S → Q) k W.step s) := by
    refine agree_on_pairs (pairs_enough hsteady h2) (f := W.step ∘ₗ spreadPair k)
      (g := spreadPair k ∘ₗ stepBy (Subtype.val : S → Q) k W.step) fun x hx y hy => ?_
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_read_one.mp hy
    have h4 := own_can_come hv hw
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← readPair_own, read_step (d 0) hk h4,
      spreadPair_read hk.told (sliced_of_comes_about (d 0) h4),
      spreadPair_read hk.told (sliced_of_comes_about (d 0) (step_can_come h4))]
  intro R hR
  rw [pair_longList h1, h3 _ (table_steady E R), h R hR, pair_longList h1]

/-- The ways of one quantum thing, as rows of one. -/
theorem closure_rows_one {P : Type*} {F : P → Matrix (Fin N) (Fin N) ℂ} (M : Many P)
    (h : closure M.one = quantumWays F) : closure (M.rows 1) = quantumRows F 1 := by
  ext w
  have h1 := mem_closure_one M fun q a => w (fun _ => q) fun _ => a
  rw [rowOfOne_back] at h1
  rw [← h1, h]
  constructor
  · rintro ⟨r, hr, h2⟩
    exact ⟨ofOne r, ofOne_density.mpr hr, by rw [table_ofOne, h2, rowOfOne_back]⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨toOne R, toOne_density.mpr hR, rowOfOne_injective (by rw [table_toOne, rowOfOne_back])⟩

end Three

open Three

/-! ## One thing -/

/-- **Three demands are enough, for one thing.** Conditions: a finite list of questions; whatever
can come about, all answers come by chance; two steps are the trade for any two things that are
each on their own, however they came to be as they are; where a toss has settled which of two such
things is in the one way and which in the other, a step changes nothing; and a thing can be in more
than one way. Then there are a number `N`, two or more, and a list of questions for quantum things
with `N` levels that tells all, such that a step is half the trade, and what can come about for one
thing comes as near as one likes to each way of one such quantum thing, and to no other. (This does
not need claim O of part 4.) -/
theorem three_are_enough_for_one : ∀ (Q : Type) [Fintype Q] (W : Beginning Q),
    (∀ i, AsksOfAny W i) → MoreThanOneWay W → ∃ N, 2 ≤ N ∧
      ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
        closure {w : Row Q 1 | CanComeAbout W 1 w} = quantumRows E 1 := by
  intro Q _ W d hm
  obtain ⟨S, k, hk⟩ := exists_shortList (d 0) hm
  have : Nonempty S := hk.nonempty.to_subtype
  have h1 := keepsOne_of_short d hk
  obtain ⟨hsteady, h2, -, -⟩ := shortKind_asks d hk
  obtain ⟨N, hN, -, E, hE, h3, h4⟩ := no_others S (oneAndTwo (readWorld W S k))
    (demands_of_asked (read_meets_the_eight d hk))
  refine ⟨N, hN, longList k E, tellsAll_longList (d 0) hk h1 hE h3.symm.subset, ?_, ?_⟩
  · refine half_longList d hk (half_trade_on_all hE hsteady h2 fun x hx y hy => ?_)
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_read_one.mp hy
    exact h4 _ (mem_read_two.mpr ⟨_, own_can_come hv hw, rfl⟩)
  · exact closure_longList (d 0) hk h1 (closure_rows_one _ h3)

/-! ## Any number of things -/

/-- **Three demands are enough, if claim O of part 4 holds.** Given is claim O
(`TheListIsEnough`): the eight demands of part 4 alone are enough. Conditions: a finite list
of questions; whatever can come about, all answers come by chance; two steps are the trade for any
two things that are each on their own, however they came to be as they are; where a toss has settled
which of two such things is in the one way and which in the other, a step changes nothing; and a
thing can be in more than one way. Then there are a number `N`, two or more, and a list of questions
for quantum things with `N` levels that tells all, such that a step is half the trade, and for each
`n` what can come about for `n` of the things comes as near as one likes to each way in which `n`
such quantum things can be together, and to no other. -/
theorem three_are_enough_of (h : TheListIsEnough) : ThreeAreEnough := by
  intro Q _ W d hm
  obtain ⟨S, k, hk⟩ := exists_shortList (d 0) hm
  have : Nonempty S := hk.nonempty.to_subtype
  have h1 := keepsOne_of_short d hk
  obtain ⟨hsteady, h2, -, -⟩ := shortKind_asks d hk
  obtain ⟨N, hN, E, hE, h3, h4⟩ := h S (readWorld W S k) (read_meets_the_eight d hk)
  have h5 : ∀ {n : ℕ} {w : Row Q n}, CanComeAbout W n w →
      readBy (Subtype.val : S → Q) w ∈ quantumRows E n := fun {n w} hw => by
    rw [← h3 n]
    exact subset_closure ⟨w, hw, rfl⟩
  have h6 : quantumWays E ⊆ closure (readWorld W S k).one := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_closure_one, h3 1]
    exact ⟨ofOne r, ofOne_density.mpr hr, table_ofOne E r⟩
  refine ⟨N, hN, longList k E, tellsAll_longList (d 0) hk h1 hE h6, ?_, fun n =>
    closure_longList (d 0) hk h1 (h3 n)⟩
  refine half_longList d hk (half_trade_on_all hE hsteady h2 fun x hx y hy => ?_)
  obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_read_one.mp hy
  have h7 := own_can_come hv hw
  obtain ⟨R, hR, h8⟩ := h5 h7
  have h9 : table E (toTwo R) = onTheirOwn (readWay Subtype.val v) (readWay Subtype.val w) :=
    rowOfTwo_injective (by rw [table_toTwo, h8]; rfl)
  have h10 := h4 _ (mem_read_two.mpr ⟨_, h7, rfl⟩)
  refine ⟨toTwo R, (toTwo_density.mpr hR).not_below.isHermitian, h9, ?_⟩
  rw [← step_table hE (toTwo_density.mpr hR), h9]
  exact h10.symm

end HalfATrade
