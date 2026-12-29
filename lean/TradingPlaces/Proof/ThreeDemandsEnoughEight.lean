import TradingPlaces.Proof.ThreeDemandsEnoughQuestions

/-!
# Three demands are enough: read with the short list, the eight demands are met (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is step 11 (b), (c) and (e) of the argument by hand (a note that is not here). Given are groups
of things at the beginning, in any ways whatever, and a step of two, and the three demands are met.
Read all that comes about with a short list of questions that tells the long one.

What is proved here, in plain words, for a finite list of questions:

* `exists_shortList`: if one thing can be in more than one way, there is such a short list, with one
  question at least, and each of its questions asks for something of its own.
* `read_meets_the_eight`: read with the short list, all that comes about meets the eight demands of
  part 4 (`Asked`).
* `shortKind_asks`: and the ways of one thing that come about, read with the short list, meet the
  demands 1, 2 and 3 of the four demands.
-/

namespace HalfATrade

open AnyNumber Gather

namespace Three

variable {Q : Type*} {W : Beginning Q}

/-! ## Two things that come about -/

/-- Two things, each on its own in a way that comes about, come about. -/
theorem own_can_come {x y : Way Q} (hx : x ∈ oneWays W) (hy : y ∈ oneWays W) :
    CanComeAbout W 2 (rowOfTwo (onTheirOwn x y)) :=
  CanComeAbout.beside hx hy

/-- A step of a way of two that comes about comes about. -/
theorem step_can_come {s : Both Q} (hs : CanComeAbout W 2 (rowOfTwo s)) :
    CanComeAbout W 2 (rowOfTwo (W.step s)) := by
  rw [← stepAmong_two]
  exact .step 0 1 (by decide) hs

/-- A toss between two ways of two that come about comes about. -/
theorem toss_can_come {s t : Both Q} (hs : CanComeAbout W 2 (rowOfTwo s))
    (ht : CanComeAbout W 2 (rowOfTwo t)) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    CanComeAbout W 2 (rowOfTwo (toss c s t)) :=
  .toss c h0 h1 hs ht

/-- What a toss has settled between two that are each on their own comes about. -/
theorem either_can_come {x y : Way Q} (hx : x ∈ oneWays W) (hy : y ∈ oneWays W) :
    CanComeAbout W 2 (rowOfTwo (eitherWay x y)) :=
  toss_can_come (own_can_come hx hy) (own_can_come hy hx) (by norm_num) (by norm_num)

/-! ## A short list -/

/-- **A short list for what comes about.** The questions in `S` tell all questions for the ways of
one thing that come about, by sums with the numbers `k`; each of them asks for something of its own;
and there is one at least. -/
structure ShortList (W : Beginning Q) (S : Finset Q) (k : Q → Bool → S → Bool → ℝ) : Prop where
  told : Told (Subtype.val : S → Q) k (waySpan W)
  own : ∀ q ∈ S, ∃ x ∈ oneWays W, ∃ y ∈ oneWays W, x q ≠ y q ∧ ∀ p ∈ S, p ≠ q → x p = y p
  nonempty : S.Nonempty

/-- **There is a short list.** Conditions: a finite list of questions, whatever comes about has
chances, and a thing can be in more than one way. -/
theorem exists_shortList [Fintype Q] (d0 : AsksOfAny W 0) (hm : MoreThanOneWay W) :
    ∃ (S : Finset Q) (k : Q → Bool → S → Bool → ℝ), ShortList W S k := by
  obtain ⟨v, w, hv, hw, hvw⟩ := hm
  obtain ⟨S, hS, hown⟩ := exists_short (waySpan W)
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := hS (byItself v - byItself w) (Submodule.sub_mem _
      (Submodule.subset_span (byItself_mem hv)) (Submodule.subset_span (byItself_mem hw)))
      (fun q => by
        have e1 := (chances_oneWays d0 (byItself_mem hv)).add_up q
        have e2 := (chances_oneWays d0 (byItself_mem hw)).add_up q
        simp only [Pi.sub_apply]
        linarith) (fun q hq => by simp [h] at hq)
    apply hvw
    rw [← row_byItself v, ← row_byItself w, sub_eq_zero.mp h1]
  obtain ⟨k, hk⟩ := exists_told (waySpan_steady d0) hS hne
  refine ⟨S, k, hk, fun q hq => ?_, hne⟩
  obtain ⟨x, hx, h0, h1, h2⟩ := hown q hq
  exact own_question d0 ⟨_, byItself_mem hv⟩ hx h0 h1 h2

/-! ## What comes about, read with the short list -/

section Read

variable {S : Finset Q} {k : Q → Bool → S → Bool → ℝ}

/-- **All that comes about, read with the short list,** with the step read with the short list. -/
def readWorld (W : Beginning Q) (S : Finset Q) (k : Q → Bool → S → Bool → ℝ) : Many S where
  rows n := readBy (Subtype.val : S → Q) '' {w : Row Q n | CanComeAbout W n w}
  step := stepBy (Subtype.val : S → Q) k W.step

/-- The ways of one thing that come about, read with the short list, as a kind of thing. -/
def shortKind (W : Beginning Q) (S : Finset Q) (k : Q → Bool → S → Bool → ℝ) : KindOfThing S where
  ways := (readWorld W S k).one
  step := stepBy (Subtype.val : S → Q) k W.step

theorem mem_read_one {x : Way S} : x ∈ (readWorld W S k).one ↔
    ∃ v ∈ oneWays W, readWay (Subtype.val : S → Q) v = x := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨byItself w, byItself_mem hw, rowOfOne_injective ?_⟩
    rw [← readBy_one, row_byItself]
    exact h
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hv, rfl⟩

theorem mem_read_two {s : Both S} : s ∈ (readWorld W S k).two ↔
    ∃ t, CanComeAbout W 2 (rowOfTwo t) ∧ readPair (Subtype.val : S → Q) t = s := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨pairOf Q w, by rw [rowOfTwo_pairOf]; exact hw, rowOfTwo_injective ?_⟩
    rw [← readBy_two, rowOfTwo_pairOf]
    exact h
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht, rfl⟩

/-- Chances read with some of the questions are chances. -/
theorem chances_read {P : Type*} (ι : P → Q) {n : ℕ} {w : Row Q n} (h : ChancesOfRow w) :
    ChancesOfRow (readBy ι w) where
  not_below y a := h.not_below _ _
  add_up y := h.add_up _
  others_by_themselves i y a p := by
    simp only [readBy_apply, read_update]
    exact h.others_by_themselves i _ a (ι p)

/-- A step, read with the short list, of a way of two that comes about. -/
theorem read_step (d0 : AsksOfAny W 0) (hk : ShortList W S k) {s : Both Q}
    (hs : CanComeAbout W 2 (rowOfTwo s)) : stepBy (Subtype.val : S → Q) k W.step
      (readPair Subtype.val s) = readPair Subtype.val (W.step s) :=
  stepBy_read hk.told W.step (sliced_of_comes_about d0 hs)

/-- **The demands 1, 2 and 3 of the four.** Conditions: the three demands are met, and `S` is a
short list. Then the ways of one thing that come about, read with the short list, meet three of the
four demands: each question asks for something of its own, two steps are the trade, and where there
is nothing to trade nothing happens. And the sums in them are steady, also after a step. -/
theorem shortKind_asks (d : ∀ i, AsksOfAny W i) (hk : ShortList W S k) :
    SteadyAtFirst (shortKind W S k) ∧ Asks (shortKind W S k) 1 ∧ Asks (shortKind W S k) 2 ∧
      Asks (shortKind W S k) 3 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx q
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
    exact (chances_oneWays (d 0) hv).add_up _
  · intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_read_one.mp hy
    have h1 := own_can_come hv hw
    have h2 := chances_read (Subtype.val : S → Q) (d 0 _ _ (step_can_come h1))
    change stepBy (Subtype.val : S → Q) k W.step (readPair Subtype.val (onTheirOwn v w)) ∈ _
    rw [read_step (d 0) hk h1]
    exact steady_of_row h2.others_by_themselves
  · rintro ⟨q, hq⟩
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hk.own q hq
    refine ⟨_, mem_read_one.mpr ⟨x, hx, rfl⟩, _, mem_read_one.mpr ⟨y, hy, rfl⟩, h1, ?_⟩
    rintro ⟨p, hp⟩ hpq
    exact h2 p hp fun h => hpq (Subtype.ext h)
  · intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_read_one.mp hy
    have h1 := own_can_come hv hw
    change stepBy (Subtype.val : S → Q) k W.step (stepBy (Subtype.val : S → Q) k W.step
      (readPair Subtype.val (onTheirOwn v w))) = _
    rw [read_step (d 0) hk h1, read_step (d 0) hk (step_can_come h1)]
    have h2 := d 1 _ _ hv hw
    rw [byItself_row, byItself_row] at h2
    rw [h2]
    rfl
  · intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_read_one.mp hy
    have h1 := d 2 _ _ hv hw
    rw [byItself_row, byItself_row] at h1
    change stepBy (Subtype.val : S → Q) k W.step (readPair Subtype.val (eitherWay v w)) = _
    rw [read_step (d 0) hk (either_can_come hv hw), h1]
    rfl

/-- **Read with the short list, all that comes about meets the eight demands** of part 4.
Conditions: the three demands are met, and `S` is a short list for what comes about. -/
theorem read_meets_the_eight (d : ∀ i, AsksOfAny W i) (hk : ShortList W S k) :
    ∀ i, Asked (readWorld W S k) i := by
  obtain ⟨hsteady, h1, h2, h3⟩ := shortKind_asks d hk
  have : Nonempty S := hk.nonempty.to_subtype
  have hc : ∀ (n : ℕ), ∀ w ∈ (readWorld W S k).rows n, ChancesOfRow w := by
    rintro n _ ⟨w, hw, rfl⟩
    exact chances_read _ (d 0 n w hw)
  intro i
  fin_cases i
  · exact hc
  · refine ⟨?_, fun s _ t _ c _ _ => ?_⟩
    · rintro n _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ c h0 h1
      exact ⟨_, .toss c h0 h1 hw hv, rfl⟩
    · have e : ∀ s t : Both S, toss c s t = c • s + (1 - c) • t := fun _ _ => rfl
      change stepBy (Subtype.val : S → Q) k W.step (toss c s t) =
        toss c (stepBy (Subtype.val : S → Q) k W.step s) (stepBy (Subtype.val : S → Q) k W.step t)
      rw [e, e, map_add, map_smul, map_smul]
  · exact h1
  · rintro n _ ⟨w, hw, rfl⟩ c hc'
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hc'
    refine ⟨_, .beside hw hv, ?_⟩
    funext y a
    rfl
  · rintro n _ ⟨w, hw, rfl⟩ i q b m hm hsum
    have h4 := (d 0 _ _ hw).others_by_themselves
    refine ⟨_, .heard i q.1 b m hm hw fun x => ?_, ?_⟩
    · rw [total_steady (others_andTheOneAt h4 i q.1 b) x fun _ => q.1, ← hsum fun _ => q]
      rw [readBy_heard]
      rfl
    · funext y a
      rw [readBy_heard]
      rfl
  · rintro n _ ⟨w, hw, rfl⟩ i j hij
    have h4 := hc n _ ⟨w, hw, rfl⟩
    change stepOfTwo (stepBy (Subtype.val : S → Q) k W.step) i j _ ∈ _
    rw [stepOfTwo_eq _ h4.not_below h4.others_by_themselves hij,
      stepAmong_readBy hk.told W.step (sliced_of_comes_about (d 0) hw) hij]
    exact ⟨_, CanComeAbout.step i j hij hw, rfl⟩
  · intro s hs
    exact twice_on_pairs hsteady h1 h2 s (steady_of_row (hc 2 _ hs).others_by_themselves)
  · intro x hx
    have h4 := h3 x hx x hx
    have e : eitherWay x x = onTheirOwn x x := by
      funext p a q b
      simp only [eitherWay, toss]
      ring
    rw [e] at h4
    exact h4

end Read

end Three

end HalfATrade
