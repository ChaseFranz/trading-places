import TradingPlaces.Proof.ThreeDemandsLessBridgeB
import TradingPlaces.Proof.ThreeDemandsSettled

/-!
# Three demands, asked of each alone: the words and the proof (part 5)

The first demand is as it was. The second and the third are asked only of what each of the two shows
*alone*. Nothing is asked of any tie between the two, and the third is asked only of two that are
alike. If a thing can be in more than one way, this says the same as the three demands in full.

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace HalfATrade.Weak

open AnyNumber Gather Levels Three

variable {Q : Type*}

/-- **Each alone shows the same** in `s` as in `t`. Nothing is said of what ties the two. -/
def SameAlone (s t : Both Q) : Prop :=
  ∀ q b, otherSays s q b = otherSays t q b ∧ otherSays (trade s) q b = otherSays (trade t) q b

/-- **What is asked, weaker.**

0. *By chance, whatever happens,* as before.
1. After two steps of two that were each on their own, each *alone* shows what it would show after a trade.
2. After a step of two that are alike, each on its own, each *alone* shows what it showed before. -/
def AsksLess (W : Beginning Q) : Fin 3 → Prop
  | 0 => ∀ (n : ℕ) (w : Row Q n), CanComeAbout W n w → ChancesOfRow w
  | 1 => ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      SameAlone (W.step (W.step (onTheirOwn (byItself v) (byItself w)))) (onTheirOwn (byItself w) (byItself v))
  | 2 => ∀ v, CanComeAbout W 1 v →
      SameAlone (W.step (onTheirOwn (byItself v) (byItself v))) (onTheirOwn (byItself v) (byItself v))

theorem eitherWay_same (x : Way Q) : eitherWay x x = onTheirOwn x x := by
  funext p a q b
  simp only [eitherWay, toss]
  ring

/-- Each of the weaker demands follows from the one it stands for. -/
theorem less_of_full {W : Beginning Q} : ∀ i, AsksOfAny W i → AsksLess W i := by
  intro i h
  fin_cases i
  · exact h
  · intro v w hv hw q b
    rw [h v w hv hw]
    exact ⟨rfl, rfl⟩
  · intro v hv q b
    have h1 := h v v hv hv
    rw [eitherWay_same] at h1
    rw [h1]
    exact ⟨rfl, rfl⟩

section Read

variable {W : Beginning Q} {S : Finset Q} {k : Q → Bool → S → Bool → ℝ}

/-- copied from `read_meets_the_eight`: the first six need no more than the first demand and the short list -/
theorem read_meets_six (d0 : AsksOfAny W 0) (hk : ShortList W S k) :
    ∀ i, i ≠ 6 → i ≠ 7 → Asked (readWorld W S k) i := by
  have : Nonempty S := hk.nonempty.to_subtype
  have hc : ∀ (n : ℕ), ∀ w ∈ (readWorld W S k).rows n, ChancesOfRow w := by
    rintro n _ ⟨w, hw, rfl⟩
    exact chances_read _ (d0 n w hw)
  intro i h6 h7
  fin_cases i
  · exact hc
  · refine ⟨?_, fun s _ t _ c _ _ => ?_⟩
    · rintro n _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ c h0 h1
      exact ⟨_, .toss c h0 h1 hw hv, rfl⟩
    · have e : ∀ s t : Both S, toss c s t = c • s + (1 - c) • t := fun _ _ => rfl
      change stepBy (Subtype.val : S → Q) k W.step (toss c s t) =
        toss c (stepBy (Subtype.val : S → Q) k W.step s) (stepBy (Subtype.val : S → Q) k W.step t)
      rw [e, e, map_add, map_smul, map_smul]
  · rintro ⟨q, hq⟩
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hk.own q hq
    refine ⟨_, mem_read_one.mpr ⟨x, hx, rfl⟩, _, mem_read_one.mpr ⟨y, hy, rfl⟩, h1, ?_⟩
    rintro ⟨p, hp⟩ hpq
    exact h2 p hp fun h => hpq (Subtype.ext h)
  · rintro n _ ⟨w, hw, rfl⟩ c hc'
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hc'
    refine ⟨_, .beside hw hv, ?_⟩
    funext y a
    rfl
  · rintro n _ ⟨w, hw, rfl⟩ i q b m hm hsum
    have h4 := (d0 _ _ hw).others_by_themselves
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
      stepAmong_readBy hk.told W.step (sliced_of_comes_about d0 hw) hij]
    exact ⟨_, CanComeAbout.step i j hij hw, rfl⟩
  · exact absurd rfl h6
  · exact absurd rfl h7

/-- what the weaker demands say of the ways read with the short list, and what follows -/
theorem read_full {Q : Type} {W : Beginning Q} {S : Finset Q} {k : Q → Bool → S → Bool → ℝ} (h : ∀ i, AsksLess W i)
    (hk : ShortList W S k) : (∀ v ∈ oneWays W, ∀ w ∈ oneWays W, W.step (W.step (onTheirOwn v w)) = onTheirOwn w v) ∧
      ∀ v ∈ oneWays W, W.step (onTheirOwn v v) = onTheirOwn v v := by
  have : Nonempty S := hk.nonempty.to_subtype
  have d0 : AsksOfAny W 0 := h 0
  have a := read_meets_six d0 hk
  set M := readWorld W S k with hM
  have a0 := a 0 (by decide) (by decide)
  have sum : ∀ {x y : Way Q}, ChancesOfOne x → ∀ q b, otherSays (onTheirOwn x y) q b = y q b := by
    intro x y hx q b
    have := hx.add_up q
    simp only [otherSays, onTheirOwn]
    linear_combination (y q b) * this
  obtain ⟨r1, r2⟩ := world_full_of_weak S (W := oneAndTwo M)
    ⟨fun x hx => chances_one M a0 hx, fun s hs => chances_two M a0 hs⟩
    ⟨fun x hx y hy c h0 h1 => (a 1 (by decide) (by decide)).1 1 _ hx _ hy c h0 h1, fun s hs t ht c h0 h1 =>
      ⟨(a 1 (by decide) (by decide)).1 2 _ hs _ ht c h0 h1, (a 1 (by decide) (by decide)).2 s hs t ht c h0 h1⟩⟩
    (a 2 (by decide) (by decide)) (fun x hx y hy => a 3 (by decide) (by decide) 1 _ hx y hy)
    (fun s hs q b hq => still_one M a0 (a 4 (by decide) (by decide)) hs q b hq)
    (fun s hs => step_mem_two M a0 (a 5 (by decide) (by decide)) hs)
    (by
      intro x hx y hy q b
      obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
      obtain ⟨w, hw', rfl⟩ := mem_read_one.mp hy
      have h1 := own_can_come hv hw'
      have h2 := h 1 _ _ hv hw' q.1 b
      rw [byItself_row, byItself_row, sum (chances_oneWays d0 hw')] at h2
      change otherSays (stepBy (Subtype.val : S → Q) k W.step (stepBy (Subtype.val : S → Q) k W.step
        (readPair Subtype.val (onTheirOwn v w)))) q b = _ ∧ otherSays (trade (stepBy (Subtype.val : S → Q) k W.step
          (stepBy (Subtype.val : S → Q) k W.step (readPair Subtype.val (onTheirOwn v w))))) q b = _
      rw [read_step d0 hk h1, read_step d0 hk (step_can_come h1)]
      refine ⟨h2.1, h2.2.trans ?_⟩
      have := (chances_oneWays d0 hv).add_up q.1
      simp only [otherSays, trade, onTheirOwn, readWay_apply]
      linear_combination (w q.1 b) * this)
    (by
      intro x hx q b
      obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hx
      have h1 := own_can_come hv hv
      have h2 := (h 2 _ hv q.1 b).2
      rw [byItself_row] at h2
      change otherSays (trade (stepBy (Subtype.val : S → Q) k W.step (readPair Subtype.val (onTheirOwn v v)))) q b = _
      rw [read_step d0 hk h1]
      refine Eq.trans h2 ?_
      have := (chances_oneWays d0 hv).add_up q.1
      simp only [otherSays, trade, onTheirOwn, readWay_apply]
      linear_combination (v q.1 b) * this)
  have back : ∀ {s t : Both Q}, CanComeAbout W 2 (rowOfTwo s) → CanComeAbout W 2 (rowOfTwo t) →
      readPair (Subtype.val : S → Q) s = readPair Subtype.val t → s = t := by
    intro s t hs ht hst
    rw [← spreadPair_read hk.told (sliced_of_comes_about d0 hs), hst, spreadPair_read hk.told (sliced_of_comes_about d0 ht)]
  constructor
  · intro v hv w hw'
    have h1 := own_can_come hv hw'
    refine back (step_can_come (step_can_come h1)) (own_can_come hw' hv) ?_
    rw [← read_step d0 hk (step_can_come h1), ← read_step d0 hk h1]
    exact r1 _ (mem_read_one.mpr ⟨v, hv, rfl⟩) _ (mem_read_one.mpr ⟨w, hw', rfl⟩)
  · intro v hv
    have h1 := own_can_come hv hv
    refine back (step_can_come h1) h1 ?_
    rw [← read_step d0 hk h1]
    exact r2 _ (mem_read_one.mpr ⟨v, hv, rfl⟩)

end Read

/-- **The weaker three give the three.** For a finite list of questions, and if a thing can be in more than one way. -/
theorem full_of_less (Q : Type) [Fintype Q] (W : Beginning Q) (h : ∀ i, AsksLess W i) (hm : MoreThanOneWay W) :
    ∀ i, AsksOfAny W i := by
  have d0 : AsksOfAny W 0 := h 0
  obtain ⟨S, k, hk⟩ := exists_shortList d0 hm
  obtain ⟨r1, r2⟩ := read_full h hk
  intro i
  fin_cases i
  · exact d0
  · intro v w hv hw
    exact r1 _ (byItself_mem hv) _ (byItself_mem hw)
  · intro v w hv hw
    set x := byItself v with hx
    set y := byItself w with hy
    have mx : x ∈ oneWays W := byItself_mem hv
    have my : y ∈ oneWays W := byItself_mem hw
    have mm : tossOne (1 / 2) x y ∈ oneWays W := CanComeAbout.toss (1 / 2) (by norm_num) (by norm_num) mx my
    have e : eitherWay x y = (2 : ℝ) • onTheirOwn (tossOne (1 / 2) x y) (tossOne (1 / 2) x y) - (1 / 2 : ℝ) • onTheirOwn x x
        - (1 / 2 : ℝ) • onTheirOwn y y := by
      funext p a q b
      simp only [eitherWay, toss, onTheirOwn, tossOne, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, map_sub, map_sub, map_smul, map_smul, map_smul, r2 _ mm, r2 _ mx, r2 _ my]

/-- **The weaker three and the three say the same**, if a thing can be in more than one way. -/
theorem less_iff_full (Q : Type) [Fintype Q] (W : Beginning Q) (hm : MoreThanOneWay W) :
    (∀ i, AsksLess W i) ↔ ∀ i, AsksOfAny W i :=
  ⟨fun h => full_of_less Q W h hm, fun h i => less_of_full i (h i)⟩

/-- **The weaker three are enough.** -/
theorem less_is_enough (Q : Type) [Fintype Q] (W : Beginning Q) (h : ∀ i, AsksLess W i) (hm : MoreThanOneWay W) :
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumRows E n :=
  three_demands_are_enough Q W (full_of_less Q W h hm) hm

/-- **None of the weaker three can go**, with the same worlds as before. -/
theorem none_of_the_less_can_go : ∀ i : Fin 3, ∃ W : Beginning (Fin 3), (∀ j, j ≠ i → AsksLess W j) ∧ MoreThanOneWay W ∧
    ¬∃ (N : ℕ) (E : Fin 3 → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧ ∀ w, CanComeAbout W 1 w → byItself w ∈ quantumWays E := by
  intro i
  obtain ⟨W, h1, h2, h3⟩ := none_of_the_three_can_go i
  exact ⟨W, fun j hj => less_of_full j (h1 j hj), h2, h3⟩

end HalfATrade.Weak
