import TradingPlaces.Proof.ThreeDemandsNoneTwo
import TradingPlaces.Proof.ThreeDemandsSentence

/-!
# The sentence, with two that are alike in it: groups of two are enough (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is, and a
step leaves two that are alike as they are.**

`ThreeDemandsNoneTwo.lean` shows that it is enough to look at groups of two, with the demands on the
trade in full, ties counted in. Here the same is shown with these demands asked of each of the two by
itself, as in `ThreeDemandsSentence.lean`.

* `groups_of_two_are_enough_alone`: let there be single things only at the beginning. Of all that can
  come about look only at what comes about without there ever being a group of more than two things,
  however many things are used in all. Let all answers come by chance there, let each question ask for
  something of its own, let each of two show after two steps what the other showed, and let two that
  are alike each show after a step what they showed. Then the things are quantum things, a step is
  half the trade, and the sentence holds for groups of any size, ties counted in.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels Three.LeftOut

variable {Q : Type*}

namespace Three.LeftOut

variable {W : Beginning Q}

/-- The world of one and two, as they come about in groups of no more than two, meets the first six
demands of part 1, whatever two steps do and whatever a step does to two that are alike. This
is a part of `world_of_twos`. -/
theorem world_of_twos_six [Fintype Q] [Nonempty Q]
    (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo W 2 n w → ChancesOfRow w)
    (d1 : Asks (oneInTwos W) 1) : ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 8 → Demand (worldOfTwos W) i := by
  intro i h6 h7 h8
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
  · exact absurd rfl h6
  · exact absurd rfl h7
  · exact absurd rfl h8

end Three.LeftOut

/-- **Groups of two are enough, each of the two looked at by itself.** Let there be single things
only at the beginning, those of the kind `K`, with a finite list of questions, one at least. Of all
that can come about look only at what comes about without there ever being a group of more than two
things, however many things are used in all. Let all answers come by chance there. And for the
single things that can come about so let each question ask for something of its own (two of them
differ in this question alone); let each of two that are on their own show after two steps what the
other showed before; and let two in the same way, each on its own, each show after a step what it
showed before. Then for some number `N` of levels, two or more, and some full list of questions the
things are quantum things and a step is half the trade. And all three demands are met with ties
counted in, whatever number of things there is in a group. -/
theorem groups_of_two_are_enough_alone {Q : Type} [Fintype Q] [Nonempty Q] (K : KindOfThing Q)
    (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo (singles K) 2 n w → ChancesOfRow w)
    (h1 : ∀ q, ∃ v w, InGroupsUpTo (singles K) 2 1 v ∧ InGroupsUpTo (singles K) 2 1 w ∧
      byItself v q ≠ byItself w q ∧ ∀ p, p ≠ q → byItself v p = byItself w p)
    (h2 : ∀ v w, InGroupsUpTo (singles K) 2 1 v → InGroupsUpTo (singles K) 2 1 w →
      EachShowsTheSame (K.step (K.step (onTheirOwn (byItself v) (byItself w))))
        (onTheirOwn (byItself w) (byItself v)))
    (h3 : ∀ v, InGroupsUpTo (singles K) 2 1 v →
      EachShowsTheSame (K.step (onTheirOwn (byItself v) (byItself v)))
        (onTheirOwn (byItself v) (byItself v))) :
    (∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K) ∧
      ∀ i, AsksOfAny (singles K) i := by
  have d1 : Asks (oneInTwos (singles K)) 1 := by
    intro q
    obtain ⟨v, w, hv, hw, h⟩ := h1 q
    rw [← rowOfOne_byItself v] at hv
    rw [← rowOfOne_byItself w] at hw
    exact ⟨_, hv, _, hw, h⟩
  have a := world_of_twos_six h0 d1
  have sum : ∀ {x y : Way Q}, ChancesOfOne x → ∀ q b, otherSays (onTheirOwn x y) q b = y q b := by
    intro x y hx q b
    have := hx.add_up q
    simp only [otherSays, onTheirOwn]
    linear_combination (y q b) * this
  have sum' : ∀ {x y : Way Q}, ChancesOfOne y →
      ∀ q b, otherSays (trade (onTheirOwn x y)) q b = x q b := by
    intro x y hy q b
    have := hy.add_up q
    simp only [otherSays, trade, onTheirOwn]
    linear_combination (x q b) * this
  have c1 : ∀ x ∈ (worldOfTwos (singles K)).one, ChancesOfOne x :=
    fun x hx => chances_one_of_row (h0 1 _ hx)
  obtain ⟨r1, r2⟩ := Weak.world_full_of_weak Q (W := worldOfTwos (singles K))
    (a 0 (by decide) (by decide) (by decide)) (a 1 (by decide) (by decide) (by decide))
    (a 2 (by decide) (by decide) (by decide)) (a 3 (by decide) (by decide) (by decide))
    (a 4 (by decide) (by decide) (by decide)) (a 5 (by decide) (by decide) (by decide))
    (by
      intro x hx y hy q b
      have h := h2 (rowOfOne x) (rowOfOne y) hx hy q b
      rw [byItself_rowOfOne, byItself_rowOfOne] at h
      exact ⟨h.1.trans (sum (c1 y hy) q b), h.2.trans (sum' (c1 x hx) q b)⟩)
    (by
      intro x hx q b
      have h := (h3 (rowOfOne x) hx q b).2
      rw [byItself_rowOfOne] at h
      exact h.trans (sum' (c1 x hx) q b))
  have mem : ∀ {v : Row Q 1}, InGroupsUpTo (singles K) 2 1 v →
      byItself v ∈ (worldOfTwos (singles K)).one := by
    intro v hv
    rw [← rowOfOne_byItself v] at hv
    exact hv
  refine groups_of_two_are_enough K h0 h1 (fun v w hv hw => r1 _ (mem hv) _ (mem hw)) ?_
  intro v w hv hw
  set x := byItself v with hx
  set y := byItself w with hy
  have mx : x ∈ (worldOfTwos (singles K)).one := mem hv
  have my : y ∈ (worldOfTwos (singles K)).one := mem hw
  have mm : tossOne (1 / 2) x y ∈ (worldOfTwos (singles K)).one :=
    InGroupsUpTo.toss (1 / 2) (by norm_num) (by norm_num) mx my
  have e : eitherWay x y =
      (2 : ℝ) • onTheirOwn (tossOne (1 / 2) x y) (tossOne (1 / 2) x y)
        - (1 / 2 : ℝ) • onTheirOwn x x - (1 / 2 : ℝ) • onTheirOwn y y := by
    funext p a q b
    simp only [eitherWay, toss, onTheirOwn, tossOne, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have s2 : ∀ z ∈ (worldOfTwos (singles K)).one, K.step (onTheirOwn z z) = onTheirOwn z z := r2
  rw [e, map_sub, map_sub, map_smul, map_smul, map_smul, s2 _ mm, s2 _ mx, s2 _ my]

end HalfATrade
