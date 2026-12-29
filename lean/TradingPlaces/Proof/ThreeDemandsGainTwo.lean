import TradingPlaces.Proof.ThreeDemandsLessTwo
import TradingPlaces.Proof.ThreeDemandsGain

/-!
# The sentence with gain and loss in it: groups of two are enough (part 5)

*The sentence:* **Any two things can trade places in two equal steps, whatever else there is, and in
each step what the one gains the other loses.**

* `groups_of_two_are_enough_by_gain`: as `groups_of_two_are_enough_alone` (`ThreeDemandsLessTwo.lean`),
  with *what the one gains the other loses* in the place of the third part.

**The way.** What shows as a trade is a trade (`ThreeDemandsGainTrade.lean`), also if one looks at
groups of two only. So two steps are the trade in full, and a step does not care which of the two is
called the first. So two that were alike still show the same as each other after a step. What they
show adds up to what they showed. So each of them shows what it showed.
-/

namespace HalfATrade.Gain

open AnyNumber Gather Three.LeftOut

variable {Q : Type*}

/-- **What shows as a trade is a trade,** said of a set of ways of one thing and a set of ways of
two. Conditions: all of them come by chance, and when the other of two has answered, the one is in
a way of the first set. (The proof is that of `trade_of_shown`.) -/
theorem trade_of_shown_in {one : Set (Way Q)} {two : Set (Both Q)} (c1 : ∀ x ∈ one, ChancesOfOne x)
    (c2 : ∀ s ∈ two, ChancesOfTwo s)
    (hr : ∀ s ∈ two, ∀ q b, otherSays s q b ≠ 0 → onceHeard s q b ∈ one) (R : Both Q →ₗ[ℝ] Both Q)
    (hR : ∀ x ∈ one, ∀ y ∈ one, R (onTheirOwn x y) ∈ two ∧
      ∀ q b, otherSays (R (onTheirOwn x y)) q b = x q b ∧
        otherSays (trade (R (onTheirOwn x y))) q b = y q b) {x y : Way Q} (hx : x ∈ one)
    (hy : y ∈ one) : R (onTheirOwn x y) = onTheirOwn y x := by
  have c2 : ∀ {z}, z ∈ one → ChancesOfTwo (R (onTheirOwn x z)) := fun hz => c2 _ (hR x hx _ hz).1
  -- both answers of the other together leave the one in the way it shows
  have both : ∀ {z}, z ∈ one → ∀ p a q b,
      R (onTheirOwn x z) p a q b + R (onTheirOwn x z) p a q (!b) = z p a := by
    intro z hz p a q b
    have h1 := (c2 hz).one_by_itself p a q p
    have h2 := ((hR x hx z hz).2 p a).2
    simp only [otherSays, trade] at h2
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  -- an answer that is never given leaves nothing
  have none : ∀ {z}, z ∈ one → ∀ q b, x q b = 0 → ∀ p a, R (onTheirOwn x z) p a q b = 0 := by
    intro z hz q b h p a
    have h1 := (c2 hz).other_by_itself q b p q
    have h2 := ((hR x hx z hz).2 q b).1
    simp only [otherSays] at h2
    have h3 := (c2 hz).not_below p true q b
    have h4 := (c2 hz).not_below p false q b
    cases a <;> linarith
  funext p a q b
  change _ = y p a * x q b
  have hq : x q b + x q (!b) = 1 := by
    have := (c1 x hx).add_up q
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  by_cases hb : x q b = 0
  · rw [none hy q b hb, hb, mul_zero]
  by_cases hb' : x q (!b) = 0
  · have h1 := both hy p a q b
    rw [none hy q _ hb', add_zero] at h1
    rw [h1, show x q b = 1 by linarith, mul_one]
  have hc : 0 < x q b := lt_of_le_of_ne ((c1 x hx).not_below q b) (Ne.symm hb)
  have hc' : 0 < x q (!b) := lt_of_le_of_ne ((c1 x hx).not_below q _) (Ne.symm hb')
  -- each of the two answers can be given: no drift
  have h1 := no_drift (K := one) (M := (x q b)⁻¹ • (left q b ∘ₗ R ∘ₗ ownMap Q x))
    (e := LinearMap.proj a ∘ₗ LinearMap.proj p) (B := 1) hc (by linarith) (fun z hz => ?_)
    (fun z hz => ?_) y hy
  · have h2 : (x q b)⁻¹ * R (onTheirOwn x y) p a q b = y p a := h1
    rw [← h2]
    field_simp
  · obtain ⟨h2, h3⟩ := hR x hx z hz
    have e1 : ((x q b)⁻¹ • (left q b ∘ₗ R ∘ₗ ownMap Q x)) z = onceHeard (R (onTheirOwn x z)) q b := by
      funext p a
      change (x q b)⁻¹ * R (onTheirOwn x z) p a q b = R (onTheirOwn x z) p a q b / _
      rw [(h3 q b).1]
      ring
    rw [e1]
    refine ⟨hr _ h2 q b (by rw [(h3 q b).1]; exact hb), onceHeard (R (onTheirOwn x z)) q (!b),
      hr _ h2 q _ (by rw [(h3 q _).1]; exact hb'), ?_⟩
    funext p a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onceHeard, (h3 q _).1]
    rw [show 1 - x q b = x q (!b) by linarith, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hb']
    exact (both hz p a q b).symm
  · change |z p a| ≤ 1
    have h2 := (c1 z hz).add_up p
    have h3 := (c1 z hz).not_below p true
    have h4 := (c1 z hz).not_below p false
    rw [abs_le]
    cases a <;> constructor <;> linarith

/-! ## Two at a time -/

variable {W : Beginning Q}

/-- When the other of two has answered, the one is in a way that can come about two at a time. -/
theorem other_heard_in_twos (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo W 2 n w → ChancesOfRow w)
    {s : Both Q} (hs : InGroupsUpTo W 2 2 (rowOfTwo s)) {q : Q} {b : Bool} (hM : otherSays s q b ≠ 0) :
    InGroupsUpTo W 2 1 (rowOfOne (onceHeard s q b)) := by
  have hc := chances_two_of_row (h0 2 _ hs)
  have e : ∀ (x : Fin 1 → Q) (a : Fin 1 → Bool), andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a =
      s (x 0) (a 0) q b := by
    intro x a
    simp only [andTheOneAt, rowOfTwo, Fin.insertNth_last']
    rfl
  have h3 := InGroupsUpTo.heard (n := 1) (Fin.last 1) q b (otherSays s q b) hM hs (by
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

/-- When the one has answered, the other is in a way that can come about two at a time. -/
theorem one_heard_in_twos (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo W 2 n w → ChancesOfRow w)
    {s : Both Q} (hs : InGroupsUpTo W 2 2 (rowOfTwo s)) {p : Q} {a : Bool}
    (hM : s p a p true + s p a p false ≠ 0) :
    InGroupsUpTo W 2 1 (rowOfOne fun q b => s p a q b / (s p a p true + s p a p false)) := by
  have hc := chances_two_of_row (h0 2 _ hs)
  have e : ∀ (x : Fin 1 → Q) (c : Fin 1 → Bool), andTheOneAt (0 : Fin 2) (rowOfTwo s) p a x c =
      s p a (x 0) (c 0) := by
    intro x c
    simp only [andTheOneAt, rowOfTwo, Fin.insertNth_zero']
    rfl
  have h1 := InGroupsUpTo.heard (n := 1) 0 p a _ hM hs (by
    intro x
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp only [e, Fintype.sum_bool]
    exact hc.one_by_itself p a (x 0) p)
  have h3 : (fun x c => andTheOneAt (0 : Fin 2) (rowOfTwo s) p a x c /
      (s p a p true + s p a p false)) =
        rowOfOne fun q b => s p a q b / (s p a p true + s p a p false) := by
    funext x c
    rw [e]
    rfl
  rw [h3] at h1
  exact h1

/-- The ways of a single thing that come about two at a time. -/
def oneWay (W : Beginning Q) : Set (Way Q) := {x | InGroupsUpTo W 2 1 (rowOfOne x)}

/-- Whatever two things come about together, two at a time: their table is made of tables of two
that are each on their own. -/
theorem pair_in_twos_made [Finite Q]
    (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo W 2 n w → ChancesOfRow w) {s : Both Q}
    (hs : InGroupsUpTo W 2 2 (rowOfTwo s)) :
    s ∈ Submodule.span ℝ {t | ∃ x ∈ oneWay W, ∃ y ∈ oneWay W, onTheirOwn x y = t} := by
  have hc := chances_two_of_row (h0 2 _ hs)
  refine made_of_own (fun q b => ?_) (fun p a => ?_)
  · by_cases hM : otherSays s q b = 0
    · have h1 : (fun p a => s p a q b) = (0 : Way Q) := by
        funext p a
        have h2 : s p true q b + s p false q b = 0 := (hc.other_by_itself q b p q).trans hM
        have h3 := hc.not_below p true q b
        have h4 := hc.not_below p false q b
        change s p a q b = 0
        cases a <;> linarith
      rw [h1]
      exact Submodule.zero_mem _
    · have h3 : (fun p a => s p a q b) = otherSays s q b • onceHeard s q b := by
        funext p a
        simp only [Pi.smul_apply, smul_eq_mul, onceHeard]
        rw [mul_div_cancel₀ _ hM]
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (other_heard_in_twos h0 hs hM))
  · by_cases hM : s p a p true + s p a p false = 0
    · have h1 : s p a = (0 : Way Q) := by
        funext q b
        have h2 : s p a q true + s p a q false = 0 := (hc.one_by_itself p a q p).trans hM
        have h3 := hc.not_below p a q true
        have h4 := hc.not_below p a q false
        change s p a q b = 0
        cases b <;> linarith
      rw [h1]
      exact Submodule.zero_mem _
    · have h3 : s p a = (s p a p true + s p a p false) •
          (fun q b => s p a q b / (s p a p true + s p a p false) : Way Q) := by
        funext q b
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_div_cancel₀ _ hM]
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (one_heard_in_twos h0 hs hM))

/-- **From gain and loss to two that are alike,** two at a time. -/
theorem alike_of_gain_in_twos [Finite Q]
    (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo W 2 n w → ChancesOfRow w)
    (h2 : ∀ v w, InGroupsUpTo W 2 1 v → InGroupsUpTo W 2 1 w →
      EachShowsTheSame (W.step (W.step (onTheirOwn (byItself v) (byItself w))))
        (onTheirOwn (byItself w) (byItself v)))
    (h3 : ∀ v w, InGroupsUpTo W 2 1 v → InGroupsUpTo W 2 1 w → ∀ q b,
      otherSays (trade (W.step (onTheirOwn (byItself v) (byItself w)))) q b +
        otherSays (W.step (onTheirOwn (byItself v) (byItself w))) q b = byItself v q b + byItself w q b)
    {v : Row Q 1} (hv : InGroupsUpTo W 2 1 v) :
    EachShowsTheSame (W.step (onTheirOwn (byItself v) (byItself v)))
      (onTheirOwn (byItself v) (byItself v)) := by
  have c1 : ∀ x ∈ oneWay W, ChancesOfOne x := fun x hx => chances_one_of_row (h0 1 _ hx)
  have hx : byItself v ∈ oneWay W := by
    change InGroupsUpTo W 2 1 (rowOfOne (byItself v))
    rwa [rowOfOne_byItself]
  -- two steps are the trade, for any two that are each on their own
  have r : ∀ x ∈ oneWay W, ∀ y ∈ oneWay W, (W.step ∘ₗ W.step) (onTheirOwn x y) = onTheirOwn y x := by
    intro x hx y hy
    refine trade_of_shown_in (two := {s | InGroupsUpTo W 2 2 (rowOfTwo s)}) c1
      (fun s hs => chances_two_of_row (h0 2 _ hs)) (fun s hs q b hM => other_heard_in_twos h0 hs hM)
      (W.step ∘ₗ W.step) (fun x hx y hy => ⟨step_in_twos (step_in_twos (own_in_twos hx hy)), ?_⟩) hx hy
    intro q b
    have h := h2 (rowOfOne x) (rowOfOne y) hx hy q b
    rw [byItself_rowOfOne, byItself_rowOfOne] at h
    exact ⟨h.1.trans (other_shows (c1 y hy).add_up q b), h.2.trans (one_shows (c1 x hx).add_up q b)⟩
  -- so they are for the two after a step, too
  have s1 := step_in_twos (own_in_twos hx hx)
  have m := pair_in_twos_made h0 s1
  have t : (W.step ∘ₗ W.step) (W.step (onTheirOwn (byItself v) (byItself v))) =
      tradeMap Q (W.step (onTheirOwn (byItself v) (byItself v))) := by
    refine LinearMap.eqOn_span' (f := W.step ∘ₗ W.step) (g := tradeMap Q) ?_ m
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [r x hx y hy]
    exact (trade_own x y).symm
  have t1 : trade (W.step (onTheirOwn (byItself v) (byItself v))) =
      W.step (onTheirOwn (byItself v) (byItself v)) := by
    have h := congrArg W.step (r _ hx _ hx)
    exact t.symm.trans h
  intro q b
  have g := h3 v v hv hv q b
  rw [t1] at g ⊢
  rw [other_shows (c1 _ hx).add_up, one_shows (c1 _ hx).add_up]
  constructor <;> linarith

end HalfATrade.Gain

namespace HalfATrade

open AnyNumber Gather Matrix Levels Three.LeftOut

/-- **Groups of two are enough, for the sentence with gain and loss in it.** Let there be single
things only at the beginning, those of the kind `K`, with a finite list of questions, one at least.
Of all that can come about look only at what comes about without there ever being a group of more
than two things, however many things are used in all. Let all answers come by chance there. And for
the single things that can come about so let each question ask for something of its own; let each
of two that are on their own show after two steps what the other showed before; and let what the
one gains in a step be what the other loses. Then the things are quantum things, a step is half the
trade, and all three demands are met, ties counted in, whatever number of things there is in a
group. -/
theorem groups_of_two_are_enough_by_gain {Q : Type} [Fintype Q] [Nonempty Q] (K : KindOfThing Q)
    (h0 : ∀ (n : ℕ) (w : Row Q n), InGroupsUpTo (singles K) 2 n w → ChancesOfRow w)
    (h1 : ∀ q, ∃ v w, InGroupsUpTo (singles K) 2 1 v ∧ InGroupsUpTo (singles K) 2 1 w ∧
      byItself v q ≠ byItself w q ∧ ∀ p, p ≠ q → byItself v p = byItself w p)
    (h2 : ∀ v w, InGroupsUpTo (singles K) 2 1 v → InGroupsUpTo (singles K) 2 1 w →
      EachShowsTheSame (K.step (K.step (onTheirOwn (byItself v) (byItself w))))
        (onTheirOwn (byItself w) (byItself v)))
    (h3 : ∀ v w, InGroupsUpTo (singles K) 2 1 v → InGroupsUpTo (singles K) 2 1 w → ∀ q b,
      otherSays (trade (K.step (onTheirOwn (byItself v) (byItself w)))) q b +
        otherSays (K.step (onTheirOwn (byItself v) (byItself w))) q b =
          byItself v q b + byItself w q b) :
    (∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K) ∧
      ∀ i, AsksOfAny (singles K) i :=
  groups_of_two_are_enough_alone K h0 h1 h2 fun _ hv =>
    Gain.alike_of_gain_in_twos (W := singles K) h0 h2 h3 hv

end HalfATrade
