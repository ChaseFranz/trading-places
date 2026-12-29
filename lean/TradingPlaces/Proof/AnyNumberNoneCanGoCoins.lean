import TradingPlaces.Proof.AnyNumberNoneCanGoChances
import TradingPlaces.Proof.AnyNumberTableHeard
import TradingPlaces.Proof.HalfATradeCanBe

/-!
# None of the eight can go: worlds without 0, 2, 3, 5 and 6 (part 4, beyond claim P)

**What is proved here.** Five worlds for any number of things. Each meets all of the eight demands
but one.

* `oneNumber` (without 0, *by chance*): one question, and all numbers of a row are the same. They
  need not add up to one. The step does nothing. (`oneNumber_meets`)
* `evenAlways` (without 2, *questions*): every answer is at even odds always. The step does nothing.
  (`evenAlways_meets`)
* `alike` (without 3, *each whatever the others*): things can be together only in such ways that it
  does not matter which is which. The step does nothing. (`alike_meets`)
* `outside` (without 5, *a step of any two*): one question, all chances, and a step that leads out
  of the chances and back. (`outside_meets`)
* `still` (without 6, *two steps are the trade*): all chances, and a step that does nothing.
  (`still_meets`)

**The way, in plain words.** A step that does nothing to two does nothing to two among many. And the
demands 1, 6 and 7 speak of the step for two things only; so for them the step of
`HalfATradeCanBe.lean` can be used as it is.
-/

namespace HalfATrade.AnyNumber.CanBe

open HalfATrade.Worlds

variable {Q : Type*} {n : ℕ}

/-! ## Two that are not alike -/

theorem trade_own (x y : Way Q) : trade (onTheirOwn x y) = onTheirOwn y x := by
  funext p a q b
  exact mul_comm _ _

/-- If a trade of two, each on its own, changes nothing, the two are alike. -/
theorem alike_of_trade {x y : Way Q} (hx : ∀ q, x q true + x q false = 1)
    (hy : ∀ q, y q true + y q false = 1) (h : trade (onTheirOwn x y) = onTheirOwn x y) :
    x = y := by
  rw [trade_own] at h
  funext q a
  have h1 := congrFun (congrFun (congrFun (congrFun h q) a) q) true
  have h2 := congrFun (congrFun (congrFun (congrFun h q) a) q) false
  simp only [onTheirOwn] at h1 h2
  linear_combination -h1 - h2 + y q a * hx q - x q a * hy q

/-- There are two ways of chance that are not alike, if there is a question. -/
theorem two_ways [Nonempty Q] : ∃ x y : Way Q, ChancesOfOne x ∧ ChancesOfOne y ∧ x ≠ y := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, y, hy, h, -⟩ := chances_differ q
  exact ⟨x, y, hx, hy, fun e => h (by rw [e])⟩

/-! ## All chances -/

/-- **All chances** of any number of things, with a given step of two. -/
def allWith (step : Both Q → Both Q) : Many Q where
  rows _ := {w | ChancesOfRow w}
  step := step

theorem allWith_one (step : Both Q → Both Q) : (allWith step).one = {x | ChancesOfOne x} :=
  Set.ext fun _ => chances_rowOfOne

theorem allWith_two (step : Both Q → Both Q) : (allWith step).two = {s | ChancesOfTwo s} :=
  Set.ext fun _ => chances_rowOfTwo

/-- All chances meet the demands 0, 2, 3 and 4, whatever the step. -/
theorem allWith_meets (step : Both Q → Both Q) :
    Asked (allWith step) 0 ∧ Asked (allWith step) 2 ∧ Asked (allWith step) 3 ∧
      Asked (allWith step) 4 := by
  refine ⟨fun n w hw => hw, fun q => ?_, fun n w hw c hc => ?_, fun n w hw i q b m hm h => ?_⟩
  · rw [allWith_one]
    exact chances_differ q
  · rw [allWith_one] at hc
    exact chances_oneMoreAlone hw hc
  · exact chances_heard_row hw i q b hm h

/-- All chances meet the first half of the demand 1, whatever the step. -/
theorem allWith_toss (step : Both Q → Both Q) : ∀ n, ∀ w ∈ (allWith step).rows n,
    ∀ v ∈ (allWith step).rows n, ∀ c, 0 ≤ c → c ≤ 1 → tossRow c w v ∈ (allWith step).rows n :=
  fun _ _ hw _ hv _ h0 h1 => chances_tossRow hw hv h0 h1

/-! ## Without 6: a step that does nothing -/

/-- **A step that does nothing,** and all chances. -/
def still (Q : Type*) : Many Q := allWith id

/-- For any list of questions with one at least: if any number of things can be together in all ways
that are chances, and a step does nothing, then all eight demands are met but the number 6, *two
steps are the trade*, and this one is not. -/
theorem still_meets [Nonempty Q] (j : Fin 8) : Asked (still Q) j ↔ j ≠ 6 := by
  obtain ⟨h0, h2, h3, h4⟩ := allWith_meets (id : Both Q → Both Q)
  constructor
  · rintro h rfl
    obtain ⟨x, y, hx, hy, hxy⟩ := two_ways (Q := Q)
    refine hxy (alike_of_trade hx.add_up hy.add_up ?_)
    refine (h (onTheirOwn x y) ?_).symm
    rw [still, allWith_two]
    exact chances_own hx hy
  · intro hj
    fin_cases j
    · exact h0
    · exact ⟨allWith_toss id, fun s _ t _ c _ _ => rfl⟩
    · exact h2
    · exact h3
    · exact h4
    · intro n w hw i j _
      change stepOfTwo id i j w ∈ _
      rw [stepOfTwo_id hw.not_below]
      exact hw
    · exact absurd rfl hj
    · exact fun x _ => rfl

/-! ## Without 5: a step that leads out of the chances -/

/-- **Out and back,** for any number of coins: one question, all chances, and the step of
`Worlds.outAndBack`. -/
noncomputable def outside : Many (Fin 1) := allWith outAndBack.step

/-- With one question and all chances of any number of things there is a step of two that meets all
eight demands but the number 5, and this one is not met: the step leads out of the chances. -/
theorem outside_meets (j : Fin 8) : Asked outside j ↔ j ≠ 5 := by
  obtain ⟨h0, h2, h3, h4⟩ := allWith_meets outAndBack.step
  have e1 : outside.one = outAndBack.one := allWith_one _
  have e2 : outside.two = outAndBack.two := allWith_two _
  constructor
  · rintro h rfl
    have hs : ChancesOfTwo (onTheirOwn (leansBy fun _ : Fin 1 => (1 : ℝ)) (leansBy fun _ => -1)) :=
      chances_own (chances_leansBy fun _ => by norm_num) (chances_leansBy fun _ => by norm_num)
    have h1 := step_mem_two outside h0 h (by rw [e2]; exact hs)
    rw [e2] at h1
    have h5 := ChancesOfTwo.add_up h1 0 0
    change outAndBack.step _ 0 true 0 true + outAndBack.step _ 0 true 0 false +
      outAndBack.step _ 0 false 0 true + outAndBack.step _ 0 false 0 false = 1 at h5
    simp only [outAndBack, tilt, excess, turned, onTheirOwn, leansBy, sg] at h5
    norm_num at h5
  · intro hj
    fin_cases j
    · exact h0
    · refine ⟨allWith_toss _, fun s hs t ht c hc hc' => ?_⟩
      rw [e2] at hs ht
      exact ((outAndBack_meets 1 (by decide)).2 s hs t ht c hc hc').2
    · exact h2
    · exact h3
    · exact h4
    · exact absurd rfl hj
    · intro s hs
      rw [e2] at hs
      exact outAndBack_meets 6 (by decide) s hs
    · intro x hx
      rw [e1] at hx
      exact outAndBack_meets 7 (by decide) x hx

/-! ## Without 2: even odds always -/

/-- **Even odds always.** Any number of things can be together in one way only: each row of answers
is as likely as each other. A step does nothing. -/
noncomputable def evenAlways (Q : Type*) : Many Q where
  rows n := {fun _ _ => (1 / 2 : ℝ) ^ n}
  step := id

theorem sum_even (n : ℕ) (c : ℝ) : ∑ _a : Fin n → Bool, c = 2 ^ n * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rfl

theorem half_pow (n : ℕ) : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

theorem chances_even_row (n : ℕ) : ChancesOfRow fun (_ : Fin n → Q) _ => (1 / 2 : ℝ) ^ n :=
  ⟨fun _ _ => by positivity, fun _ => by rw [sum_even, half_pow], fun _ _ _ _ => rfl⟩

/-- For any list of questions with one at least: if each answer is at even odds always, and a step
does nothing, then all eight demands are met but the number 2, *questions*, and this one is not. -/
theorem evenAlways_meets [Nonempty Q] (j : Fin 8) : Asked (evenAlways Q) j ↔ j ≠ 2 := by
  have h1 : ∀ x ∈ (evenAlways Q).one, x = fun _ _ => 1 / 2 := by
    intro x hx
    refine rowOfOne_injective ((Set.mem_singleton_iff.mp hx).trans ?_)
    funext y a
    simp only [rowOfOne, pow_one]
  have h2 : ∀ s ∈ (evenAlways Q).two, s = fun _ _ _ _ => 1 / 4 := by
    intro s hs
    refine rowOfTwo_injective ((Set.mem_singleton_iff.mp hs).trans ?_)
    funext y a
    simp only [rowOfTwo]
    norm_num
  constructor
  · rintro h rfl
    obtain ⟨q⟩ := ‹Nonempty Q›
    obtain ⟨x, hx, y, hy, hxy, -⟩ := h q
    rw [h1 x hx, h1 y hy] at hxy
    exact hxy rfl
  · intro hj
    fin_cases j
    · intro n w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact chances_even_row n
    · refine ⟨fun n w hw v hv c _ _ => ?_, fun s _ t _ c _ _ => rfl⟩
      rw [Set.mem_singleton_iff.mp hw, Set.mem_singleton_iff.mp hv]
      refine Set.mem_singleton_iff.mpr (funext fun x => funext fun a => ?_)
      simp only [tossRow]
      ring
    · exact absurd rfl hj
    · intro n w hw c hc
      rw [Set.mem_singleton_iff.mp hw, h1 c hc]
      refine Set.mem_singleton_iff.mpr (funext fun x => funext fun a => ?_)
      simp only [oneMoreAlone, pow_succ]
    · intro n w hw i q b m hm h
      rw [Set.mem_singleton_iff.mp hw] at h ⊢
      refine Set.mem_singleton_iff.mpr (funext fun x => funext fun a => ?_)
      have h3 := h fun _ => q
      simp only [andTheOneAt] at h3 ⊢
      rw [sum_even, pow_succ, ← mul_assoc, half_pow] at h3
      rw [← h3, pow_succ]
      ring
    · intro n w hw i j _
      have h3 := Set.mem_singleton_iff.mp hw
      change stepOfTwo id i j w ∈ _
      rw [stepOfTwo_id fun x a => by rw [h3]; positivity]
      exact hw
    · intro s hs
      rw [h2 s hs]
      rfl
    · exact fun x _ => rfl

/-! ## Without 0: numbers that need not add up -/

/-- **One number for all.** One question, and all numbers of a row are the same, not below nought,
but they need not add up to one. A step does nothing. -/
def oneNumber : Many (Fin 1) where
  rows _ := {w | ∃ c : ℝ, 0 ≤ c ∧ w = fun _ _ => c}
  step := id

/-- With one question, if all numbers of a row are the same, not below nought, but need not add up
to one, and a step does nothing, then all eight demands are met but the number 0, *by chance*, and
this one is not. -/
theorem oneNumber_meets (j : Fin 8) : Asked oneNumber j ↔ j ≠ 0 := by
  have h1 : ∀ x ∈ oneNumber.one, ∃ c : ℝ, 0 ≤ c ∧ x = fun _ _ => c := by
    rintro x ⟨c, hc, h⟩
    exact ⟨c, hc, rowOfOne_injective h⟩
  have h2 : ∀ s ∈ oneNumber.two, ∃ c : ℝ, s = fun _ _ _ _ => c := by
    rintro s ⟨c, -, h⟩
    exact ⟨c, rowOfTwo_injective h⟩
  constructor
  · rintro h rfl
    have h3 := (h 0 (fun _ _ => 0) ⟨0, le_rfl, rfl⟩).add_up fun _ => 0
    rw [Finset.sum_const_zero] at h3
    exact zero_ne_one h3
  · intro hj
    fin_cases j
    · exact absurd rfl hj
    · refine ⟨?_, fun s _ t _ c _ _ => rfl⟩
      rintro n w ⟨k, hk, rfl⟩ v ⟨l, hl, rfl⟩ c h0 h1
      exact ⟨c * k + (1 - c) * l,
        add_nonneg (mul_nonneg h0 hk) (mul_nonneg (sub_nonneg.mpr h1) hl), rfl⟩
    · intro q
      obtain rfl : q = 0 := Subsingleton.elim _ _
      refine ⟨fun _ _ => 0, ⟨0, le_rfl, rfl⟩, fun _ _ => 1, ⟨1, zero_le_one, rfl⟩, fun h => ?_,
        fun p hp => absurd (Subsingleton.elim _ _) hp⟩
      exact zero_ne_one (congrFun h true)
    · rintro n w ⟨k, hk, rfl⟩ c hc
      obtain ⟨l, hl, rfl⟩ := h1 c hc
      exact ⟨k * l, mul_nonneg hk hl, rfl⟩
    · rintro n w ⟨k, hk, rfl⟩ i q b m hm h
      refine ⟨k / m, div_nonneg hk ?_, rfl⟩
      rw [← h fun _ => q]
      exact Finset.sum_nonneg fun _ _ => hk
    · rintro n w ⟨k, hk, rfl⟩ i j _
      change stepOfTwo id i j _ ∈ _
      rw [stepOfTwo_id fun _ _ => hk]
      exact ⟨k, hk, rfl⟩
    · intro s hs
      obtain ⟨c, rfl⟩ := h2 s hs
      rfl
    · exact fun x _ => rfl

/-! ## Without 3: it does not matter which is which -/

/-- **It does not matter which is which.** One thing can be in any way that is chances. Many can be
together in such ways only that nothing changes when they are put in another order. A step does
nothing. -/
def alike (Q : Type*) : Many Q where
  rows n := {w | ChancesOfRow w ∧ ∀ (σ : Equiv.Perm (Fin n)) x a, w (x ∘ σ) (a ∘ σ) = w x a}
  step := id

/-- To put the others in another order and then to put one more in at `i` is to put it in first and
then all of them in another order. -/
theorem insert_order {α : Type*} (i : Fin (n + 1)) (q : α) (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) : Fin.insertNth (α := fun _ => α) i q (x ∘ σ) =
      Fin.insertNth (α := fun _ => α) i q x ∘
        ((finSuccEquiv' i).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' i).symm)) := by
  funext m
  refine Fin.succAboveCases i ?_ (fun j => ?_) m
  · simp
  · simp

/-- For any list of questions with one at least: if many things can be together only in such ways
that it does not matter which is which, and a step does nothing, then all eight demands are met but
the number 3, *each whatever the others*, and this one is not. -/
theorem alike_meets [Nonempty Q] (j : Fin 8) : Asked (alike Q) j ↔ j ≠ 3 := by
  have h1 : (alike Q).one = {x | ChancesOfOne x} := by
    ext x
    refine ⟨fun h => chances_rowOfOne.mp h.1, fun h => ⟨chances_rowOfOne.mpr h, fun σ y a => ?_⟩⟩
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rfl
  have h2 : ∀ s ∈ (alike Q).two, trade s = s := by
    intro s hs
    funext p a q b
    exact hs.2 (Equiv.swap 0 1) ![p, q] ![a, b]
  constructor
  · rintro h rfl
    obtain ⟨x, y, hx, hy, hxy⟩ := two_ways (Q := Q)
    refine hxy (alike_of_trade hx.add_up hy.add_up (h2 _ ?_))
    exact h 1 (rowOfOne x) (by change x ∈ (alike Q).one; rw [h1]; exact hx) y (by rw [h1]; exact hy)
  · intro hj
    fin_cases j
    · exact fun n w hw => hw.1
    · refine ⟨fun n w hw v hv c h0 h1 => ⟨chances_tossRow hw.1 hv.1 h0 h1, fun σ x a => ?_⟩,
        fun s _ t _ c _ _ => rfl⟩
      simp only [tossRow, hw.2 σ x a, hv.2 σ x a]
    · intro q
      rw [h1]
      exact chances_differ q
    · exact absurd rfl hj
    · intro n w hw i q b m hm h
      refine ⟨chances_heard_row hw.1 i q b hm h, fun σ x a => ?_⟩
      simp only [andTheOneAt]
      rw [insert_order, insert_order, hw.2]
    · intro n w hw i j _
      change stepOfTwo id i j w ∈ _
      rw [stepOfTwo_id hw.1.not_below]
      exact hw
    · exact fun s hs => (h2 s hs).symm
    · exact fun x _ => rfl

end HalfATrade.AnyNumber.CanBe
