import TradingPlaces.Proof.AnyNumberNoneCanGoFaces

/-!
# None of the eight can go: dice with five faces (part 4, beyond claim P)

**What is proved here.** Two worlds for any number of dice with five faces and four questions. Each
question asks for one face: *is it this one?* The fifth face says no to all of them. A step of two
rearranges the 25 pairs of faces, so that two steps are the trade and a pair of the same faces
stays.

* `dice_meets` (without 7, *nothing to trade, nothing happens*): the faces come in all chances. All
  eight demands are met but the number 7: two dice that are alike, each on its own, do not stay as
  they are if their faces are not sure.
* `sure_meets` (without 1, *tosses*): each die shows one of its faces for sure. Nothing is by
  chance. All eight demands are met but the number 1, and of this one only the first half fails,
  that a toss between two ways is a way (`sure_along`).

**The way, in plain words.** The chances of two dice tell how likely each pair of faces is
(`toldTwo_injective`). So a step can take these chances and rearrange them. With the faces numbered
from nought to four, the pair `i, j` takes its chance from the pair `2 j - i, 2 i - j`, counted
round five (`Worlds.roundFive`). Done twice this is `j, i`.
-/

namespace HalfATrade.AnyNumber.CanBe

open HalfATrade.Worlds

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-! ## A question for each face but one -/

/-- *Is it this face?* The face `none` says no to all questions. -/
def isIt (q : Q) (f : Option Q) : Bool := decide (f = some q)

omit [Fintype Q] in
theorem isIt_some (p q : Q) : isIt p (some q) = decide (q = p) := by
  simp [isIt]

omit [Fintype Q] in
theorem isIt_none (p : Q) : isIt p none = false := by
  simp [isIt]

theorem toldTwo_yes_yes (P : Option Q → Option Q → ℝ) (p q : Q) :
    toldTwo isIt P p true q true = P (some p) (some q) := by
  simp [toldTwo, isIt]

theorem toldTwo_yes (P : Option Q → Option Q → ℝ) (p q : Q) :
    toldTwo isIt P p true q true + toldTwo isIt P p true q false = ∑ g, P (some p) g := by
  simp only [toldTwo, isIt, decide_eq_true_eq, decide_eq_false_iff_not, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (some p) (fun f _ hf => by simp [hf]) (by simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g = some q <;> simp [h]

theorem toldTwo_yes' (P : Option Q → Option Q → ℝ) (p q : Q) :
    toldTwo isIt P p true q true + toldTwo isIt P p false q true = ∑ f, P f (some q) := by
  simp only [toldTwo, isIt, decide_eq_true_eq, decide_eq_false_iff_not, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (some q) (fun g _ hg => by simp [hg]) (by simp)]
  by_cases h : f = some p <;> simp [h]

/-- **The chances of two dice tell how likely each pair of faces is,** if there is a question. -/
theorem toldTwo_injective [Nonempty Q] {P P' : Option Q → Option Q → ℝ}
    (h : toldTwo isIt P = toldTwo isIt P') : P = P' := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have h1 : ∀ p q, P (some p) (some q) = P' (some p) (some q) := by
    intro p q
    rw [← toldTwo_yes_yes P, h, toldTwo_yes_yes]
  have h2 : ∀ p, P (some p) none = P' (some p) none := by
    intro p
    have e := toldTwo_yes P p q₀
    rw [h, toldTwo_yes, Fintype.sum_option, Fintype.sum_option] at e
    simp only [h1] at e
    linarith
  have h3 : ∀ q, P none (some q) = P' none (some q) := by
    intro q
    have e := toldTwo_yes' P q₀ q
    rw [h, toldTwo_yes', Fintype.sum_option, Fintype.sum_option] at e
    simp only [h1] at e
    linarith
  have h4 : P none none = P' none none := by
    have e := sum_toldTwo isIt P q₀ q₀
    rw [h, sum_toldTwo] at e
    simp only [Fintype.sum_option, h1, h2, h3] at e
    linarith
  funext f g
  rcases f with _ | p <;> rcases g with _ | q
  exacts [h4, h3 q, h2 p, h1 p q]

/-! ## The step -/

/-- **The step of two dice:** the pair of faces `f, g` takes its chance from the pair
`h f g, h g f`. (To chances that two dice cannot have it gives something, and nobody asks what.) -/
noncomputable def rearranged (h : Option Q → Option Q → Option Q) (s : Both Q) : Both Q :=
  toldTwo isIt fun f g => (Classical.epsilon fun P => toldTwo isIt P = s) (h f g) (h g f)

theorem rearranged_told [Nonempty Q] (h : Option Q → Option Q → Option Q)
    (P : Option Q → Option Q → ℝ) :
    rearranged h (toldTwo isIt P) = toldTwo isIt fun f g => P (h f g) (h g f) := by
  have h1 : toldTwo isIt (Classical.epsilon fun P' => toldTwo isIt P' = toldTwo isIt P) =
      toldTwo isIt P := Classical.epsilon_spec (p := fun P' => toldTwo isIt P' = toldTwo isIt P)
    ⟨P, rfl⟩
  rw [rearranged, toldTwo_injective h1]

/-- A rearrangement of the pairs that is the trade if done twice. -/
def around (h : Option Q → Option Q → Option Q) (ht : ∀ i j, h (h i j) (h j i) = j) :
    Equiv.Perm (Option Q × Option Q) where
  toFun p := (h p.1 p.2, h p.2 p.1)
  invFun p := (h p.2 p.1, h p.1 p.2)
  left_inv := fun ⟨i, j⟩ => by simp only [ht]
  right_inv := fun ⟨i, j⟩ => by simp only [ht]

theorem toldTwo_toss (c : ℝ) (P P' : Option Q → Option Q → ℝ) :
    toldTwo isIt (fun f g => c * P f g + (1 - c) * P' f g) =
      toss c (toldTwo isIt P) (toldTwo isIt P') := by
  funext p a q b
  simp only [toldTwo, toss, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by split_ifs <;> ring

theorem trade_told (P : Option Q → Option Q → ℝ) :
    trade (toldTwo isIt P) = toldTwo isIt fun f g => P g f := by
  funext p a q b
  simp only [trade, toldTwo]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by split_ifs <;> rfl

theorem own_told (r r' : Option Q → ℝ) :
    onTheirOwn (toldOne isIt r) (toldOne isIt r') = toldTwo isIt fun f g => r f * r' g := by
  funext p a q b
  simp only [onTheirOwn, toldOne, toldTwo, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by split_ifs <;> simp

/-! ## Worlds of dice -/

/-- **A world of dice:** `K n` holds the chances that the rows of faces of `n` dice can have. A step
rearranges the pairs of faces. -/
noncomputable def diceWith (K : (n : ℕ) → Set ((Fin n → Option Q) → ℝ))
    (h : Option Q → Option Q → Option Q) : Many Q where
  rows n := told isIt '' K n
  step := rearranged h

/-- The row of faces is `k₀` for sure. -/
def surely (k₀ : Fin n → Option Q) (k : Fin n → Option Q) : ℝ := if k = k₀ then 1 else 0

/-- What the chances of the rows of faces have to be so that the demands are met but for tosses and
for two alike. -/
structure GoodFaces (K : (n : ℕ) → Set ((Fin n → Option Q) → ℝ))
    (h : Option Q → Option Q → Option Q) : Prop where
  not_below : ∀ n, ∀ p ∈ K n, ∀ k, 0 ≤ p k
  add_up : ∀ n, ∀ p ∈ K n, ∑ k, p k = 1
  sure : ∀ f : Option Q, surely (fun _ => f) ∈ K 1
  more : ∀ n, ∀ p ∈ K n, ∀ r ∈ K 1,
    (fun k : Fin (n + 1) → Option Q => p (fun i => k i.castSucc) * r fun _ => k (Fin.last n)) ∈
      K (n + 1)
  heard : ∀ n, ∀ p ∈ K (n + 1), ∀ (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ), m ≠ 0 →
    ∑ k, ∑ f, (if isIt q f = b then p (Fin.insertNth (α := fun _ => Option Q) i f k) else 0) = m →
      (fun k => (∑ f, if isIt q f = b then
        p (Fin.insertNth (α := fun _ => Option Q) i f k) else 0) / m) ∈ K n
  twice : ∀ i j, h (h i j) (h j i) = j
  turn : ∀ n, ∀ p ∈ K n, ∀ i j, i ≠ j → (fun k => p (turnAt (around h twice) i j k)) ∈ K n

variable {K : (n : ℕ) → Set ((Fin n → Option Q) → ℝ)} {h : Option Q → Option Q → Option Q}

theorem mem_dice_one {x : Way Q} (hx : x ∈ (diceWith K h).one) :
    ∃ p ∈ K 1, x = toldOne isIt fun f => p fun _ => f := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, rowOfOne_injective ?_⟩
  rw [rowOfOne_toldOne]
  refine Eq.trans hpx.symm ?_
  congr 1
  funext k
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

theorem mem_dice_two {s : Both Q} (hs : s ∈ (diceWith K h).two) :
    ∃ p ∈ K 2, s = toldTwo isIt fun f g => p ![f, g] := by
  obtain ⟨p, hp, hps⟩ := hs
  refine ⟨p, hp, rowOfTwo_injective ?_⟩
  rw [rowOfTwo_toldTwo]
  refine Eq.trans hps.symm ?_
  congr 1
  funext k
  congr 1
  funext i
  fin_cases i <;> rfl

theorem dice_one_mem {p : (Fin 1 → Option Q) → ℝ} (hp : p ∈ K 1) :
    (toldOne isIt fun f => p fun _ => f) ∈ (diceWith K h).one := by
  refine ⟨p, hp, ?_⟩
  change told isIt p = rowOfOne (toldOne isIt fun f => p fun _ => f)
  rw [rowOfOne_toldOne]
  congr 1
  funext k
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

omit [Fintype Q] in
theorem surely_one (k₀ : Fin 1 → Option Q) (f : Option Q) :
    surely k₀ (fun _ => f) = if f = k₀ 0 then 1 else 0 := by
  simp only [surely, funext_iff, Fin.forall_fin_one]

theorem toldOne_surely (f₀ : Option Q) (q : Q) (b : Bool) :
    toldOne isIt (fun f => surely (n := 1) (fun _ => f₀) fun _ => f) q b =
      if isIt q f₀ = b then 1 else 0 := by
  simp only [toldOne, surely_one]
  rw [Finset.sum_eq_single f₀ (fun f _ hf => by simp [hf]) (by simp)]
  simp

/-- **What good faces give:** six of the eight demands, and of the number 1 that a step goes along
with the toss. -/
theorem goodFaces_meet [Nonempty Q] (hK : GoodFaces K h) :
    Asked (diceWith K h) 0 ∧ Asked (diceWith K h) 2 ∧ Asked (diceWith K h) 3 ∧
      Asked (diceWith K h) 4 ∧ Asked (diceWith K h) 5 ∧ Asked (diceWith K h) 6 ∧
        ∀ s ∈ (diceWith K h).two, ∀ t ∈ (diceWith K h).two, ∀ c, 0 ≤ c → c ≤ 1 →
          (diceWith K h).step (toss c s t) =
            toss c ((diceWith K h).step s) ((diceWith K h).step t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro n _ ⟨p, hp, rfl⟩
    exact chances_told isIt (hK.not_below n p hp) (hK.add_up n p hp)
  · intro q
    refine ⟨_, dice_one_mem (hK.sure (some q)), _, dice_one_mem (hK.sure none), fun e => ?_,
      fun p hp => ?_⟩
    · have e1 := congrFun e true
      rw [toldOne_surely, toldOne_surely, isIt_some, isIt_none] at e1
      simp at e1
    · funext b
      rw [toldOne_surely, toldOne_surely, isIt_some, isIt_none,
        decide_eq_false fun e => hp e.symm]
  · rintro n _ ⟨p, hp, rfl⟩ c hc
    obtain ⟨r, hr, rfl⟩ := mem_dice_one hc
    exact ⟨_, hK.more n p hp r hr, told_oneMore isIt p fun f => r fun _ => f⟩
  · rintro n _ ⟨p, hp, rfl⟩ i q b m hm hs
    have h1 := hs fun _ => q
    rw [andTheOneAt_told, sum_told] at h1
    refine ⟨_, hK.heard n p hp i q b m hm h1, ?_⟩
    rw [told_div, andTheOneAt_told]
  · rintro n _ ⟨p, hp, rfl⟩ i j hij
    refine ⟨_, hK.turn n p hp i j hij, ?_⟩
    exact (stepOfTwo_told isIt (around h hK.twice) (fun P _ => rearranged_told h P)
      (hK.not_below n p hp) hij).symm
  · intro s hs
    obtain ⟨p, -, rfl⟩ := mem_dice_two hs
    change rearranged h (rearranged h _) = _
    rw [rearranged_told, rearranged_told, trade_told]
    simp only [hK.twice]
  · intro s hs t ht c _ _
    obtain ⟨p, -, rfl⟩ := mem_dice_two hs
    obtain ⟨r, -, rfl⟩ := mem_dice_two ht
    change rearranged h _ = toss c (rearranged h _) (rearranged h _)
    rw [← toldTwo_toss, rearranged_told, rearranged_told, rearranged_told, ← toldTwo_toss]

/-! ## All chances for the faces -/

/-- All chances that `n` dice can have. -/
def allFaces (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) : Set ((Fin n → Option Q) → ℝ) :=
  {p | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1}

omit [DecidableEq Q] in
theorem sum_one_face (r : (Fin 1 → Option Q) → ℝ) : ∑ f, r (fun _ => f) = ∑ k, r k :=
  (Equiv.funUnique (Fin 1) (Option Q)).symm.sum_comp r

theorem surely_mem (k₀ : Fin n → Option Q) : surely k₀ ∈ allFaces Q n := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [surely]
    split_ifs <;> norm_num
  · simp [surely]

theorem allFaces_good (ht : ∀ i j, h (h i j) (h j i) = j) : GoodFaces (allFaces Q) h where
  not_below _ _ hp := hp.1
  add_up _ _ hp := hp.2
  sure _ := surely_mem _
  more n p hp r hr := by
    refine ⟨fun k => mul_nonneg (hp.1 _) (hr.1 _), ?_⟩
    rw [← (Fin.insertNthEquiv (fun _ => Option Q) (Fin.last n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_last', Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.sum_comm, ← Finset.sum_mul_sum, sum_one_face, hp.2, hr.2, one_mul]
  heard n p hp i q b m hm hs := by
    have h0 : ∀ k, 0 ≤ ∑ f, if isIt q f = b then
        p (Fin.insertNth (α := fun _ => Option Q) i f k) else 0 := fun k =>
      Finset.sum_nonneg fun f _ => by
        split_ifs
        exacts [hp.1 _, le_rfl]
    have hm0 : 0 ≤ m := by
      rw [← hs]
      exact Finset.sum_nonneg fun k _ => h0 k
    exact ⟨fun k => div_nonneg (h0 k) hm0, by rw [← Finset.sum_div, hs, div_self hm]⟩
  twice := ht
  turn n p hp i j hij := by
    refine ⟨fun k => hp.1 _, ?_⟩
    rw [← hp.2]
    exact Equiv.sum_comp (turnEquiv (around h ht) hij) p

/-- **Dice with five faces,** all chances, and a step that rearranges the pairs of faces. -/
noncomputable def dice : Many (Fin 4) := diceWith (allFaces (Fin 4)) roundFive

/-- **Without 7.** Take dice with five faces and four questions, each of which asks for one face.
Let the faces of any number of dice come in all chances, and let a step rearrange the pairs of
faces, so that two steps are the trade. Then all eight demands are met but the number 7, *nothing to
trade, nothing happens*, and this one is not. -/
theorem dice_meets (j : Fin 8) : Asked dice j ↔ j ≠ 7 := by
  obtain ⟨h0, h2, h3, h4, h5, h6, h1⟩ :=
    goodFaces_meet (allFaces_good (Q := Fin 4) roundFive_pairing.twice)
  constructor
  · rintro h rfl
    -- a die that shows one of two faces, at even odds
    obtain ⟨r, hr⟩ : ∃ r : Option (Fin 4) → ℝ,
        r = fun f => if f = none ∨ f = some 0 then 1 / 2 else 0 := ⟨_, rfl⟩
    have hp : (fun k : Fin 1 → Option (Fin 4) => r (k 0)) ∈ allFaces (Fin 4) 1 := by
      refine ⟨fun k => ?_, ?_⟩
      · simp only [hr]
        split_ifs <;> norm_num
      · rw [← sum_one_face, hr]
        simp only [Fintype.sum_option, Fin.sum_univ_four]
        norm_num
    have h7 := h _ (dice_one_mem hp)
    change rearranged roundFive _ = _ at h7
    rw [own_told, rearranged_told] at h7
    have h8 := congrFun (congrFun (toldTwo_injective h7) (some 3)) (some 1)
    have e1 : roundFive (some 3) (some 1) = none := by decide
    have e2 : roundFive (some 1) (some 3) = some 0 := by decide
    simp only [e1, e2, hr] at h8
    norm_num at h8
  · intro hj
    fin_cases j
    · exact h0
    · refine ⟨?_, h1⟩
      rintro n _ ⟨p, hp, rfl⟩ _ ⟨r, hr, rfl⟩ c hc hc'
      refine ⟨fun k => c * p k + (1 - c) * r k, ⟨fun k => ?_, ?_⟩, told_toss isIt c p r⟩
      · exact add_nonneg (mul_nonneg hc (hp.1 k)) (mul_nonneg (sub_nonneg.mpr hc') (hr.1 k))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hr.2]
        ring
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact absurd rfl hj

/-! ## Sure faces -/

/-- Each of `n` dice shows one of its faces for sure. -/
def sureFaces (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) : Set ((Fin n → Option Q) → ℝ) :=
  Set.range surely

omit [Fintype Q] in
theorem surely_more (k₀ : Fin n → Option Q) (l₀ : Fin 1 → Option Q) :
    (fun k : Fin (n + 1) → Option Q =>
      surely k₀ (fun i => k i.castSucc) * surely l₀ fun _ => k (Fin.last n)) =
        surely (Fin.snoc (α := fun _ => Option Q) k₀ (l₀ 0)) := by
  funext k
  have h : k = Fin.snoc (α := fun _ => Option Q) k₀ (l₀ 0) ↔
      (fun i : Fin n => k i.castSucc) = k₀ ∧ (fun _ => k (Fin.last n)) = l₀ := by
    simp only [funext_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    simp
  simp only [surely, h, ite_and]
  split_ifs <;> simp

theorem surely_heard (k₀ : Fin (n + 1) → Option Q) (i : Fin (n + 1)) (q : Q) (b : Bool)
    (k : Fin n → Option Q) :
    ∑ f, (if isIt q f = b then surely k₀ (Fin.insertNth (α := fun _ => Option Q) i f k) else 0) =
      if isIt q (k₀ i) = b then surely (fun j => k₀ (i.succAbove j)) k else 0 := by
  have h1 : ∀ f, surely k₀ (Fin.insertNth (α := fun _ => Option Q) i f k) =
      if f = k₀ i then surely (fun j => k₀ (i.succAbove j)) k else 0 := by
    intro f
    simp only [surely, Fin.insertNth_eq_iff, ite_and]
    rfl
  simp only [h1]
  rw [Finset.sum_eq_single (k₀ i) (fun f _ hf => by simp [hf]) (by simp)]
  simp

theorem sureFaces_good (ht : ∀ i j, h (h i j) (h j i) = j) : GoodFaces (sureFaces Q) h where
  not_below := by
    rintro n _ ⟨k₀, rfl⟩
    exact (surely_mem k₀).1
  add_up := by
    rintro n _ ⟨k₀, rfl⟩
    exact (surely_mem k₀).2
  sure f := ⟨_, rfl⟩
  more := by
    rintro n _ ⟨k₀, rfl⟩ _ ⟨l₀, rfl⟩
    exact ⟨_, (surely_more k₀ l₀).symm⟩
  heard := by
    rintro n _ ⟨k₀, rfl⟩ i q b m hm hs
    simp only [surely_heard] at hs ⊢
    by_cases hb : isIt q (k₀ i) = b
    · simp only [hb, ite_true] at hs ⊢
      rw [(surely_mem _).2] at hs
      subst hs
      exact ⟨_, funext fun k => (div_one _).symm⟩
    · simp only [hb, ite_false, Finset.sum_const_zero] at hs
      exact absurd hs.symm hm
  twice := ht
  turn := by
    rintro n _ ⟨k₀, rfl⟩ i j hij
    refine ⟨(turnEquiv (around h ht) hij).symm k₀, funext fun k => ?_⟩
    simp only [surely]
    congr 1
    exact propext (Equiv.eq_symm_apply (turnEquiv (around h ht) hij))

/-- **Dice with five faces that are sure,** and a step that rearranges the pairs of faces. -/
noncomputable def sure : Many (Fin 4) := diceWith (sureFaces (Fin 4)) roundFive

/-- In the world of sure faces a step goes along with the toss, though the toss is no way there. -/
theorem sure_along : ∀ s ∈ sure.two, ∀ t ∈ sure.two, ∀ c, 0 ≤ c → c ≤ 1 →
    sure.step (toss c s t) = toss c (sure.step s) (sure.step t) :=
  (goodFaces_meet (sureFaces_good (Q := Fin 4) roundFive_pairing.twice)).2.2.2.2.2.2

/-- **Without 1.** Take dice with five faces and four questions, each of which asks for one face.
Let each of any number of dice show one of its faces for sure, and let a step rearrange the pairs of
faces, so that two steps are the trade and a pair of the same faces stays. Then all eight demands
are met but the number 1, *tosses*, and this one is not. -/
theorem sure_meets (j : Fin 8) : Asked sure j ↔ j ≠ 1 := by
  obtain ⟨h0, h2, h3, h4, h5, h6, h1⟩ :=
    goodFaces_meet (sureFaces_good (Q := Fin 4) roundFive_pairing.twice)
  constructor
  · rintro h rfl
    have h7 := h.1 1 _ ⟨_, ⟨fun _ => some 0, rfl⟩, rfl⟩ _ ⟨_, ⟨fun _ => none, rfl⟩, rfl⟩ (1 / 2)
      (by norm_num) (by norm_num)
    obtain ⟨_, ⟨k₀, rfl⟩, h8⟩ := h7
    rw [← told_toss] at h8
    have h9 := congrFun (congrFun h8 fun _ => 0) fun _ => true
    simp only [told] at h9
    rw [← sum_one_face, ← sum_one_face] at h9
    have e : ∀ f : Option (Fin 4), shows isIt (fun _ : Fin 1 => (0 : Fin 4)) (fun _ => f) =
        (fun _ => true) ↔ f = some 0 := by
      intro f
      simp [funext_iff, shows, isIt]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true, surely_one] at h9
    by_cases h10 : some 0 = k₀ 0
    · rw [ite_eq_left h10] at h9
      norm_num at h9
    · rw [ite_eq_right h10] at h9
      norm_num at h9
  · intro hj
    fin_cases j
    · exact h0
    · exact absurd rfl hj
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · intro x hx
      obtain ⟨_, ⟨k₀, rfl⟩, rfl⟩ := mem_dice_one hx
      change rearranged roundFive _ = _
      rw [own_told, rearranged_told]
      congr 1
      funext f g
      have e1 : ∀ i : Option (Fin 4), roundFive i i = i := by decide
      have e2 : ∀ i j, roundFive (roundFive i j) (roundFive j i) = j := roundFive_pairing.twice
      have h8 : (roundFive f g = k₀ 0 ∧ roundFive g f = k₀ 0) ↔ (f = k₀ 0 ∧ g = k₀ 0) := by
        constructor
        · rintro ⟨a1, a2⟩
          have b1 := e2 f g
          have b2 := e2 g f
          rw [a1, a2, e1] at b1 b2
          exact ⟨b2.symm, b1.symm⟩
        · rintro ⟨rfl, a2⟩
          rw [a2, e1]
          exact ⟨rfl, rfl⟩
      have h9 : ∀ (A B : Prop) [Decidable A] [Decidable B],
          (if A then (1 : ℝ) else 0) * (if B then 1 else 0) = if A ∧ B then 1 else 0 := by
        intro A B _ _
        split_ifs <;> simp_all
      rw [surely_one, surely_one, surely_one, surely_one, h9, h9]
      simp only [h8]

end HalfATrade.AnyNumber.CanBe
