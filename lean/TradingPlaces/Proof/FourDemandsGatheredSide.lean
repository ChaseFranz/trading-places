import TradingPlaces.Proof.FourDemandsGatheredParts

/-!
# Four demands are enough: two groups side by side (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Some things are in one way and some others in another, and neither tells anything of the other. If
both ways can come about, so can the two side by side: first make the one, then the other. Here
this is proved for any places. The things of the one group stand at the places `f 0`, `f 1` and so
on, those of the other at `g 0`, `g 1` and so on, and `Fill f g` says that each place is taken just
once.

What is proved here, in plain words:

* `side_by_side_comes_about`: if two rows come about, and in both all chances add up to one, then
  the two side by side come about, at any places that fill the row.
* `numbered_anew`: what comes about still comes about if the things are given other numbers.
* `one_more_comes_about`: any way of some things that comes about goes with any way of one more
  that comes about, each on its own.

The way: by induction on the rules by which the one comes about, with the other one left as it is.
This is done twice, the second time with the two groups the other way round. If in the one group
one more thing is asked, it is put at a new first place.
-/

namespace HalfATrade

open AnyNumber

variable {Q : Type*} {K : KindOfThing Q}

/-- **Side by side.** Some things, at the places `f`, are in the way `w`, and others, at the places
`g`, in the way `u`, and neither tells anything of the other. -/
def sideBySide {n m k : ℕ} (f : Fin n → Fin k) (g : Fin m → Fin k) (w : Row Q n) (u : Row Q m) :
    Row Q k :=
  fun y a => w (fun i => y (f i)) (fun i => a (f i)) * u (fun j => y (g j)) fun j => a (g j)

/-- The places `f` and `g` fill a row, each place once. -/
def Fill {n m k : ℕ} (f : Fin n → Fin k) (g : Fin m → Fin k) : Prop :=
  Function.Bijective (Sum.elim f g)

section Places

variable {n m k : ℕ} {f : Fin n → Fin k} {g : Fin m → Fin k}

theorem Fill.comm (h : Fill f g) : Fill g f := by
  have e : Sum.elim g f = Sum.elim f g ∘ Sum.swap := by
    funext s
    cases s <;> rfl
  rw [Fill, e]
  exact h.comp (Equiv.sumComm (Fin m) (Fin n)).bijective

theorem Fill.left (h : Fill f g) : Function.Injective f := fun i j hij => by
  have h1 := h.1 (a₁ := Sum.inl i) (a₂ := Sum.inl j) hij
  exact Sum.inl_injective h1

theorem Fill.right (h : Fill f g) : Function.Injective g := h.comm.left

theorem Fill.ne (h : Fill f g) (i : Fin n) (j : Fin m) : f i ≠ g j := fun hij => by
  have h1 := h.1 (a₁ := Sum.inl i) (a₂ := Sum.inr j) hij
  cases h1

theorem Fill.card (h : Fill f g) : n + m = k := by
  have h1 := Fintype.card_of_bijective h
  simpa using h1

/-- One more thing is put at a new first place. -/
theorem Fill.oneMore (h : Fill f g) (i : Fin (n + 1)) :
    Fill (Fin.insertNth (α := fun _ => Fin (k + 1)) i 0 fun j => (f j).succ)
      fun j => (g j).succ := by
  rw [Fill, Fintype.bijective_iff_injective_and_card]
  constructor
  · refine Function.Injective.sumElim ?_ ?_ ?_
    · intro a b hab
      rcases Fin.eq_self_or_eq_succAbove i a with ha | ⟨a', ha⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove i b with hb | ⟨b', hb⟩
      · rw [ha, hb]
      · rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact absurd hab.symm (Fin.succ_ne_zero _)
      · rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact absurd hab (Fin.succ_ne_zero _)
      · rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hab
        rw [ha, hb, h.left (Fin.succ_injective _ hab)]
    · exact fun a b hab => h.right (Fin.succ_injective _ hab)
    · intro a b
      rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨a', rfl⟩
      · rw [Fin.insertNth_apply_same]
        exact (Fin.succ_ne_zero _).symm
      · rw [Fin.insertNth_apply_succAbove]
        exact fun hab => h.ne a' b (Fin.succ_injective _ hab)
  · have h1 := h.card
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega

namespace Gather

/-- Two groups side by side, the other way round. -/
theorem sideBySide_comm (f : Fin n → Fin k) (g : Fin m → Fin k) (w : Row Q n) (u : Row Q m) :
    sideBySide f g w u = sideBySide g f u w := by
  funext y a
  exact mul_comm _ _

/-- The chances of two groups side by side: the sum is the product of the two sums. -/
theorem sum_sideBySide (h : Fill f g) (w : Row Q n) (u : Row Q m) (y : Fin k → Q) :
    ∑ a, sideBySide f g w u y a =
      (∑ a, w (fun i => y (f i)) a) * ∑ a, u (fun j => y (g j)) a := by
  let e : (Fin k → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) :=
    ((Equiv.ofBijective _ h).arrowCongr (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool)
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun a => rfl

/-- Things that are each on their own, side by side with others that are each on their own. -/
theorem apart_sideBySide (h : Fill f g) (x : Fin n → Way Q) (x' : Fin m → Way Q) :
    sideBySide f g (allApart x) (allApart x') =
      allApart fun l => Sum.elim x x' ((Equiv.ofBijective _ h).symm l) := by
  funext y a
  rw [allApart, ← (Equiv.ofBijective _ h).prod_comp, Fintype.prod_sum_type]
  simp only [sideBySide, allApart, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Two places of the one group are filled anew: what the one group reads. -/
theorem read_same {γ : Type*} (h : Fill f g) (i j : Fin n) (z : Fin k → γ) (c d : γ) :
    (fun l => Function.update (Function.update z (f i) c) (f j) d (f l)) =
      Function.update (Function.update (fun l => z (f l)) i c) j d := by
  have e2 := Function.update_comp_eq_of_injective (Function.update z (f i) c) h.left j d
  have e3 := Function.update_comp_eq_of_injective z h.left i c
  rw [e3] at e2
  exact e2

/-- Two places of the one group are filled anew: the other group reads what was there. -/
theorem read_other {γ : Type*} (h : Fill f g) (i j : Fin n) (z : Fin k → γ) (c d : γ) :
    (fun l => Function.update (Function.update z (f i) c) (f j) d (g l)) = fun l => z (g l) := by
  funext l
  rw [Function.update_of_ne (h.ne j l).symm, Function.update_of_ne (h.ne i l).symm]

/-- A step of two of the one group goes along with putting another group beside it. -/
theorem step_sideBySide (h : Fill f g) (T : Both Q →ₗ[ℝ] Both Q) (i j : Fin n) (w : Row Q n)
    (u : Row Q m) : sideBySide f g (stepAmong T i j w) u =
      stepAmong T (f i) (f j) (sideBySide f g w u) := by
  funext y a
  have e5 : theTwoAt (sideBySide f g w u) (f i) (f j) y a =
      u (fun l => y (g l)) (fun l => a (g l)) •
        theTwoAt w i j (fun l => y (f l)) fun l => a (f l) := by
    funext p b q d
    simp only [theTwoAt, sideBySide, Pi.smul_apply, smul_eq_mul]
    rw [read_same h i j y p q, read_same h i j a b d, read_other h i j y p q,
      read_other h i j a b d, mul_comm]
  simp only [stepAmong, e5, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [sideBySide, stepAmong]
  rw [mul_comm]

/-- A new first place is filled: what the one group reads, with the new one at `i`. -/
theorem read_new {γ : Type*} (i : Fin (n + 1)) (f : Fin n → Fin k) (c : γ) (z : Fin k → γ) :
    (fun l => Fin.insertNth (α := fun _ => γ) 0 c z
      (Fin.insertNth (α := fun _ => Fin (k + 1)) i 0 (fun j => (f j).succ) l)) =
        Fin.insertNth (α := fun _ => γ) i c fun l => z (f l) := by
  funext l
  rcases Fin.eq_self_or_eq_succAbove i l with hl | ⟨l', hl⟩
  · rw [hl, Fin.insertNth_apply_same, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [hl, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, Fin.insertNth_zero',
      Fin.cons_succ]

/-- A new first place is filled: the other group reads what was there. -/
theorem read_old {γ : Type*} (g : Fin m → Fin k) (c : γ) (z : Fin k → γ) :
    (fun l => Fin.insertNth (α := fun _ => γ) 0 c z (g l).succ) = fun l => z (g l) := by
  funext l
  rw [Fin.insertNth_zero', Fin.cons_succ]

/-- One more of the one group answers. This goes along with putting another group beside it. -/
theorem heard_sideBySide (i : Fin (n + 1)) (q : Q) (b : Bool) (f : Fin n → Fin k)
    (g : Fin m → Fin k) (w : Row Q (n + 1)) (u : Row Q m) :
    andTheOneAt 0 (sideBySide (Fin.insertNth (α := fun _ => Fin (k + 1)) i 0 fun j => (f j).succ)
      (fun j => (g j).succ) w u) q b = sideBySide f g (andTheOneAt i w q b) u := by
  funext y a
  simp only [andTheOneAt, sideBySide, read_new, read_old]

end Gather

end Places

namespace Gather

/-- One group comes about while another one, `u`, stands beside it. Conditions: the chances of `u`
add up to one, and `u` can stand beside things that are each on their own. -/
theorem beside_comes_about {m : ℕ} {u : Row Q m} (hu : ∀ y, ∑ a, u y a = 1)
    (h0 : ∀ {n k : ℕ} (x : Fin n → Way Q), (∀ i, x i ∈ K.ways) → ∀ (f : Fin n → Fin k)
      (g : Fin m → Fin k), Fill f g → ComesAbout K k (sideBySide f g (allApart x) u))
    {n : ℕ} {w : Row Q n} (hw : ComesAbout K n w) :
    ∀ {k : ℕ} (f : Fin n → Fin k) (g : Fin m → Fin k), Fill f g →
      ComesAbout K k (sideBySide f g w u) := by
  induction hw with
  | apart x hx => exact fun f g h => h0 x hx f g h
  | step i j hij _ ih =>
    intro k f g h
    rw [step_sideBySide h]
    exact .step _ _ (h.left.ne hij) (ih f g h)
  | @toss n w v c hc hc' _ _ ih1 ih2 =>
    intro k f g h
    have e : sideBySide f g (tossRow c w v) u =
        tossRow c (sideBySide f g w u) (sideBySide f g v u) := by
      funext y a
      simp only [sideBySide, tossRow]
      ring
    rw [e]
    exact .toss c hc hc' (ih1 f g h) (ih2 f g h)
  | @heard n w i q b r hr _ hs ih =>
    intro k f g h
    have h1 := ComesAbout.heard 0 q b r hr (ih _ _ (h.oneMore i)) (by
      intro y
      rw [heard_sideBySide, sum_sideBySide h, hs, hu, mul_one])
    rw [heard_sideBySide] at h1
    have e : sideBySide f g (fun x a => andTheOneAt i w q b x a / r) u =
        fun y a => sideBySide f g (andTheOneAt i w q b) u y a / r := by
      funext y a
      simp only [sideBySide]
      ring
    rw [e]
    exact h1

/-- **Two groups side by side come about,** if each of them does. Conditions: in each row that
comes about the chances add up to one, and the places of the two groups fill the row, each place
once. -/
theorem side_by_side_comes_about
    (h1 : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ∀ y, ∑ a, w y a = 1)
    {n m k : ℕ} {w : Row Q n} {u : Row Q m} (hw : ComesAbout K n w) (hu : ComesAbout K m u)
    (f : Fin n → Fin k) (g : Fin m → Fin k) (h : Fill f g) :
    ComesAbout K k (sideBySide f g w u) := by
  refine beside_comes_about (h1 m u hu) (fun {n k} x hx f g h => ?_) hw f g h
  rw [sideBySide_comm]
  refine beside_comes_about (h1 n _ (.apart x hx)) (fun {n' k'} x' hx' f' g' h' => ?_) hu g f h.comm
  rw [apart_sideBySide h']
  refine .apart _ fun l => ?_
  cases (Equiv.ofBijective _ h').symm l with
  | inl i => exact hx' i
  | inr j => exact hx j

/-- **Other numbers.** What comes about still comes about if the things are given other numbers.
Condition: in each row that comes about the chances add up to one. -/
theorem numbered_anew (h1 : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ∀ y, ∑ a, w y a = 1)
    {n k : ℕ} {w : Row Q n} (hw : ComesAbout K n w) (e : Fin n ≃ Fin k) :
    ComesAbout K k fun y a => w (fun i => y (e i)) fun i => a (e i) := by
  have h2 : Fill (fun i => e i) (Fin.elim0 : Fin 0 → Fin k) := by
    constructor
    · refine Function.Injective.sumElim e.injective (fun i => i.elim0) fun _ j => j.elim0
    · intro l
      exact ⟨.inl (e.symm l), e.apply_symm_apply l⟩
  have h3 := side_by_side_comes_about h1 hw
    (.apart (K := K) (fun i : Fin 0 => i.elim0) fun i => i.elim0) _ _ h2
  have e1 : (sideBySide (fun i => e i) Fin.elim0 w (allApart fun i : Fin 0 => i.elim0) : Row Q k) =
      fun y a => w (fun i => y (e i)) fun i => a (e i) := by
    funext y a
    simp [sideBySide, allApart]
  rwa [e1] at h3

/-- **One more, on its own.** Any way of some things that comes about goes with any way of one more
that comes about. Condition: in each row that comes about the chances add up to one. -/
theorem one_more_comes_about (h1 : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ∀ y, ∑ a, w y a = 1)
    {n : ℕ} {w : Row Q n} (hw : ComesAbout K n w) {c : Way Q} (hc : ComesAbout K 1 (rowOfOne c)) :
    ComesAbout K (n + 1) (oneMoreAlone w c) := by
  refine side_by_side_comes_about h1 hw hc Fin.castSucc (fun _ => Fin.last n) ?_
  rw [Fill, Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.Injective.sumElim (Fin.castSucc_injective n) (fun a b _ => Subsingleton.elim a b)
    fun a _ => (Fin.castSucc_lt_last a).ne, by simp⟩

end Gather

end HalfATrade
