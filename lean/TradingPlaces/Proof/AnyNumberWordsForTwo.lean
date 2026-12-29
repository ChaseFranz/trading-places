import TradingPlaces.Proof.AnyNumberWords

/-! A check: do the words for any number of things say, for one and for two, just what part 1 says? -/

namespace HalfATrade.Reader

variable {Q : Type*}

/-- The world of one and two things in a kind of thing of any number. -/
def asWorld (M : Many Q) : World Q := ⟨M.one, M.two, M.step⟩

theorem sum_one (f : Bool → ℝ) : ∑ a : Fin 1 → Bool, f (a 0) = f true + f false := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) (fun a => f (a 0)) f (fun a => rfl)]
  exact Fintype.sum_bool f

theorem sum_two (f : Bool → Bool → ℝ) :
    ∑ a : Fin 2 → Bool, f (a 0) (a 1) = f true true + f true false + (f false true + f false false) := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) (fun a => f (a 0) (a 1)) (fun p => f p.1 p.2) (fun a => rfl),
    Fintype.sum_prod_type]
  simp [Fintype.sum_bool]

theorem one_chances {x : Way Q} (h : ChancesOfRow (n := 1) fun y a => x (y 0) (a 0)) : ChancesOfOne x where
  not_below q a := h.not_below (fun _ => q) (fun _ => a)
  add_up q := by
    have h1 := h.add_up (fun _ => q)
    rwa [sum_one (fun a => x q a)] at h1

theorem two_chances {s : Both Q} (h : ChancesOfRow (n := 2) fun y a => s (y 0) (a 0) (y 1) (a 1)) :
    ChancesOfTwo s where
  not_below p a q b := h.not_below ![p, q] ![a, b]
  add_up p q := by
    have h1 := h.add_up ![p, q]
    have h2 := sum_two (fun a b => s p a q b)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  one_by_itself p a q r := by
    have h1 := h.others_by_themselves 1 ![p, r] ![a, true] q
    simp only [Fintype.sum_bool, Function.update_self, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true,
      Function.update_of_ne, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1
  other_by_itself q b p r := by
    have h1 := h.others_by_themselves 0 ![r, q] ![true, b] p
    simp only [Fintype.sum_bool, Function.update_self, ne_eq, Fin.isValue, one_ne_zero, not_false_eq_true,
      Function.update_of_ne, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1

/-- With two things there are no others, and a step of the two is the step. -/
theorem step_alone (M : Many Q) (f : Both Q → Both Q) {s : Both Q} (hs : ChancesOfTwo s) :
    stepOfTwo f 0 1 (fun y a => s (y 0) (a 0) (y 1) (a 1) : Row Q 2) = fun y a => f s (y 0) (a 0) (y 1) (a 1) := by
  have ht : ∀ (x : Fin 2 → Q) (a : Fin 2 → Bool),
      theTwoAt (fun y a => s (y 0) (a 0) (y 1) (a 1) : Row Q 2) 0 1 x a = s := by
    intro x a
    funext p b q d
    simp [theTwoAt]
  funext x a
  have ho : othersAnswer (fun y a => s (y 0) (a 0) (y 1) (a 1) : Row Q 2) 0 1 x a = 1 := by
    simp only [othersAnswer, ht, Fintype.sum_bool]
    have := hs.add_up (x 0) (x 1)
    linarith
  simp only [stepOfTwo, ho, ht, div_one, one_mul]

/-- **For one and two things the eight demands are those of part 1.** -/
theorem words_for_two (M : Many Q) (h : ∀ i, Asked M i) : ∀ i, i ≠ 8 → Demand (asWorld M) i := by
  have h0 : ∀ n, ∀ w ∈ M.rows n, ChancesOfRow w := h 0
  have c2 : ∀ s ∈ M.two, ChancesOfTwo s := fun s hs => two_chances (h0 2 _ hs)
  intro i hi
  fin_cases i
  · exact ⟨fun x hx => one_chances (h0 1 _ hx), c2⟩
  · exact ⟨fun x hx y hy c a b => (h 1).1 1 _ hx _ hy c a b,
      fun s hs t ht c a b => ⟨(h 1).1 2 _ hs _ ht c a b, (h 1).2 s hs t ht c a b⟩⟩
  · exact h 2
  · intro x hx y hy
    have h1 := (h 3 : ∀ n, ∀ w ∈ M.rows n, ∀ c ∈ M.one, oneMoreAlone w c ∈ M.rows (n + 1)) 1 _ hx y hy
    exact h1
  · intro s hs q b hne
    have hc := c2 s hs
    have h1 := (h 4 : ∀ n, ∀ w ∈ M.rows (n + 1), ∀ i q b m, m ≠ 0 → (∀ x, ∑ a, andTheOneAt i w q b x a = m) →
      (fun x a => andTheOneAt i w q b x a / m) ∈ M.rows n) 1 _ hs 1 q b (otherSays s q b) hne
    have e : ∀ x a, andTheOneAt (1 : Fin 2) (fun y a => s (y 0) (a 0) (y 1) (a 1) : Row Q 2) q b x a =
        s (x 0) (a 0) q b := by
      intro x a
      have e1 : (1 : Fin 2) = Fin.last 1 := rfl
      simp only [andTheOneAt, e1, Fin.insertNth_last']
      rfl
    simp only [e] at h1
    refine h1 fun x => ?_
    rw [sum_one (fun a => s (x 0) a q b)]
    exact hc.other_by_itself q b (x 0) q
  · intro s hs
    have h1 := (h 5 : ∀ n, ∀ w ∈ M.rows n, ∀ i j, i ≠ j → stepOfTwo M.step i j w ∈ M.rows n) 2 _ hs 0 1 (by decide)
    rw [step_alone M M.step (c2 s hs)] at h1
    exact h1
  · exact h 6
  · exact h 7
  · exact absurd rfl hi

/-- No things at all: there is just one way, and it is there as soon as there is a question. -/
theorem no_things [Nonempty Q] (M : Many Q) (h : ∀ i, Asked M i) : M.rows 0 = {fun _ _ => 1} := by
  have h0 : ∀ n, ∀ w ∈ M.rows n, ChancesOfRow w := h 0
  have only : ∀ w ∈ M.rows 0, w = fun _ _ => 1 := by
    intro w hw
    funext x a
    have h1 := (h0 0 w hw).add_up x
    rw [Fintype.sum_unique] at h1
    convert h1
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, -⟩ := (h 2 : ∀ q, ∃ x ∈ M.one, ∃ y ∈ M.one, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p) q
  have hc := one_chances (h0 1 _ hx)
  obtain ⟨b, hb⟩ : ∃ b, x q b ≠ 0 := by
    by_contra hn
    push Not at hn
    have := hc.add_up q
    rw [hn, hn] at this
    norm_num at this
  have h1 := (h 4 : ∀ n, ∀ w ∈ M.rows (n + 1), ∀ i q b m, m ≠ 0 → (∀ x, ∑ a, andTheOneAt i w q b x a = m) →
      (fun x a => andTheOneAt i w q b x a / m) ∈ M.rows n) 0 _ hx 0 q b (x q b) hb (fun y => by
        rw [Fintype.sum_unique]
        simp [andTheOneAt])
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, only⟩
  rwa [← only _ h1]

end HalfATrade.Reader
