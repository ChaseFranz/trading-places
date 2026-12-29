import TradingPlaces.Proof.AnyNumberWordsForTwo

/-! A check: **dice with four faces, any number of them.** Part one: their rows of answers, and the step.
Questions: are you 0, are you 1, are you 2. The step moves the pair of faces round:
(0,1) (2,3) (1,0) (3,2), and likewise for the two other ways to split the four faces into two pairs; equal faces stay. -/

namespace HalfATrade.Reader.Die

open Finset

/-- What a die with the face `c` up says to the question `q`. -/
def ans (c : Fin 4) (q : Fin 3) (a : Bool) : ℝ := if decide (c = q.castSucc) = a then 1 else 0

theorem ans_nonneg (c : Fin 4) (q : Fin 3) (a : Bool) : 0 ≤ ans c q a := by
  unfold ans; split_ifs <;> norm_num

theorem ans_sum (c : Fin 4) (q : Fin 3) : ∑ b, ans c q b = 1 := by
  rw [Fintype.sum_bool]
  unfold ans
  by_cases h : c = q.castSucc <;> simp [h]

/-- The step on faces. -/
def go : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(0, 0), (2, 3), (3, 1), (1, 2)], ![(3, 2), (1, 1), (3, 0), (0, 2)],
    ![(1, 3), (0, 3), (2, 2), (1, 0)], ![(2, 1), (2, 0), (0, 1), (3, 3)]]

theorem go_twice : ∀ c d, go (go c d).1 (go c d).2 = (d, c) := by decide
theorem go_alike : ∀ c, go c c = (c, c) := by decide

/-- How much weight a way of one gives to the face `e`: read off from the chances. -/
def face (e : Fin 4) (x : Way (Fin 3)) : ℝ :=
  (![x 0 true, x 1 true, x 2 true, x 0 true + x 0 false - (x 0 true + x 1 true + x 2 true)] : Fin 4 → ℝ) e

theorem face_ans : ∀ e c, face e (ans c) = if e = c then 1 else 0 := by
  intro e c
  fin_cases e <;> fin_cases c <;> simp [face, ans, Fin.ext_iff]

theorem face_sum {γ : Type*} [Fintype γ] (e : Fin 4) (G : γ → ℝ) (F : γ → Way (Fin 3)) :
    face e (fun p a => ∑ c, G c * F c p a) = ∑ c, G c * face e (F c) := by
  fin_cases e <;> simp [face, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]

/-- **The step of two dice,** read off from their table. It is a linear rule for all tables. -/
def step (s : Both (Fin 3)) : Both (Fin 3) := fun p a q b =>
  ∑ g : Fin 4 × Fin 4, face g.1 (fun p a => face g.2 (fun q b => s p a q b)) *
    (ans (go g.1 g.2).1 p a * ans (go g.1 g.2).2 q b)

/-- On a mixture of pairs of faces the step moves each pair. -/
theorem step_sum {γ : Type*} [Fintype γ] (G : γ → ℝ) (u v : γ → Fin 4) :
    step (fun p a q b => ∑ c, G c * (ans (u c) p a * ans (v c) q b)) =
      fun p a q b => ∑ c, G c * (ans (go (u c) (v c)).1 p a * ans (go (u c) (v c)).2 q b) := by
  have h1 : ∀ g : Fin 4 × Fin 4, face g.1 (fun p a => face g.2 (fun q b =>
      ∑ c, G c * (ans (u c) p a * ans (v c) q b))) = ∑ c, G c * if g = (u c, v c) then 1 else 0 := by
    intro g
    have e1 : (fun p a => face g.2 (fun q b => ∑ c, G c * (ans (u c) p a * ans (v c) q b))) =
        fun p a => ∑ c, (G c * if g.2 = v c then 1 else 0) * ans (u c) p a := by
      funext p a
      have e2 : (fun (q : Fin 3) (b : Bool) => ∑ c, G c * (ans (u c) p a * ans (v c) q b)) =
          fun q b => ∑ c, (G c * ans (u c) p a) * ans (v c) q b := by
        funext q b
        exact sum_congr rfl fun c _ => by ring
      rw [e2, face_sum]
      exact sum_congr rfl fun c _ => by rw [face_ans]; ring
    rw [e1, face_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [face_ans]
    rcases g with ⟨g1, g2⟩
    by_cases a1 : g1 = u c <;> by_cases a2 : g2 = v c <;> simp [a1, a2]
  funext p a q b
  simp only [step, h1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single (u c, v c)]
  · simp
  · intro g _ hg
    simp [hg]
  · intro h
    exact absurd (mem_univ _) h

theorem step_nought : step (fun _ _ _ _ => 0) = fun _ _ _ _ => 0 := by
  have h := step_sum (γ := Fin 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  simpa using h

/-- The table of `n` dice that lie in the way `c`. -/
def sure {n : ℕ} (c : Fin n → Fin 4) : Row (Fin 3) n := fun x a => ∏ i, ans (c i) (x i) (a i)

/-- The table of `n` dice with the odds `μ`. -/
def rowOf {n : ℕ} {γ : Type*} [Fintype γ] (μ : γ → ℝ) (f : γ → Fin n → Fin 4) : Row (Fin 3) n :=
  fun x a => ∑ c, μ c * sure (f c) x a

theorem sure_chances {n : ℕ} (c : Fin n → Fin 4) : ChancesOfRow (sure c) where
  not_below x a := prod_nonneg fun i _ => ans_nonneg _ _ _
  add_up x := by
    have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun i b => ans (c i) (x i) b)
    simp only [ans_sum, prod_const_one, Fintype.piFinset_univ] at h
    exact h.symm
  others_by_themselves i x a q := by
    have key : ∀ (y : Fin n → Fin 3) b, sure c (Function.update y i q) (Function.update a i b) =
        ans (c i) q b * ∏ k ∈ univ.erase i, ans (c k) (y k) (a k) := by
      intro y b
      unfold sure
      rw [← mul_prod_erase univ _ (mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hk), Function.update_of_ne (ne_of_mem_erase hk)]
    have key' : ∀ b, sure c x (Function.update a i b) =
        ans (c i) (x i) b * ∏ k ∈ univ.erase i, ans (c k) (x k) (a k) := by
      intro b
      have h := key x b
      unfold sure
      rw [← mul_prod_erase univ _ (mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    simp only [key, key', ← sum_mul, ans_sum]

theorem rowOf_chances {n : ℕ} {γ : Type*} [Fintype γ] {μ : γ → ℝ} (h0 : ∀ c, 0 ≤ μ c) (h1 : ∑ c, μ c = 1)
    (f : γ → Fin n → Fin 4) : ChancesOfRow (rowOf μ f) where
  not_below x a := sum_nonneg fun c _ => mul_nonneg (h0 c) ((sure_chances _).not_below x a)
  add_up x := by
    unfold rowOf
    rw [sum_comm]
    simp only [← mul_sum, (sure_chances _).add_up, mul_one, h1]
  others_by_themselves i x a q := by
    unfold rowOf
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun b c => μ c * sure (f c) x (Function.update a i b))]
    simp only [← mul_sum, (sure_chances _).others_by_themselves i x a q]

end HalfATrade.Reader.Die
