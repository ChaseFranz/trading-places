import TradingPlaces.Proof.AnyNumberDieRows

/-! A check: **dice with four faces, any number of them.** Part two: seven of the eight demands. -/

namespace HalfATrade.Reader.Die

open Finset

/-- **Any number of dice with four faces,** with any odds, and the step that moves pairs of faces round. -/
noncomputable def dice : Many (Fin 3) where
  rows := fun n => {w | ∃ μ : (Fin n → Fin 4) → ℝ, (∀ c, 0 ≤ μ c) ∧ ∑ c, μ c = 1 ∧ rowOf μ id = w}
  step := step

theorem mem_rows {n : ℕ} {γ : Type*} [Fintype γ] {μ : γ → ℝ} (h0 : ∀ c, 0 ≤ μ c) (h1 : ∑ c, μ c = 1)
    (f : γ → Fin n → Fin 4) : rowOf μ f ∈ dice.rows n := by
  refine ⟨fun c' => ∑ g, if f g = c' then μ g else 0, fun c' => sum_nonneg fun g _ => ?_, ?_, ?_⟩
  · split_ifs
    · exact h0 g
    · exact le_rfl
  · rw [sum_comm]
    simpa using h1
  · funext x a
    simp only [rowOf, id, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    simp [ite_mul]

/-- One die, and a row of one die. -/
def oneDie : Fin 4 ≃ (Fin 1 → Fin 4) :=
  ⟨fun e _ => e, fun c => c 0, fun _ => rfl, fun c => by funext i; rw [Subsingleton.elim i 0]⟩

/-- The ways of one die are its odds. -/
theorem one_iff {x : Way (Fin 3)} : x ∈ dice.one ↔ ∃ ρ : Fin 4 → ℝ, (∀ e, 0 ≤ ρ e) ∧ ∑ e, ρ e = 1 ∧
    x = fun q a => ∑ e, ρ e * ans e q a := by
  constructor
  · rintro ⟨μ, h0, h1, h⟩
    refine ⟨fun e => μ (oneDie e), fun e => h0 _, ?_, ?_⟩
    · rw [← h1]
      exact Fintype.sum_equiv oneDie _ _ fun e => rfl
    · funext q a
      have h2 := congrFun (congrFun h fun _ => q) fun _ => a
      rw [← h2, rowOf]
      refine (Fintype.sum_equiv oneDie _ _ fun e => ?_).symm
      simp [sure, oneDie]
  · rintro ⟨ρ, h0, h1, rfl⟩
    have h := mem_rows (n := 1) h0 h1 fun e _ => e
    change (fun (y : Fin 1 → Fin 3) (a : Fin 1 → Bool) => ∑ e, ρ e * ans e (y 0) (a 0)) ∈ dice.rows 1
    convert h using 1
    funext x a
    simp [rowOf, sure]
/-- A way of two dice, written with pairs of faces. -/
theorem two_as {s : Both (Fin 3)} (hs : s ∈ dice.two) : ∃ μ : (Fin 2 → Fin 4) → ℝ, (∀ c, 0 ≤ μ c) ∧ ∑ c, μ c = 1 ∧
    s = fun p a q b => ∑ c, μ c * (ans (c 0) p a * ans (c 1) q b) := by
  obtain ⟨μ, h0, h1, h⟩ := hs
  refine ⟨μ, h0, h1, ?_⟩
  funext p a q b
  have h2 := congrFun (congrFun h ![p, q]) ![a, b]
  simp only [rowOf, sure, id, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  exact h2.symm

theorem face_toss (e : Fin 4) (c : ℝ) (x y : Way (Fin 3)) :
    face e (fun p a => c * x p a + (1 - c) * y p a) = c * face e x + (1 - c) * face e y := by
  fin_cases e <;> simp [face] <;> ring

theorem step_toss (c : ℝ) (s t : Both (Fin 3)) : step (toss c s t) = toss c (step s) (step t) := by
  have h : ∀ g : Fin 4 × Fin 4, face g.1 (fun p a => face g.2 (fun q b => toss c s t p a q b)) =
      c * face g.1 (fun p a => face g.2 (fun q b => s p a q b)) +
        (1 - c) * face g.1 (fun p a => face g.2 (fun q b => t p a q b)) := by
    intro g
    rw [← face_toss]
    congr 1
    funext p a
    exact face_toss g.2 c (s p a) (t p a)
  funext p a q b
  change step (toss c s t) p a q b = c * step s p a q b + (1 - c) * step t p a q b
  simp only [step]
  simp only [h]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by ring

theorem step_size (r : ℝ) (s : Both (Fin 3)) : step (fun p a q b => s p a q b / r) = fun p a q b => step s p a q b / r := by
  have hf : ∀ e (x : Way (Fin 3)), face e (fun p a => x p a / r) = face e x / r := by
    intro e x
    fin_cases e <;> simp [face] <;> ring
  funext p a q b
  simp only [step, hf, sum_div]
  exact sum_congr rfl fun g _ => by ring

/-- The faces after a step of the two at `i` and `j`. -/
def move {n : ℕ} (i j : Fin n) (c : Fin n → Fin 4) : Fin n → Fin 4 :=
  Function.update (Function.update c i (go (c i) (c j)).1) j (go (c i) (c j)).2

theorem prod_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∏ k, f k = f i * f j * ∏ k ∈ (univ.erase i).erase j, f k := by
  rw [← mul_prod_erase univ f (mem_univ i), ← mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
    mul_assoc]

/-- **A step of any two dice, whatever others there are,** in the words of `stepOfTwo`: their faces move. -/
theorem step_of_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) {μ : (Fin n → Fin 4) → ℝ} (h0 : ∀ c, 0 ≤ μ c) :
    stepOfTwo step i j (rowOf μ id) = rowOf μ (move i j) := by
  funext x a
  set R : (Fin n → Fin 4) → ℝ := fun c => ∏ k ∈ (univ.erase i).erase j, ans (c k) (x k) (a k) with hR
  have hR0 : ∀ c, 0 ≤ R c := fun c => prod_nonneg fun k _ => ans_nonneg _ _ _
  have ht : theTwoAt (rowOf μ id) i j x a = fun p b q d => ∑ c, (μ c * R c) * (ans (c i) p b * ans (c j) q d) := by
    funext p b q d
    simp only [theTwoAt, rowOf, id]
    refine sum_congr rfl fun c _ => ?_
    have e : sure c (Function.update (Function.update x i p) j q) (Function.update (Function.update a i b) j d) =
        ans (c i) p b * ans (c j) q d * R c := by
      unfold sure
      rw [prod_two hij]
      simp only [Function.update_self, Function.update_of_ne hij]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      have k1 := ne_of_mem_erase hk
      have k2 := ne_of_mem_erase (mem_of_mem_erase hk)
      simp only [Function.update_of_ne k1, Function.update_of_ne k2]
    rw [e]
    ring
  have ho : othersAnswer (rowOf μ id) i j x a = ∑ c, μ c * R c := by
    simp only [othersAnswer, ht]
    have e1 : ∀ b, ∑ d, ∑ c, μ c * R c * (ans (c i) (x i) b * ans (c j) (x j) d) =
        ∑ c, μ c * R c * ans (c i) (x i) b := by
      intro b
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← mul_sum, ← mul_sum, ans_sum, mul_one]
    simp only [e1]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum, ans_sum, mul_one]
  have hr : rowOf μ (move i j) x a = ∑ c, (μ c * R c) *
      (ans (go (c i) (c j)).1 (x i) (a i) * ans (go (c i) (c j)).2 (x j) (a j)) := by
    unfold rowOf
    refine sum_congr rfl fun c _ => ?_
    have e : sure (move i j c) x a =
        ans (go (c i) (c j)).1 (x i) (a i) * ans (go (c i) (c j)).2 (x j) (a j) * R c := by
      unfold sure
      rw [prod_two hij]
      simp only [move, Function.update_self, Function.update_of_ne hij]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      have k1 := ne_of_mem_erase hk
      have k2 := ne_of_mem_erase (mem_of_mem_erase hk)
      simp only [Function.update_of_ne k1, Function.update_of_ne k2]
    rw [e]
    ring
  rw [hr]
  simp only [stepOfTwo, ho]
  by_cases hm : ∑ c, μ c * R c = 0
  · rw [hm, zero_mul]
    have hz := (sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (h0 c) (hR0 c)).mp hm
    exact (sum_eq_zero fun c hc => by rw [hz c hc, zero_mul]).symm
  · rw [step_size, ht, step_sum]
    field_simp

/-- **Any number of dice with four faces meet all demands but number 7.** -/
theorem dice_meet : ∀ i, i ≠ 7 → Asked dice i := by
  intro i hi
  fin_cases i
  · rintro n _ ⟨μ, h0, h1, rfl⟩
    exact rowOf_chances h0 h1 id
  · refine ⟨?_, fun s _ t _ c _ _ => step_toss c s t⟩
    rintro n _ ⟨μ, h0, h1, rfl⟩ _ ⟨ν, k0, k1, rfl⟩ c c0 c1
    refine ⟨fun f => c * μ f + (1 - c) * ν f, fun f => add_nonneg (mul_nonneg c0 (h0 f))
      (mul_nonneg (by linarith) (k0 f)), ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, k1]; ring
    · funext x a
      simp only [rowOf, tossRow, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun f _ => by ring
  · intro q
    have hone : ∀ e : Fin 4, ans e ∈ dice.one := by
      intro e
      refine one_iff.mpr ⟨fun f => if f = e then 1 else 0, fun f => by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
      funext q a
      simp
    refine ⟨_, hone q.castSucc, _, hone 3, fun h => ?_, fun p hp => ?_⟩
    · have h1 := congrFun h true
      fin_cases q <;> simp [ans, Fin.ext_iff] at h1
    · funext a
      have h1 : q.castSucc ≠ p.castSucc := fun h => hp (Fin.castSucc_injective _ h).symm
      have h2 : (3 : Fin 4) ≠ p.castSucc := by
        intro h
        have := congrArg Fin.val h
        have := p.2
        simp at *
        omega
      simp [ans, h1, h2]
  · rintro n _ ⟨μ, h0, h1, rfl⟩ _ hc
    obtain ⟨ρ, k0, k1, rfl⟩ := one_iff.mp hc
    have h := mem_rows (n := n + 1) (μ := fun g : (Fin n → Fin 4) × Fin 4 => μ g.1 * ρ g.2)
      (fun g => mul_nonneg (h0 _) (k0 _)) (by rw [Fintype.sum_prod_type]; simp only [← mul_sum, k1, mul_one, h1])
      fun g => Fin.snoc (α := fun _ => Fin 4) g.1 g.2
    convert h using 1
    funext x a
    simp only [oneMoreAlone, rowOf, id, Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
    simp only [sure, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  · rintro n _ ⟨μ, h0, h1, rfl⟩ i q b m hm hsum
    have e : ∀ x a, andTheOneAt i (rowOf μ id) q b x a =
        ∑ c, (μ c * ans (c i) q b) * sure (fun k => c (i.succAbove k)) x a := by
      intro x a
      simp only [andTheOneAt, rowOf, id]
      refine sum_congr rfl fun c _ => ?_
      simp only [sure, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    have hm1 : ∑ c, μ c * ans (c i) q b = m := by
      rw [← hsum fun _ => 0]
      simp only [e]
      rw [sum_comm]
      simp only [← mul_sum, (sure_chances _).add_up, mul_one]
    have hpos : 0 ≤ m := by
      rw [← hm1]
      exact sum_nonneg fun c _ => mul_nonneg (h0 c) (ans_nonneg _ _ _)
    have h := mem_rows (n := n) (μ := fun c : Fin (n + 1) → Fin 4 => μ c * ans (c i) q b / m)
      (fun c => div_nonneg (mul_nonneg (h0 c) (ans_nonneg _ _ _)) hpos)
      (by rw [← sum_div, hm1, div_self hm]) fun c k => c (i.succAbove k)
    convert h using 1
    funext x a
    simp only [e, rowOf, sum_div]
    exact sum_congr rfl fun c _ => by ring
  · rintro n _ ⟨μ, h0, h1, rfl⟩ i j hij
    change stepOfTwo step i j (rowOf μ id) ∈ dice.rows n
    rw [step_of_two hij h0]
    exact mem_rows h0 h1 _
  · intro s hs
    obtain ⟨μ, h0, h1, rfl⟩ := two_as hs
    change step (step _) = _
    rw [step_sum, step_sum]
    funext p a q b
    simp only [go_twice, trade]
    exact sum_congr rfl fun c _ => by ring
  · exact absurd rfl hi

end HalfATrade.Reader.Die
