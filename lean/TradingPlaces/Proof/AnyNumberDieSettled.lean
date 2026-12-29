import TradingPlaces.Proof.AnyNumberDieDemands

/-! A check: **dice with four faces, any number of them.** Part three: they are not as the claims say.
So demand 7 cannot be left out, nor be asked only of two that are SURELY alike; and the first half of demand 1 cannot be left out. -/

namespace HalfATrade.Reader.Die

open Finset Matrix Levels
open scoped ComplexOrder

/-- Two that surely show the same face are left alone. -/
theorem alike_sure (e : Fin 4) : step (onTheirOwn (ans e) (ans e)) = onTheirOwn (ans e) (ans e) := by
  have h := step_sum (γ := Unit) (fun _ => 1) (fun _ => e) (fun _ => e)
  simp only [go_alike, Finset.univ_unique, Finset.sum_singleton, one_mul] at h
  exact h

/-- A way of one quantum thing, read off from the rows for `n = 1`. -/
theorem one_of_rows {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {x : Way Q}
    (h : (fun y a => x (y 0) (a 0)) ∈ quantumRows E 1) : x ∈ (quantum E).one := by
  obtain ⟨R, hR, h⟩ := h
  let e : Fin N ≃ (Fin 1 → Fin N) :=
    ⟨fun k _ => k, fun c => c 0, fun _ => rfl, fun c => by funext i; rw [Subsingleton.elim i 0]⟩
  have ht : ∀ M : Matrix (Fin 1 → Fin N) (Fin 1 → Fin N) ℂ, (M.submatrix e e).trace = M.trace := by
    intro M
    exact Fintype.sum_equiv e _ _ fun k => rfl
  refine ⟨R.submatrix e e, ⟨hR.not_below.submatrix e, by rw [ht, hR.trace_one]⟩, ?_⟩
  funext q a
  have h1 := congrFun (congrFun h fun _ => q) fun _ => a
  have h2 : answer E q a = (answerOfRow E (fun _ : Fin 1 => q) fun _ => a).submatrix e e := by
    ext k l
    simp [answerOfRow, e]
  simp only [Levels.chances]
  rw [h2, Matrix.submatrix_mul_equiv, ht]
  exact h1

/-- **The dice are not as the claims say.** -/
theorem dice_not : ¬AsQuantumThings dice := by
  rintro ⟨N, -, E, hE, hrows, hstep⟩
  set x : Way (Fin 3) := fun q a => ∑ e : Fin 4, (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) e * ans e q a with hx
  have h1 : x ∈ dice.one := one_iff.mpr ⟨![1 / 2, 1 / 2, 0, 0], fun e => by fin_cases e <;> simp, by
    simp [Fin.sum_univ_four]; norm_num, rfl⟩
  have h2 : (fun y a => x (y 0) (a 0)) ∈ quantumRows E 1 := by
    rw [← hrows 1]
    exact subset_closure h1
  have h3 := quantum_meets hE 7 (by decide) x (one_of_rows h2)
  have h4 : onTheirOwn x x ∈ dice.two := by
    have h5 := (dice_meet 3 (by decide) : ∀ n, ∀ w ∈ dice.rows n, ∀ c ∈ dice.one,
      oneMoreAlone w c ∈ dice.rows (n + 1)) 1 _ h1 x h1
    exact h5
  rw [← hstep _ h4] at h3
  have h5 : onTheirOwn x x = fun p a q b => ∑ g : Fin 2 × Fin 2,
      (1 / 4 : ℝ) * (ans (g.1.castLE (by norm_num)) p a * ans (g.2.castLE (by norm_num)) q b) := by
    funext p a q b
    simp only [onTheirOwn, hx, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
    simp
    ring
  have h6 : step (onTheirOwn x x) = onTheirOwn x x := h3
  have h7 := congrFun (congrFun (congrFun (congrFun h6 0) true) 1) true
  rw [h5, step_sum] at h7
  have a0 : ans 0 0 true = 1 := by simp [ans]
  have a1 : ans 1 0 true = 0 := by simp [ans]
  have a2 : ans 2 0 true = 0 := by simp [ans]
  have a3 : ans 3 0 true = 0 := by simp [ans]
  have b0 : ans 0 1 true = 0 := by simp [ans]
  have b1 : ans 1 1 true = 1 := by simp [ans]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h7
  have f0 : (Fin.castLE (by norm_num : 2 ≤ 4) 0 : Fin 4) = 0 := rfl
  have f1 : (Fin.castLE (by norm_num : 2 ≤ 4) 1 : Fin 4) = 1 := rfl
  have g00 : go 0 0 = (0, 0) := rfl
  have g01 : go 0 1 = (2, 3) := rfl
  have g10 : go 1 0 = (3, 2) := rfl
  have g11 : go 1 1 = (1, 1) := rfl
  simp only [f0, f1, g00, g01, g10, g11, a0, a1, a2, a3, b0, b1] at h7
  norm_num at h7
/-- **Demand 7 cannot be left out, however many things there are; and it is not enough to ask it of two that are
surely alike.** -/
theorem alike_needed : ∃ M : Many (Fin 3), (∀ i, i ≠ 7 → Asked M i) ∧
    (∀ e : Fin 4, ans e ∈ M.one ∧ M.step (onTheirOwn (ans e) (ans e)) = onTheirOwn (ans e) (ans e)) ∧
    ¬AsQuantumThings M := by
  refine ⟨dice, dice_meet, fun e => ⟨one_iff.mpr ⟨fun f => if f = e then 1 else 0, fun f => by
    dsimp only; split_ifs <;> norm_num, by simp, ?_⟩, alike_sure e⟩, dice_not⟩
  funext q a
  simp

/-! ## Sure faces only -/

/-- **Any number of dice with four faces that lie there,** without any odds. -/
noncomputable def lying : Many (Fin 3) where
  rows := fun _ => Set.range sure
  step := step

theorem lying_one {x : Way (Fin 3)} : x ∈ lying.one ↔ ∃ e, x = ans e := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c 0, ?_⟩
    funext q a
    have h2 := congrFun (congrFun h fun _ => q) fun _ => a
    simpa [sure] using h2.symm
  · rintro ⟨e, rfl⟩
    refine ⟨fun _ => e, ?_⟩
    funext x a
    simp [sure]

theorem lying_two {s : Both (Fin 3)} (h : s ∈ lying.two) : ∃ e f, s = onTheirOwn (ans e) (ans f) := by
  obtain ⟨c, h⟩ := h
  refine ⟨c 0, c 1, ?_⟩
  funext p a q b
  have h2 := congrFun (congrFun h ![p, q]) ![a, b]
  simpa [sure, onTheirOwn, Fin.prod_univ_two] using h2.symm

theorem step_pair (e f : Fin 4) : step (onTheirOwn (ans e) (ans f)) =
    onTheirOwn (ans (go e f).1) (ans (go e f).2) := by
  have h := step_sum (γ := Unit) (fun _ => 1) (fun _ => e) (fun _ => f)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h
  exact h

theorem sure_as {n : ℕ} (c : Fin n → Fin 4) (f : (Fin n → Fin 4) → Fin n → Fin 4) :
    rowOf (fun c' => if c' = c then 1 else 0) f = sure (f c) := by
  funext x a
  simp [rowOf]

/-- They meet all but the first half of demand 1. -/
theorem lying_meet : (∀ i, i ≠ 1 → Asked lying i) ∧ ∀ s t c, lying.step (toss c s t) =
    toss c (lying.step s) (lying.step t) := by
  refine ⟨fun i hi => ?_, fun s t c => step_toss c s t⟩
  fin_cases i
  · rintro n _ ⟨c, rfl⟩
    exact sure_chances c
  · exact absurd rfl hi
  · intro q
    obtain ⟨x, hx, y, hy, -⟩ := (dice_meet 2 (by decide) : ∀ q, ∃ x ∈ dice.one, ∃ y ∈ dice.one, x q ≠ y q ∧
      ∀ p, p ≠ q → x p = y p) q
    refine ⟨_, lying_one.mpr ⟨q.castSucc, rfl⟩, _, lying_one.mpr ⟨3, rfl⟩, fun h => ?_, fun p hp => ?_⟩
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
  · rintro n _ ⟨c, rfl⟩ _ hx
    obtain ⟨e, rfl⟩ := lying_one.mp hx
    refine ⟨Fin.snoc (α := fun _ => Fin 4) c e, ?_⟩
    funext x a
    simp only [sure, oneMoreAlone, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  · rintro n _ ⟨c, rfl⟩ i q b m hm hsum
    have e : ∀ x a, andTheOneAt i (sure c) q b x a = ans (c i) q b * sure (fun k => c (i.succAbove k)) x a := by
      intro x a
      simp only [andTheOneAt, sure, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    have hm1 : ans (c i) q b = m := by
      rw [← hsum fun _ => 0]
      simp only [e, ← mul_sum, (sure_chances _).add_up, mul_one]
    refine ⟨fun k => c (i.succAbove k), ?_⟩
    funext x a
    rw [e, hm1, mul_div_cancel_left₀ _ hm]
  · rintro n _ ⟨c, rfl⟩ i j hij
    refine ⟨move i j c, ?_⟩
    have h := step_of_two hij (μ := fun c' => if c' = c then 1 else 0) fun c' => by split_ifs <;> norm_num
    rw [sure_as, sure_as] at h
    exact h.symm
  · intro s hs
    obtain ⟨e, f, rfl⟩ := lying_two hs
    change step (step _) = _
    rw [step_pair, step_pair, go_twice]
    funext p a q b
    exact mul_comm _ _
  · intro x hx
    obtain ⟨e, rfl⟩ := lying_one.mp hx
    exact alike_sure e

theorem lying_not : ¬AsQuantumThings lying := by
  rintro ⟨N, -, E, hE, hrows, -⟩
  have hc : closure (lying.rows 1) = lying.rows 1 := (Set.finite_range sure).isClosed.closure_eq
  have h0 : (sure fun _ => 0 : Row (Fin 3) 1) ∈ quantumRows E 1 := by
    rw [← hrows 1]; exact subset_closure ⟨_, rfl⟩
  have h1 : (sure fun _ => 1 : Row (Fin 3) 1) ∈ quantumRows E 1 := by
    rw [← hrows 1]; exact subset_closure ⟨_, rfl⟩
  obtain ⟨R, hR, h0⟩ := h0
  obtain ⟨R', hR', h1⟩ := h1
  have h2 : tableOfRow E ((1 / 2 : ℝ) • R + (1 - 1 / 2 : ℝ) • R') ∈ quantumRows E 1 :=
    ⟨_, hR.mix hR' (by norm_num) (by norm_num), rfl⟩
  rw [← hrows 1, hc] at h2
  obtain ⟨c, h2⟩ := h2
  have h3 := congrFun (congrFun h2 fun _ => 0) fun _ => true
  have k0 := congrFun (congrFun h0 fun _ => 0) fun _ => true
  have k1 := congrFun (congrFun h1 fun _ => 0) fun _ => true
  simp only [tableOfRow, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul] at h3 k0 k1
  rw [k0, k1] at h3
  have a0 : ans 0 0 true = 1 := by simp [ans]
  have a1 : ans 1 0 true = 0 := by simp [ans]
  simp only [sure, Fin.prod_univ_one, a0, a1] at h3
  unfold ans at h3
  split_ifs at h3 <;> norm_num at h3

/-- **That a toss of two ways is a way cannot be left out either.** -/
theorem tosses_needed : ∃ M : Many (Fin 3), (∀ i, i ≠ 1 → Asked M i) ∧
    (∀ s t c, M.step (toss c s t) = toss c (M.step s) (M.step t)) ∧ ¬AsQuantumThings M :=
  ⟨lying, lying_meet.1, lying_meet.2, lying_not⟩

end HalfATrade.Reader.Die
