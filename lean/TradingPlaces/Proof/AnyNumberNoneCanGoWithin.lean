import TradingPlaces.Proof.AnyNumberNoneCanGoNoBest

/-!
# None of the eight can go: fewer ways inside quantum things (part 4, beyond claim P)

**What is proved here.** Take quantum things with any number of levels, asked a full list, and any
set `X` of ways of one of them that is closed under tosses and holds, for each question, two ways
that differ in this question alone. Let many be together only in those ways that come about from
things each on its own, in ways of `X`, by steps of two and by tosses (`ComesAbout`). Call this
world `within E X`.

* `within_meets`: it meets all eight demands but perhaps the number 4, *still things*.
* `within_one`: the ways of one thing are just those of `X`.
* `within_sub`: many can be together only in ways of so many quantum things.

So if `X` is not what a quantum thing has, the number 4 is all that is missing
(`within_noQuantumThing`). `exists_within`: there is such an `X` for each number of levels from two
on and each full list: a small box around even odds, in which each question can lean by itself.

**The way, in plain words.** By going through the ways in which a way can come about: whatever comes
about from ways of quantum things is a way of quantum things. And one thing alone takes part in no
step.
-/

namespace HalfATrade.AnyNumber.CanBe

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## What comes about from things each on its own -/

/-- **What comes about** from things each on its own, in ways of `X`, by steps of two and by tosses.
-/
inductive ComesAbout (X : Set (Way Q)) (step : Both Q → Both Q) : (n : ℕ) → Row Q n → Prop
  | nobody : ComesAbout X step 0 fun _ _ => 1
  | more {n : ℕ} {w : Row Q n} {c : Way Q} : ComesAbout X step n w → c ∈ X →
      ComesAbout X step (n + 1) (oneMoreAlone w c)
  | toss {n : ℕ} {w v : Row Q n} {c : ℝ} : ComesAbout X step n w → ComesAbout X step n v → 0 ≤ c →
      c ≤ 1 → ComesAbout X step n (tossRow c w v)
  | step {n : ℕ} {w : Row Q n} {i j : Fin n} : ComesAbout X step n w → i ≠ j →
      ComesAbout X step n (stepOfTwo step i j w)

/-- **Fewer ways inside quantum things.** The ways are those that come about from things each on its
own, in ways of `X`; the step is that of the quantum things. -/
noncomputable def within (E : Q → Matrix (Fin N) (Fin N) ℂ) (X : Set (Way Q)) : Many Q where
  rows n := {w | ComesAbout X (quantum E).step n w}
  step := (quantum E).step

theorem nobody_there (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    (fun _ _ => 1) ∈ (quantumMany E).rows 0 := by
  refine ⟨1, ⟨.one, ?_⟩, ?_⟩
  · rw [Matrix.trace_one, Fintype.card_unique, Nat.cast_one]
  · funext x a
    rw [tableOfRow, answerOfRow_zero, Matrix.one_mul, Matrix.trace_one, Fintype.card_unique,
      Nat.cast_one, Complex.one_re]

/-- What comes about from ways of quantum things is a way of quantum things. -/
theorem within_sub (hE : FullList E) {X : Set (Way Q)} (hX : X ⊆ (quantum E).one) :
    ∀ n, (within E X).rows n ⊆ (quantumMany E).rows n := by
  intro n w hw
  have hq := quantum_asked hE
  induction hw with
  | nobody => exact nobody_there E
  | more _ hc ih => exact hq 3 _ _ ih _ (by rw [quantumMany_one]; exact hX hc)
  | toss _ _ h0 h1 ih ih' => exact (hq 1).1 _ _ ih _ ih' _ h0 h1
  | step _ hij ih => exact hq 5 _ _ ih _ _ hij

/-- One thing alone takes part in no step: its ways are those of `X`. -/
theorem comes_about_few {X : Set (Way Q)} {step : Both Q → Both Q}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ X) {n : ℕ} {w : Row Q n}
    (hw : ComesAbout X step n w) : (n = 0 → ∀ x a, w x a = 1) ∧
      (∀ h : n = 1, ∃ c ∈ X, ∀ x a, w x a = c (x ⟨0, by omega⟩) (a ⟨0, by omega⟩)) := by
  induction hw with
  | nobody => exact ⟨fun _ _ _ => rfl, fun h => absurd h (by norm_num)⟩
  | @more n w c _ hc ih =>
    refine ⟨fun h => absurd h (Nat.succ_ne_zero n), fun h => ?_⟩
    obtain rfl : n = 0 := by omega
    refine ⟨c, hc, fun x a => ?_⟩
    rw [oneMoreAlone, ih.1 rfl, one_mul]
    rfl
  | @toss n w v c _ _ h0 h1 ih ih' =>
    refine ⟨fun h x a => ?_, fun h => ?_⟩
    · rw [tossRow, ih.1 h, ih'.1 h]
      ring
    · obtain ⟨x, hx, hx'⟩ := ih.2 h
      obtain ⟨y, hy, hy'⟩ := ih'.2 h
      refine ⟨_, hX x hx y hy c h0 h1, fun z a => ?_⟩
      rw [tossRow, hx', hy', tossOne]
  | @step n w i j _ hij _ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      exact i.elim0
    · subst h
      exact absurd (Subsingleton.elim i j) hij

theorem within_one {X : Set (Way Q)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ X) : (within E X).one = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, h⟩ := (comes_about_few hX hx).2 rfl
    have e : x = c := funext fun q => funext fun a => h (fun _ => q) fun _ => a
    rwa [e]
  · intro hx
    have h := ComesAbout.more (step := (quantum E).step) .nobody hx
    have e : oneMoreAlone (fun _ _ => 1) x = rowOfOne x := by
      funext y a
      rw [oneMoreAlone, one_mul]
      rfl
    rw [e] at h
    exact h

/-- **All but still things.** Take a full list of questions for quantum things, and a set `X` of
ways of one of them that is closed under tosses and holds for each question two ways that differ in
this question alone. If many can be together in just the ways that come about from things each on
its own, in ways of `X`, by steps and tosses, then all eight demands are met but perhaps the number
4. -/
theorem within_meets (hE : FullList E) {X : Set (Way Q)} (hX : X ⊆ (quantum E).one)
    (hmix : ∀ x ∈ X, ∀ y ∈ X, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ X)
    (hapart : ∀ q, ∃ x ∈ X, ∃ y ∈ X, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p) (j : Fin 8) (hj : j ≠ 4) :
    Asked (within E X) j := by
  have hq := quantum_asked hE
  have hsub := within_sub hE hX
  have h1 := within_one (E := E) hmix
  have hone : ∀ x ∈ (within E X).one, x ∈ (quantumMany E).one := fun x hx => hsub 1 hx
  have htwo : ∀ s ∈ (within E X).two, s ∈ (quantumMany E).two := fun s hs => hsub 2 hs
  fin_cases j
  · exact fun n w hw => hq 0 n w (hsub n hw)
  · exact ⟨fun n w hw v hv c h0 h1 => ComesAbout.toss hw hv h0 h1,
      fun s hs t ht c h0 h1 => (hq 1).2 s (htwo s hs) t (htwo t ht) c h0 h1⟩
  · intro q
    rw [h1]
    exact hapart q
  · intro n w hw c hc
    rw [h1] at hc
    exact ComesAbout.more hw hc
  · exact absurd rfl hj
  · exact fun n w hw i j hij => ComesAbout.step hw hij
  · exact fun s hs => hq 6 s (htwo s hs)
  · exact fun x hx => hq 7 x (hone x hx)

theorem within_noQuantumThing {X : Set (Way Q)}
    (hmix : ∀ x ∈ X, ∀ y ∈ X, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ X) (hX : NoQuantumThing X) :
    NoQuantumThing (within E X).one := by
  rw [within_one hmix]
  exact hX

/-! ## A small box around even odds -/

/-- **A box** of ways of one thing: the chance of yes to each question `q` is not further than `ε`
from the number `c q`. -/
def box (c : Q → ℝ) (ε : ℝ) : Set (Way Q) :=
  {x | (∀ q, x q true + x q false = 1) ∧ ∀ q, |x q true - c q| ≤ ε}

theorem box_mix (c : Q → ℝ) (ε : ℝ) : ∀ x ∈ box c ε, ∀ y ∈ box c ε, ∀ t, 0 ≤ t → t ≤ 1 →
    tossOne t x y ∈ box c ε := by
  intro x hx y hy t h0 h1
  refine ⟨fun q => ?_, fun q => ?_⟩
  · simp only [tossOne]
    linear_combination t * hx.1 q + (1 - t) * hy.1 q
  · have h2 := abs_le.mp (hx.2 q)
    have h3 := abs_le.mp (hy.2 q)
    rw [abs_le]
    simp only [tossOne]
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

/-- The way with the chances `y q` of yes. -/
def withYes (y : Q → ℝ) : Way Q := fun q a => if a then y q else 1 - y q

theorem withYes_mem {c y : Q → ℝ} {ε : ℝ} (h : ∀ q, |y q - c q| ≤ ε) : withYes y ∈ box c ε :=
  ⟨fun q => by simp [withYes], fun q => by simpa [withYes] using h q⟩

theorem box_apart (c : Q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ q, ∃ x ∈ box c ε, ∃ y ∈ box c ε, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p := by
  classical
  intro q
  refine ⟨withYes fun p => c p + if p = q then ε else 0, withYes_mem fun p => ?_,
    withYes c, withYes_mem fun p => ?_, fun h => ?_, fun p hp => ?_⟩
  · rw [add_sub_cancel_left]
    split_ifs
    · rw [abs_of_pos hε]
    · rw [abs_zero]
      exact hε.le
  · rw [sub_self, abs_zero]
    exact hε.le
  · have h1 := congrFun h true
    simp only [withYes, ite_true] at h1
    linarith
  · funext a
    simp only [withYes, hp, ite_false, add_zero]

/-- A box has a corner that is the best for all questions at once. So it is no quantum thing. -/
theorem box_noQuantumThing [Fintype Q] [Nonempty Q] (c : Q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    NoQuantumThing (box c ε) := by
  refine noQuantumThing_of_best (x₀ := withYes fun q => c q + ε) (withYes_mem fun q => ?_)
    fun x hx q => ?_
  · rw [add_sub_cancel_left, abs_of_pos hε]
  · have h1 := (abs_le.mp (hx.2 q)).2
    simp only [withYes, ite_true]
    linarith

/-- **A small box around even odds** is made of ways of one quantum thing, for each full list with
finitely many questions. (Even odds: each level as likely as each other.) -/
theorem exists_box [Fintype Q] (hE : FullList E) : ∃ (c : Q → ℝ) (ε : ℝ), 0 < ε ∧
    box c ε ⊆ (quantum E).one := by
  classical
  have hn := hE.nonempty
  have hN : (0 : ℝ) < N := by
    have h1 : 0 < Fintype.card (Fin N) := Fintype.card_pos
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  choose D hD d0 d1 d2 using exists_direction hE
  choose b hb b1 b2 using fun q => exists_bound (hD q)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + ∑ q, b q := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    have : 0 ≤ ∑ q, b q := Finset.sum_nonneg fun q _ => (hb q).le
    linarith
  obtain ⟨m, hm⟩ : ∃ m : Matrix (Fin N) (Fin N) ℂ, m = (N : ℝ)⁻¹ • 1 := ⟨_, rfl⟩
  have hmt : m.trace = 1 := by
    rw [hm, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hN.ne')
  refine ⟨fun q => (m * E q).trace.re, (N * B)⁻¹, by positivity, ?_⟩
  rintro x ⟨hx, hx'⟩
  obtain ⟨t, ht⟩ : ∃ t : Q → ℝ, t = fun q => (x q true - (m * E q).trace.re) / 2 := ⟨_, rfl⟩
  have ht' : ∀ q, |t q| ≤ (N * B)⁻¹ := by
    intro q
    rw [ht, abs_div, abs_of_pos (zero_lt_two' ℝ)]
    have := hx' q
    have h2 := abs_nonneg (x q true - (m * E q).trace.re)
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = m + ∑ q, t q • D q := ⟨_, rfl⟩
  have hrt : r.trace = 1 := by
    rw [hr, Matrix.trace_add, hmt, Matrix.trace_sum]
    simp only [Matrix.trace_smul, d0, smul_zero, Finset.sum_const_zero, add_zero]
  have hrp : r.PosSemidef := by
    have h1 : ∀ q, (((N * B)⁻¹ * b q) • (1 : Matrix (Fin N) (Fin N) ℂ) + t q • D q).PosSemidef := by
      intro q
      have h2 := abs_le.mp (ht' q)
      rcases le_total 0 (t q) with h3 | h3
      · have e : ((N * B)⁻¹ * b q) • (1 : Matrix (Fin N) (Fin N) ℂ) + t q • D q =
            t q • (b q • (1 : Matrix (Fin N) (Fin N) ℂ) + D q) +
              (((N * B)⁻¹ - t q) * b q) • (1 : Matrix (Fin N) (Fin N) ℂ) := by module
        rw [e]
        exact ((b1 q).smul h3).add (Matrix.PosSemidef.one.smul
          (mul_nonneg (by linarith [h2.2]) (hb q).le))
      · have e : ((N * B)⁻¹ * b q) • (1 : Matrix (Fin N) (Fin N) ℂ) + t q • D q =
            (-t q) • (b q • (1 : Matrix (Fin N) (Fin N) ℂ) - D q) +
              (((N * B)⁻¹ + t q) * b q) • (1 : Matrix (Fin N) (Fin N) ℂ) := by module
        rw [e]
        exact ((b2 q).smul (neg_nonneg.mpr h3)).add (Matrix.PosSemidef.one.smul
          (mul_nonneg (by linarith [h2.1]) (hb q).le))
    have e : r = (N * B)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) +
        ∑ q, (((N * B)⁻¹ * b q) • (1 : Matrix (Fin N) (Fin N) ℂ) + t q • D q) := by
      rw [hr, hm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, ← add_assoc,
        ← add_smul]
      congr 2
      have h3 : ∑ q, b q = B - 1 := by rw [hB]; ring
      rw [h3]
      field_simp
      ring
    rw [e]
    exact (Matrix.PosSemidef.one.smul (by positivity)).add
      (Matrix.posSemidef_sum _ fun q _ => h1 q)
  refine ⟨r, ⟨hrp, hrt⟩, ?_⟩
  have key : ∀ q, chances E r q true = x q true := by
    intro q
    change (r * E q).trace.re = _
    rw [hr, Matrix.add_mul, Matrix.trace_add, Matrix.sum_mul, Matrix.trace_sum, Complex.add_re,
      Finset.sum_eq_single q]
    · rw [Matrix.smul_mul, Matrix.trace_smul, d1, Complex.smul_re, ht, smul_eq_mul]
      change _ + (x q true - (m * E q).trace.re) / 2 * 2 = _
      ring
    · intro p _ hp
      rw [Matrix.smul_mul, Matrix.trace_smul, d2 p q hp.symm, smul_zero]
    · simp
  funext q a
  cases a
  · have h1 := (chances_of_one hE ⟨hrp, hrt⟩).add_up q
    have h2 := hx q
    rw [key] at h1
    linarith
  · exact key q

/-- **For each number of levels and each full list there is a world without still things.** Take
quantum things with any number of levels, asked a full list with finitely many questions, one at
least. There is a world with the same step in which many things can be together only in ways of so
many quantum things, which meets all eight demands but perhaps the number 4, and whose single thing
is no quantum thing, whatever the number of levels and the full list. -/
theorem exists_within [Fintype Q] [Nonempty Q] (hE : FullList E) : ∃ M : Many Q,
    M.step = (quantum E).step ∧ (∀ n, M.rows n ⊆ quantumRows E n) ∧
      (∀ j, j ≠ 4 → Asked M j) ∧ NoQuantumThing M.one := by
  obtain ⟨c, ε, hε, h⟩ := exists_box hE
  exact ⟨within E (box c ε), rfl, within_sub hE h,
    within_meets hE h (box_mix c ε) (box_apart c hε),
    within_noQuantumThing (box_mix c ε) (box_noQuantumThing c hε)⟩

end HalfATrade.AnyNumber.CanBe
