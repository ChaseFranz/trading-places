import TradingPlaces.Proof.AnyNumberNoneCanGoWithin

/-!
# None of the eight can go: quantum bits that do not lean far (part 4, beyond claim P)

**What is proved here.** `bits` is the list of questions of a quantum bit as in the textbooks: its
spin along three lines at right angles. It is a full list (`bits_full`). In the world
`littleLeaning` one thing can be in just those ways in which the chance of yes lies from one quarter
to three quarters for each of the three questions, and many can be together in just the ways that
come about from things each on its own by steps and tosses.

`littleLeaning_meets`: this world meets all eight demands but the number 4, *still things*, and this
one is not met.

**The way, in plain words.** Let the one say yes to the first and to the second question with the
chance three quarters, and the other to the first with three quarters and to the second with one
quarter; the third question is at even odds for both. Let the two take a step, and ask the other the
third question. If it says no, the one then says yes to the first question with the chance nine
tenths. No thing of this world does that by itself.
-/

namespace HalfATrade.AnyNumber.CanBe

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

/-! ## The questions of a quantum bit -/

/-- **The three questions of a quantum bit:** its spin along three lines at right angles. -/
noncomputable def bits (q : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + Worlds.pauli (some q))

theorem bits_zero : bits 0 = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bits, Worlds.pauli]

theorem bits_one : bits 1 = !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bits, Worlds.pauli]
  all_goals ring

theorem bits_two : bits 2 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bits, Worlds.pauli]
  norm_num

theorem not_bits_zero : 1 - bits 0 = !![1 / 2, -1 / 2; -1 / 2, 1 / 2] := by
  rw [bits_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem not_bits_two : 1 - bits 2 = !![0, 0; 0, 1] := by
  rw [bits_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem lean_posSemidef (q : Fin 3) {b : ℝ} (hb : b ^ 2 = 1) :
    (1 + b • Worlds.pauli (some q)).PosSemidef := by
  have h := Worlds.spin_psd (X := fun p => if p = q then b else 0) (by
    simp [ite_pow, hb])
  have e : row (fun p : Fin 3 => if p = q then b else 0) = twiceTheChance q b := by
    funext o
    rcases o with _ | p <;> rfl
  rw [e, Worlds.spin_twice] at h
  exact h

theorem bits_apart : LinearIndependent ℂ (withOne bits) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option, Fin.sum_univ_three] at hg
  simp only [withOne, bits_zero, bits_one, bits_two] at hg
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  have h10 := congrFun (congrFun hg 1) 0
  have h11 := congrFun (congrFun hg 1) 1
  simp at h00 h01 h10 h11
  have a0 : g (some 0) = 0 := by linear_combination h01 + h10
  have a1 : g (some 1) = 0 := by
    linear_combination Complex.I * h01 - Complex.I * h10 + g (some 1) * Complex.I_mul_I
  have a2 : g (some 2) = 0 := by linear_combination h00 - h11
  have a3 : g none = 0 := by linear_combination h11 - a0 / 2 - a1 / 2
  rintro (_ | q)
  · exact a3
  · fin_cases q
    exacts [a0, a1, a2]

/-- The three questions of a quantum bit are a full list. -/
theorem bits_full : FullList bits where
  not_below := by
    rintro q (_ | _)
    · have h := (lean_posSemidef q (b := -1) (by norm_num)).smul (a := (1 / 2 : ℝ)) (by norm_num)
      convert h using 1
      simp only [answer, bits]
      module
    · have h := (lean_posSemidef q (b := 1) (by norm_num)).smul (a := (1 / 2 : ℝ)) (by norm_num)
      convert h using 1
      simp only [answer, bits]
      module
  apart := bits_apart
  enough := by
    refine le_of_eq (bits_apart.span_eq_top_of_card_eq_finrank' ?_).symm
    rw [Module.finrank_matrix]
    simp

/-! ## Quantum bits that do not lean far -/

/-- The matrix of a quantum bit that leans to yes by `X q` on each question `q` has these chances.
-/
theorem chances_spin (X : Fin 3 → ℝ) (q : Fin 3) :
    chances bits ((1 / 2 : ℝ) • Worlds.spin (row X)) q true = (1 + X q) / 2 := by
  have h1 : (Worlds.spin (row X) * (1 + Worlds.pauli (some q))).trace = 2 * (1 + X q : ℝ) := by
    have h2 := Worlds.trace_spin none (row X)
    have h3 := Worlds.trace_spin (some q) (row X)
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_one, Matrix.trace_mul_comm _ (Worlds.pauli _),
      h3]
    have h4 : (Worlds.pauli none * Worlds.spin (row X)).trace = (Worlds.spin (row X)).trace := by
      rw [Worlds.pauli, Matrix.one_mul]
    rw [← h4, h2]
    simp only [row]
    push_cast
    ring
  change ((1 / 2 : ℝ) • Worlds.spin (row X) * bits q).trace.re = _
  rw [bits, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, h1,
    Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have e : (1 / 2 : ℂ) * (2 * ((1 + X q : ℝ) : ℂ)) = ((1 + X q : ℝ) : ℂ) := by ring
  rw [e, Complex.ofReal_re]
  ring

/-- Chances of yes from one quarter to three quarters, for each of the three questions, are ways of
a quantum bit. -/
theorem box_bits : box (fun _ : Fin 3 => 1 / 2) (1 / 4) ⊆ (quantum bits).one := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin 3 → ℝ, X = fun q => 2 * x q true - 1 := ⟨_, rfl⟩
  have hball : ∑ q, X q ^ 2 ≤ 1 := by
    have h : ∀ q, X q ^ 2 ≤ 1 / 4 := by
      intro q
      have h1 := abs_le.mp (hx' q)
      simp only [hX]
      nlinarith [h1.1, h1.2]
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]
  have hr : Density ((1 / 2 : ℝ) • Worlds.spin (row X)) := by
    refine ⟨(Worlds.spin_psd hball).smul (by norm_num), ?_⟩
    rw [Matrix.trace_smul, Worlds.trace_spin_one, Complex.real_smul]
    push_cast
    norm_num
  refine ⟨_, hr, ?_⟩
  have key : ∀ q, chances bits ((1 / 2 : ℝ) • Worlds.spin (row X)) q true = x q true := by
    intro q
    rw [chances_spin, hX]
    ring
  funext q a
  cases a
  · have h1 := (chances_of_one bits_full hr).add_up q
    have h2 := hx q
    rw [key] at h1
    linarith
  · exact key q

/-- **Quantum bits that do not lean far.** One thing can be in just those ways in which the chance
of yes lies from one quarter to three quarters for each of the three questions. Many can be together
in just the ways that come about from things each on its own by steps and tosses. -/
noncomputable def littleLeaning : Many (Fin 3) := within bits (box (fun _ => 1 / 2) (1 / 4))

/-! ## What a step makes of two, each on its own -/

/-- **After a step of two, each on its own.** How likely two answers are is told by the density
matrices `r` and `r'` of the two before the step and the matrices `A` and `B` of the two answers. -/
theorem table_after_step {Q n : Type*} [Fintype n] [DecidableEq n] (E : Q → Matrix n n ℂ)
    (r r' : Matrix n n ℂ) (p : Q) (a : Bool) (q : Q) (b : Bool) :
    table E (halfSwap n * (r ⊗ₖ r') * (halfSwap n)ᴴ) p a q b =
      ((1 / 2 : ℂ) * ((r * answer E p a).trace * (r' * answer E q b).trace +
        (r' * answer E p a).trace * (r * answer E q b).trace) +
          Complex.I / 2 * ((answer E p a * r * (answer E q b * r')).trace -
            (r * answer E p a * (r' * answer E q b)).trace)).re := by
  obtain ⟨A, hA⟩ : ∃ A, A = answer E p a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = answer E q b := ⟨_, rfl⟩
  have hs : ∀ X Y : Matrix n n ℂ, (swap n * (X ⊗ₖ Y)).trace = (X * Y).trace := by
    intro X Y
    rw [Matrix.trace_mul_comm, mul_swap]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Prod.fst_swap, Prod.snd_swap]
  have e1 : ((r ⊗ₖ r') * swap n * (A ⊗ₖ B)).trace = (A * r * (B * r')).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hs]
  have e2 : (swap n * (r ⊗ₖ r') * (A ⊗ₖ B)).trace = (r * A * (r' * B)).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hs]
  simp only [table]
  rw [← hA, ← hB, halfSwap_turn, swap_kronecker]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, e1, e2, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-! ## The world does not meet the number 4 -/

/-- The first: yes to the first two questions with the chance three quarters. -/
noncomputable def r₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, (1 - Complex.I) / 4; (1 + Complex.I) / 4, 1 / 2]

/-- The second: yes to the first question with the chance three quarters, to the second with one
quarter. -/
noncomputable def r₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, (1 + Complex.I) / 4; (1 - Complex.I) / 4, 1 / 2]

theorem r₁_spin : r₁ = (1 / 2 : ℝ) • Worlds.spin (row ![1 / 2, 1 / 2, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r₁, Worlds.spin, Worlds.pauli, row, Fintype.sum_option, Fin.sum_univ_three] <;> ring

theorem r₂_spin : r₂ = (1 / 2 : ℝ) • Worlds.spin (row ![1 / 2, -1 / 2, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r₂, Worlds.spin, Worlds.pauli, row, Fintype.sum_option, Fin.sum_univ_three] <;> ring

theorem density_spin {X : Fin 3 → ℝ} (hX : ∑ q, X q ^ 2 ≤ 1) :
    Density ((1 / 2 : ℝ) • Worlds.spin (row X)) := by
  refine ⟨(Worlds.spin_psd hX).smul (by norm_num), ?_⟩
  rw [Matrix.trace_smul, Worlds.trace_spin_one, Complex.real_smul]
  push_cast
  norm_num

theorem r₁_density : Density r₁ := by
  rw [r₁_spin]
  refine density_spin ?_
  simp [Fin.sum_univ_three]
  norm_num

theorem r₂_density : Density r₂ := by
  rw [r₂_spin]
  refine density_spin ?_
  simp [Fin.sum_univ_three]
  norm_num

theorem spin_mem_box {X : Fin 3 → ℝ} (hX : ∀ q, |X q| ≤ 1 / 2) :
    chances bits ((1 / 2 : ℝ) • Worlds.spin (row X)) ∈
      box (fun _ : Fin 3 => 1 / 2) (1 / 4) := by
  have hball : ∑ q, X q ^ 2 ≤ 1 := by
    have h : ∀ q, X q ^ 2 ≤ 1 / 4 := by
      intro q
      have h1 := abs_le.mp (hX q)
      nlinarith [h1.1, h1.2]
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]
  refine ⟨(chances_of_one bits_full (density_spin hball)).add_up, fun q => ?_⟩
  rw [chances_spin]
  have h1 := abs_le.mp (hX q)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

theorem r₁_mem : chances bits r₁ ∈ box (fun _ : Fin 3 => 1 / 2) (1 / 4) := by
  rw [r₁_spin]
  refine spin_mem_box fun q => ?_
  fin_cases q <;> norm_num [abs_of_pos]

theorem r₂_mem : chances bits r₂ ∈ box (fun _ : Fin 3 => 1 / 2) (1 / 4) := by
  rw [r₂_spin]
  refine spin_mem_box fun q => ?_
  fin_cases q <;> norm_num [abs_of_pos, abs_of_neg]

/-- The two after the step. -/
noncomputable def after : Both (Fin 3) :=
  table bits (halfSwap (Fin 2) * (r₁ ⊗ₖ r₂) * (halfSwap (Fin 2))ᴴ)

theorem after_yes : after 0 true 2 false = 9 / 16 := by
  rw [after, table_after_step]
  simp only [answer, bits_zero, not_bits_two, r₁, r₂, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  simp
  norm_num

theorem after_no : after 0 false 2 false = 1 / 16 := by
  rw [after, table_after_step]
  simp only [answer, not_bits_zero, not_bits_two, r₁, r₂, Matrix.mul_fin_two,
    Matrix.trace_fin_two_of]
  simp
  norm_num

/-- The two after the step are together in a way of the world. -/
theorem after_mem : after ∈ littleLeaning.two := by
  have h1 := within_one (E := bits) (box_mix (fun _ : Fin 3 => 1 / 2) (1 / 4))
  have h5 : Asked littleLeaning 5 := within_meets bits_full box_bits (box_mix _ _)
    (box_apart _ (by norm_num)) 5 (by decide)
  have h0 : Asked littleLeaning 0 := within_meets bits_full box_bits (box_mix _ _)
    (box_apart _ (by norm_num)) 0 (by decide)
  have h3 : Asked littleLeaning 3 := within_meets bits_full box_bits (box_mix _ _)
    (box_apart _ (by norm_num)) 3 (by decide)
  have m1 : chances bits r₁ ∈ littleLeaning.one := by
    rw [littleLeaning, h1]
    exact r₁_mem
  have m2 : chances bits r₂ ∈ littleLeaning.one := by
    rw [littleLeaning, h1]
    exact r₂_mem
  have m3 : onTheirOwn (chances bits r₁) (chances bits r₂) ∈ littleLeaning.two := h3 1 _ m1 _ m2
  have m4 := step_mem_two littleLeaning h0 h5 m3
  change (quantum bits).step _ ∈ _ at m4
  rwa [on_their_own bits_full r₁_density r₂_density,
    step_table bits_full (r₁_density.kronecker r₂_density)] at m4

theorem heard_at (s : Both (Fin 3)) (q : Fin 3) (b : Bool) (x : Fin 1 → Fin 3)
    (a : Fin 1 → Bool) : andTheOneAt 1 (rowOfTwo s) q b x a = s (x 0) (a 0) q b := rfl

/-- **Without 4.** Take quantum bits that are asked for their spin along three lines at right
angles. Let one thing be in just those ways in which the chance of yes lies from one quarter to
three quarters for each of the three questions, and let many be together in just the ways that come
about from things each on its own by steps of two and by tosses. Then all eight demands are met but
the number 4, *still things*, and this one is not. -/
theorem littleLeaning_meets (j : Fin 8) : Asked littleLeaning j ↔ j ≠ 4 := by
  have hm := within_meets bits_full box_bits (box_mix (fun _ : Fin 3 => 1 / 2) (1 / 4))
    (box_apart _ (by norm_num))
  refine ⟨?_, hm j⟩
  rintro h rfl
  have h0 : Asked littleLeaning 0 := hm 0 (by decide)
  have hc : ChancesOfTwo after := chances_rowOfTwo.mp (h0 2 _ after_mem)
  have h1 := h 1 _ after_mem 1 2 false (5 / 8) (by norm_num) (fun x => by
    rw [sum_one_place]
    change ∑ b, after (x 0) b 2 false = 5 / 8
    rw [Fintype.sum_bool, hc.other_by_itself 2 false (x 0) 0, after_yes, after_no]
    norm_num)
  obtain ⟨c, hcm, h2⟩ := (comes_about_few (box_mix _ _) h1).2 rfl
  have h3 := h2 (fun _ => 0) fun _ => true
  change after 0 true 2 false / (5 / 8) = c 0 true at h3
  rw [after_yes] at h3
  have h4 := (abs_le.mp (hcm.2 0)).2
  rw [← h3] at h4
  norm_num at h4

theorem littleLeaning_noQuantumThing : NoQuantumThing littleLeaning.one :=
  within_noQuantumThing (box_mix _ _) (box_noQuantumThing _ (by norm_num))

end HalfATrade.AnyNumber.CanBe
