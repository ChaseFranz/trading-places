import TradingPlaces.Proof.AnyNumberTableHeard
import TradingPlaces.Proof.FourDemandsWords

/-!
# Four demands: the way back, from quantum things to the demands (part 5)

**What is proved here.** Let a full list of questions be given for quantum things with `N` levels,
and a kind of thing that is half traded as such things are (`HalfTradedAs`). Then

* `quantum_of_steps` and `quantum_of_what_comes_about`: each way of `n` things that comes of
  steps, and each that can come about by steps, tosses and asking, is a way of `n` quantum things;
* `demand_zero_of_quantum`, `demand_two_of_quantum`, `demand_three_of_quantum`: the demands 0, 2
  and 3 are met.

**The way, in plain words.** Things that are each on their own, in the ways of the density
matrices `r i`, have the table of the product of these matrices (`allApart_table`). Whatever the
others are asked and answer, the two that take a step have the table of a Hermitian matrix. So the
step is half the trade of the two, and the whole is turned by half the trade at two places
(`stepAmong_table`). This leads from density matrices to density matrices. A toss mixes two of
them, and what is left when one has answered is again a density matrix, once it is scaled. Half
the trade done twice is the trade, and half the trade leaves alone what the trade leaves alone.
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {K : KindOfThing Q}

/-! ## Tables of things that are each on their own, and of a step of two -/

/-- Things that are each on their own, the one at `i` in the way of the Hermitian matrix `r i`,
have the table of the product of these matrices, for a full list of questions. -/
theorem allApart_table (hE : FullList E) {r : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hr : ∀ i, (r i).IsHermitian) :
    allApart (fun i => chances E (r i)) = tableOfRow E (product r) := by
  funext x a
  simp only [allApart, tableOfRow, chances]
  rw [answerOfRow_eq, product_mul, trace_product]
  have h : ∀ i, (((r i * answer E (x i) (a i)).trace.re : ℝ) : ℂ) =
      (r i * answer E (x i) (a i)).trace :=
    fun i => ofReal_trace_mul (hr i) (answer_isHermitian hE (x i) (a i))
  rw [← Finset.prod_congr rfl fun i _ => h i, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **A step of two among others is half the trade of the two:** for a full list, for a kind of
thing that is half traded as quantum things are, for a Hermitian matrix and for two different
places. -/
theorem stepAmong_table (hE : FullList E) (hK : HalfTradedAs E K) {R : Mat N n} (hR : R.IsHermitian)
    {i j : Fin n} (hij : i ≠ j) :
    stepAmong K.step i j (tableOfRow E R) = tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) := by
  funext x a
  rw [stepAmong, theTwoAt_table E R hij x a, hK.2 _ (pairOnce_isHermitian hE hR i j x a),
    ← pairOnce_halfAt, ← table_of_the_two E _ hij x a]

/-! ## What comes about is quantum -/

/-- Things that are each on their own, each in a way of a quantum thing, are together in a way of
so many quantum things. The list of questions is full. -/
theorem allApart_mem (hE : FullList E) {x : Fin n → Way Q} (h : ∀ i, x i ∈ quantumWays E) :
    allApart x ∈ quantumRows E n := by
  choose r hr hx using h
  refine ⟨product r, ⟨product_posSemidef fun i => (hr i).not_below, ?_⟩, ?_⟩
  · rw [trace_product]
    exact Finset.prod_eq_one fun i _ => (hr i).trace_one
  · rw [← allApart_table hE fun i => (hr i).not_below.isHermitian]
    exact congrArg allApart (funext hx)

/-- A step of two different ones leads from ways of `n` quantum things to such ways, for a full
list and a kind of thing that is half traded as quantum things are. -/
theorem stepAmong_mem (hE : FullList E) (hK : HalfTradedAs E K) {w : Row Q n}
    (hw : w ∈ quantumRows E n) {i j : Fin n} (hij : i ≠ j) :
    stepAmong K.step i j w ∈ quantumRows E n := by
  obtain ⟨R, hR, rfl⟩ := hw
  rw [stepAmong_table hE hK hR.not_below.isHermitian hij]
  exact ⟨_, density_halfAt_turn i j hR, rfl⟩

/-- **What comes of steps is quantum.** For a full list and a kind of thing that is half traded as
quantum things are: begin with `n` things, each on its own in one of its ways, and let any two
take a step, as often as one likes. Each way that comes of it is a way of `n` quantum things. -/
theorem quantum_of_steps (hE : FullList E) (hK : HalfTradedAs E K) {w : Row Q n}
    (h : ComesOfSteps K w) : w ∈ quantumRows E n := by
  induction h with
  | apart x h => exact allApart_mem hE fun i => hK.1 (h i)
  | step i j hij _ ih => exact stepAmong_mem hE hK ih hij

/-- **What can come about is quantum.** For a full list and a kind of thing that is half traded as
quantum things are: each way of `n` things that can come about by steps of any two, by tosses, and
by asking one of the things and going by what it answers, is a way of `n` quantum things. -/
theorem quantum_of_what_comes_about (hE : FullList E) (hK : HalfTradedAs E K) {w : Row Q n}
    (h : ComesAbout K n w) : w ∈ quantumRows E n := by
  induction h with
  | apart x h => exact allApart_mem hE fun i => hK.1 (h i)
  | step i j hij _ ih => exact stepAmong_mem hE hK ih hij
  | toss c h0 h1 _ _ ihw ihv =>
    obtain ⟨R, hR, rfl⟩ := ihw
    obtain ⟨S, hS, rfl⟩ := ihv
    exact ⟨_, hR.mix hS h0 h1, tableOfRow_toss E R S c⟩
  | heard i q b m hm _ hs ih =>
    obtain ⟨R, hR, rfl⟩ := ih
    have h1 : (leftOnce i R (answer E q b)).trace.re = m := by
      rw [← sum_andTheOneAt E i R q b fun _ => q]
      exact hs _
    rw [andTheOneAt_scaled]
    refine ⟨_, ?_, rfl⟩
    rw [← h1] at hm ⊢
    exact density_leftOnce i hR.not_below (hE.not_below q b) hm

/-- **To no other.** For a full list and a kind of thing that is half traded as quantum things
are: what can come about for `n` of the things comes near only to ways in which `n` quantum things
can be together. This is the easy half of claim T. -/
theorem closure_of_what_comes_about (hE : FullList E) (hK : HalfTradedAs E K) (n : ℕ) :
    closure {w : Row Q n | ComesAbout K n w} ⊆ quantumRows E n :=
  closure_minimal (fun _ h => quantum_of_what_comes_about hE hK h) (closed_quantumRows E n)

/-! ## The demands -/

/-- **The demand 0 is met,** by chance, whatever happens: for a full list and a kind of thing that
is half traded as quantum things are. -/
theorem demand_zero_of_quantum (hE : FullList E) (hK : HalfTradedAs E K) : Asks K 0 := by
  intro n w hw
  obtain ⟨R, hR, rfl⟩ := quantum_of_steps hE hK hw
  exact chances_of_row hE hR

/-- Also what can come about by tosses and by asking comes by chance. The list is full, and the
kind of thing is half traded as quantum things are. -/
theorem chances_of_what_comes_about (hE : FullList E) (hK : HalfTradedAs E K) {w : Row Q n}
    (h : ComesAbout K n w) : ChancesOfRow w := by
  obtain ⟨R, hR, rfl⟩ := quantum_of_what_comes_about hE hK h
  exact chances_of_row hE hR

/-- Half the trade, done twice to a matrix of pairs, is the trade. -/
theorem halfSwap_twice {m : Type*} [Fintype m] [DecidableEq m] (R : Matrix (m × m) (m × m) ℂ) :
    halfSwap m * (halfSwap m * R * (halfSwap m)ᴴ) * (halfSwap m)ᴴ = swap m * R * swap m := by
  have h : (halfSwap m)ᴴ * (halfSwap m)ᴴ = swap m := by
    rw [← Matrix.conjTranspose_mul, halfSwap_mul_halfSwap, swap_conj]
  calc halfSwap m * (halfSwap m * R * (halfSwap m)ᴴ) * (halfSwap m)ᴴ
      = (halfSwap m * halfSwap m) * R * ((halfSwap m)ᴴ * (halfSwap m)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = swap m * R * swap m := by rw [halfSwap_mul_halfSwap, h]

/-- Half the trade leaves alone what the trade leaves alone. -/
theorem halfSwap_leaves {m : Type*} [Fintype m] [DecidableEq m] {R : Matrix (m × m) (m × m) ℂ}
    (h : swap m * R * swap m = R) : halfSwap m * R * (halfSwap m)ᴴ = R := by
  have h1 : swap m * R = R * swap m := by
    have h2 := congrArg (· * swap m) h
    simpa [Matrix.mul_assoc, swap_mul_swap] using h2
  rw [halfSwap_turn, h, h1, sub_self, smul_zero, add_zero]
  module

/-- **The demand 2 is met,** two steps are the trade: for a full list and a kind of thing that is
half traded as quantum things are. -/
theorem demand_two_of_quantum (hE : FullList E) (hK : HalfTradedAs E K) : Asks K 2 := by
  intro x hx y hy
  obtain ⟨r, hr, rfl⟩ := hK.1 hx
  obtain ⟨s, hs, rfl⟩ := hK.1 hy
  have h1 := (hr.kronecker hs)
  rw [on_their_own hE hr hs, hK.2 _ h1.not_below.isHermitian, hK.2 _ h1.turn.not_below.isHermitian,
    halfSwap_twice, swap_kronecker, ← on_their_own hE hs hr]

/-- **The demand 3 is met,** nothing to trade, nothing happens: for a full list and a kind of
thing that is half traded as quantum things are. -/
theorem demand_three_of_quantum (hE : FullList E) (hK : HalfTradedAs E K) : Asks K 3 := by
  intro x hx y hy
  obtain ⟨r, hr, rfl⟩ := hK.1 hx
  obtain ⟨s, hs, rfl⟩ := hK.1 hy
  have h1 := (hr.kronecker hs).mix (hs.kronecker hr) (c := 1 / 2) (by norm_num) (by norm_num)
  rw [eitherWay, on_their_own hE hr hs, on_their_own hE hs hr, ← table_toss,
    hK.2 _ h1.not_below.isHermitian, halfSwap_leaves]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, swap_kronecker]
  rw [add_comm]
  norm_num

/-- **From quantum things back to the demands.** For a full list, a kind of thing that is half
traded as quantum things are meets the demands 0, 2 and 3. If moreover each question asks for
something of its own, it meets all four. -/
theorem demands_of_quantum (hE : FullList E) (hK : HalfTradedAs E K) (h1 : Asks K 1) :
    ∀ i, Asks K i := by
  intro i
  fin_cases i
  · exact demand_zero_of_quantum hE hK
  · exact h1
  · exact demand_two_of_quantum hE hK
  · exact demand_three_of_quantum hE hK

end HalfATrade
