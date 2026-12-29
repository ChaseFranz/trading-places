import TradingPlaces.Proof.FourDemandsMoreWords
import TradingPlaces.Proof.AnyNumberTableMore

/-!
# Four demands: quantum things meet them (part 5, claim Y, file 1 of 2)

**What is proved here.** Let the matrices `E` be a full list of questions for quantum things with
`N` levels, and let the ways of one thing be ways of such a quantum thing, not all of them
perhaps, and a step half the trade (`HalfTradedAs E K`). Then

* `Names.comesAbout_quantum`: whatever can come about for `n` of the things, by steps, by tosses
  and by asking some of them, is a way of `n` quantum things that are asked `E`. (Here the list
  has to have one question at least.)
* `Names.asks_of_halfTraded`: the demands 0, 2 and 3 are met.
* `Names.exists_step`: there is a linear map of all tables that does half the trade, if the list is
  finite and has one question at least.
* `Names.quantum_kind`: so there is a kind of thing that has all the ways of a quantum thing, whose
  step is half the trade, and that meets the four demands.

**The way, in plain words.** Things that are each on their own are in the product of their density
matrices. A step turns the matrix of all by half the trade of the two, and a density matrix stays
one. A toss mixes two of them. If one of them is asked, what is left for the others is a density
matrix, once it is divided by the chance of the answer. And density matrices give chances.
-/

namespace HalfATrade
namespace Names

open Matrix Complex Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {K : KindOfThing Q}

/-! ## Things of this kind, any number of them -/

/-- Things that are each on their own are in the product of their matrices. -/
theorem allApart_table (hE : FullList E) {r : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hr : ∀ i, (r i).IsHermitian) :
    allApart (fun i => chances E (r i)) = tableOfRow E (product r) := by
  funext y a
  have h : ∀ i, ((chances E (r i) (y i) (a i) : ℝ) : ℂ) = (r i * answer E (y i) (a i)).trace :=
    fun i => ofReal_trace_mul (hr i) (answer_isHermitian hE (y i) (a i))
  rw [tableOfRow, answerOfRow_eq, product_mul, trace_product]
  simp only [← h]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rfl

theorem density_product {r : Fin n → Matrix (Fin N) (Fin N) ℂ} (hr : ∀ i, Density (r i)) :
    Density (product r) :=
  ⟨product_posSemidef fun i => (hr i).not_below, by
    rw [trace_product, Finset.prod_eq_one fun i _ => (hr i).trace_one]⟩

/-- **A step of two among others is half the trade of the two.** This is so for each Hermitian
matrix of all, if the list is full and a step of two is half the trade. -/
theorem stepAmong_table (hE : FullList E) (hK : HalfTradedAs E K) {R : Mat N n}
    (hR : R.IsHermitian) {i j : Fin n} (hij : i ≠ j) :
    stepAmong K.step i j (tableOfRow E R) =
      tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) := by
  funext y a
  rw [stepAmong, theTwoAt_table E R hij, hK.2 _ (pairOnce_isHermitian hE hR i j y a),
    table_of_the_two E _ hij, pairOnce_halfAt]

/-- What comes of steps can come about. -/
theorem comesAbout_of_steps {w : Row Q n} (h : ComesOfSteps K w) : ComesAbout K n w := by
  induction h with
  | apart x hx => exact .apart x hx
  | step i j hij _ ih => exact .step i j hij ih

/-- **Whatever comes about is a way of quantum things.** Let the list be full and hold one
question at least, let the ways of one thing be ways of a quantum thing, and let a step be half
the trade. Then what can come about for `n` of the things is a way of `n` quantum things that are
asked these questions. -/
theorem comesAbout_quantum [Nonempty Q] (hE : FullList E) (hK : HalfTradedAs E K) {w : Row Q n}
    (h : ComesAbout K n w) : w ∈ quantumRows E n := by
  induction h with
  | apart x hx =>
    choose r hr hx' using fun i => hK.1 (hx i)
    refine ⟨product r, density_product hr, ?_⟩
    rw [← allApart_table hE fun i => (hr i).not_below.isHermitian]
    exact congrArg allApart (funext hx')
  | step i j hij _ ih =>
    obtain ⟨R, hR, rfl⟩ := ih
    exact ⟨_, density_halfAt_turn i j hR,
      (stepAmong_table hE hK hR.not_below.isHermitian hij).symm⟩
  | toss c h0 h1 _ _ ihw ihv =>
    obtain ⟨R, hR, rfl⟩ := ihw
    obtain ⟨S, hS, rfl⟩ := ihv
    exact ⟨_, hR.mix hS h0 h1, tableOfRow_toss E R S c⟩
  | heard i q b m hm _ hs ih =>
    obtain ⟨R, hR, rfl⟩ := ih
    have h1 : (leftOnce i R (answer E q b)).trace.re = m := by
      rw [← hs fun _ => Classical.arbitrary Q, sum_andTheOneAt]
    refine ⟨(leftOnce i R (answer E q b)).trace.re⁻¹ • leftOnce i R (answer E q b),
      density_leftOnce i hR.not_below (hE.not_below q b) (by rwa [h1]), ?_⟩
    rw [h1, andTheOneAt_scaled]

/-! ## The demands -/

/-- **Demands 0, 2 and 3.** Let the list be full and hold one question at least, let the ways of
one thing be ways of a quantum thing, and let a step be half the trade. Then after any steps of
any number of things all answers come by chance, two steps are the trade for any two that are each
on their own, and where there is nothing to trade nothing happens. -/
theorem asks_of_halfTraded [Nonempty Q] (hE : FullList E) (hK : HalfTradedAs E K) :
    Asks K 0 ∧ Asks K 2 ∧ Asks K 3 := by
  refine ⟨fun n w hw => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨R, hR, rfl⟩ := comesAbout_quantum hE hK (comesAbout_of_steps hw)
    exact chances_of_row hE hR
  · obtain ⟨r, hr, rfl⟩ := hK.1 hx
    obtain ⟨s, hs, rfl⟩ := hK.1 hy
    have h1 := hr.kronecker hs
    rw [on_their_own hE hr hs, hK.2 _ h1.not_below.isHermitian,
      hK.2 _ h1.turn.not_below.isHermitian, on_their_own hE hs hr, ← swap_kronecker r s]
    congr 1
    have h : (halfSwap (Fin N))ᴴ * (halfSwap (Fin N))ᴴ = swap (Fin N) := by
      rw [← Matrix.conjTranspose_mul, halfSwap_mul_halfSwap, swap_conj]
    calc halfSwap (Fin N) * (halfSwap (Fin N) * (r ⊗ₖ s) * (halfSwap (Fin N))ᴴ) *
          (halfSwap (Fin N))ᴴ = (halfSwap (Fin N) * halfSwap (Fin N)) * (r ⊗ₖ s) *
            ((halfSwap (Fin N))ᴴ * (halfSwap (Fin N))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = swap (Fin N) * (r ⊗ₖ s) * swap (Fin N) := by rw [halfSwap_mul_halfSwap, h]
  · obtain ⟨r, hr, rfl⟩ := hK.1 hx
    obtain ⟨s, hs, rfl⟩ := hK.1 hy
    have h1 := (hr.kronecker hs).mix (hs.kronecker hr) (c := 1 / 2) (by norm_num) (by norm_num)
    rw [eitherWay, on_their_own hE hr hs, on_their_own hE hs hr, ← table_toss,
      hK.2 _ h1.not_below.isHermitian]
    congr 1
    set M := (1 / 2 : ℝ) • (r ⊗ₖ s) + (1 - 1 / 2 : ℝ) • (s ⊗ₖ r) with hM
    have e : swap (Fin N) * M * swap (Fin N) = M := by
      rw [hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, swap_kronecker, swap_kronecker, add_comm]
      norm_num
    have e' : swap (Fin N) * M = M * swap (Fin N) := by
      have h2 := congrArg (· * swap (Fin N)) e
      simpa [Matrix.mul_assoc, swap_mul_swap] using h2
    rw [halfSwap_turn, e, e', sub_self, smul_zero, add_zero]
    module

/-- Demand 1, if a thing has all the ways of a quantum thing asked a full list of questions. -/
theorem asks_questions (hE : FullList E) (hK : K.ways = quantumWays E) : Asks K 1 := by
  intro q
  obtain ⟨r, s, hr, hs, h1, h2⟩ := differ_in_one hE q
  rw [hK]
  exact ⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, h1, h2⟩

/-! ## There are such things -/

/-- **Half the trade as sums with fixed numbers.** For a full list that is finite and holds one
question at least there is a linear map on all tables of two that does half the trade to the table
of each Hermitian matrix. (On other tables it does something, and nobody asks what.) -/
theorem exists_step [Fintype Q] [Nonempty Q] (hE : FullList E) :
    ∃ T : Both Q →ₗ[ℝ] Both Q, ∀ R : PairMat N, R.IsHermitian →
      T (table E R) = table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) := by
  obtain ⟨G, -, -, hG⟩ := exists_read_row hE 2
  let T : Both Q →ₗ[ℝ] Both Q :=
    { toFun := fun s =>
        table E (halfSwap (Fin N) * toTwo (G (rowOfTwo s)) * (halfSwap (Fin N))ᴴ)
      map_add' := fun s t => by
        have h : G (rowOfTwo (s + t)) = G (rowOfTwo s) + G (rowOfTwo t) := map_add G _ _
        have h' : toTwo (G (rowOfTwo s) + G (rowOfTwo t)) =
          toTwo (G (rowOfTwo s)) + toTwo (G (rowOfTwo t)) := rfl
        rw [h, h', Matrix.mul_add, Matrix.add_mul]
        funext p b q d
        simp only [table, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Pi.add_apply]
      map_smul' := fun c s => by
        have h : G (rowOfTwo (c • s)) = c • G (rowOfTwo s) := map_smul G c _
        have h' : toTwo (c • G (rowOfTwo s)) = c • toTwo (G (rowOfTwo s)) := rfl
        rw [h, h', Matrix.mul_smul, Matrix.smul_mul]
        funext p b q d
        rw [table_smul]
        rfl }
  refine ⟨T, fun R hR => ?_⟩
  change table E (halfSwap (Fin N) * toTwo (G (rowOfTwo (table E R))) * (halfSwap (Fin N))ᴴ) = _
  rw [← table_ofTwo, hG _ (ofTwo_isHermitian.mpr hR), toTwo_ofTwo]

/-- **Quantum things meet the four demands.** For each full list of questions that is finite and
holds one question at least there is a kind of thing that has all the ways of a quantum thing
asked these questions, whose step is half the trade, and that meets the four demands. -/
theorem quantum_kind [Fintype Q] [Nonempty Q] (hE : FullList E) :
    ∃ K : KindOfThing Q, K.ways = quantumWays E ∧ HalfTradedAs E K ∧ ∀ i, Asks K i := by
  obtain ⟨T, hT⟩ := exists_step hE
  have h1 : HalfTradedAs E ⟨quantumWays E, T⟩ := ⟨subset_rfl, hT⟩
  obtain ⟨d0, d2, d3⟩ := asks_of_halfTraded hE h1
  refine ⟨⟨quantumWays E, T⟩, rfl, h1, fun i => ?_⟩
  fin_cases i
  · exact d0
  · exact asks_questions hE rfl
  · exact d2
  · exact d3

end Names
end HalfATrade
