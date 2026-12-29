import TradingPlaces.Proof.FourDemandsGatheredLess

/-!
# Four demands: that no chance falls below nought is not enough by itself (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

In `FourDemandsGatheredLess.lean` three things are used in the place of the first demand. Here it
is shown that the middle one cannot simply be left out: after one step of two that were each on
their own, how likely an answer of the one is must not hang on what the other is asked.

What is proved here, in plain words:

* `never_below_is_not_enough`: there is a kind of thing with two questions such that in each way of
  one thing the chances add up to one, no chance ever falls below nought, whatever steps are taken
  by any number of them, each question asks for something of its own, two steps are the trade, and
  a step changes nothing if a toss has settled which is which. But these things are no quantum
  things asked a full list of questions, with no number of levels: such a list has never just two
  questions.
* `never_below_but_unsteady`: in such a case there are two things, each on its own, such that after
  one step how likely an answer of the one is hangs on what the other is asked.

The way: take a quantum bit and a full list of three questions, each shared evenly by yes and no.
Make two questions of the three. The first is as before. *Yes* to the second is yes to the second
of the three, and *no* to it is no to the third of the three. As ways take those in which these two
chances add up to one. All chances are chances of quantum bits, so none is below nought. But after
a step these two chances need not add up to one any more. (That is seen by hand. What is checked
here is `never_below_but_unsteady`.)
-/

namespace HalfATrade

open Gather AnyNumber Matrix Levels
open scoped Kronecker ComplexOrder

namespace Gather

/-! ## Things that are each on their own, and a step among others, in matrices -/

section Tables

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- The table of matrices side by side: each thing is on its own. (For a full list and Hermitian
matrices.) -/
theorem table_product (hE : FullList E) {r : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hr : ∀ i, (r i).IsHermitian) :
    tableOfRow E (product r) = allApart fun i => chances E (r i) := by
  funext y a
  have h : ∀ i, ((r i * answer E (y i) (a i)).trace.re : ℂ) = (r i * answer E (y i) (a i)).trace :=
    fun i => ofReal_trace_mul (hr i) (answer_isHermitian hE _ _)
  rw [tableOfRow, answerOfRow_eq, product_mul, trace_product, allApart]
  simp only [chances]
  rw [← Complex.ofReal_re (∏ i, _)]
  push_cast
  simp only [h]

/-- **A step among others is half the trade of the two,** if the step is half the trade of the two
once the others have answered. (For any matrix.) -/
theorem stepAmong_table (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N n) {i j : Fin n} (hij : i ≠ j)
    (T : Both Q →ₗ[ℝ] Both Q) (hT : ∀ y a, T (table E (pairOnce E R i j y a)) =
      table E (halfSwap (Fin N) * pairOnce E R i j y a * (halfSwap (Fin N))ᴴ)) :
    stepAmong T i j (tableOfRow E R) = tableOfRow E (halfAt i j * R * (halfAt i j)ᴴ) := by
  funext y a
  rw [stepAmong, theTwoAt_table E R hij, hT, table_of_the_two E _ hij, pairOnce_halfAt]

/-- Half the trade leaves two matrices side by side as they are, taken together with their trade. -/
theorem turn_either (r r' : Matrix (Fin N) (Fin N) ℂ) :
    halfSwap (Fin N) * (r ⊗ₖ r' + r' ⊗ₖ r) * (halfSwap (Fin N))ᴴ = r ⊗ₖ r' + r' ⊗ₖ r := by
  have h1 := swap_kronecker r r'
  have h2 := swap_kronecker r' r
  have h3 : swap (Fin N) * (r ⊗ₖ r') = (r' ⊗ₖ r) * swap (Fin N) := by
    rw [← h1, Matrix.mul_assoc, swap_mul_swap, Matrix.mul_one]
  have h4 : swap (Fin N) * (r' ⊗ₖ r) = (r ⊗ₖ r') * swap (Fin N) := by
    rw [← h2, Matrix.mul_assoc, swap_mul_swap, Matrix.mul_one]
  rw [halfSwap_turn, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h1, h2, h3, h4,
    add_comm ((r' ⊗ₖ r) * swap (Fin N)), sub_self, smul_zero, add_zero, add_comm (r' ⊗ₖ r)]
  module

/-- Half the trade twice is the trade of two matrices side by side. -/
theorem turn_twice (r r' : Matrix (Fin N) (Fin N) ℂ) :
    halfSwap (Fin N) * (halfSwap (Fin N) * (r ⊗ₖ r') * (halfSwap (Fin N))ᴴ) * (halfSwap (Fin N))ᴴ =
      r' ⊗ₖ r := by
  have h : (halfSwap (Fin N))ᴴ * (halfSwap (Fin N))ᴴ = swap (Fin N) := by
    rw [← Matrix.conjTranspose_mul, halfSwap_mul_halfSwap, swap_conj]
  calc _ = halfSwap (Fin N) * halfSwap (Fin N) * (r ⊗ₖ r') *
        ((halfSwap (Fin N))ᴴ * (halfSwap (Fin N))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [halfSwap_mul_halfSwap, h, swap_kronecker]

end Tables

/-! ## Two questions made of three -/

/-- Which of the three questions is asked for an answer to the two. -/
def asksFor : Fin 2 → Bool → Fin 3
  | 0, _ => 0
  | 1, true => 1
  | 1, false => 2

/-- One thing, read with the two questions. -/
def readOne : Way (Fin 3) →ₗ[ℝ] Way (Fin 2) where
  toFun x := fun q b => x (asksFor q b) b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two things, read with the two questions. -/
def readTwo : Both (Fin 3) →ₗ[ℝ] Both (Fin 2) where
  toFun s := fun p b q d => s (asksFor p b) b (asksFor q d) d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Any number of things, read with the two questions. -/
def readRow {n : ℕ} (w : Row (Fin 3) n) : Row (Fin 2) n :=
  fun y a => w (fun i => asksFor (y i) (a i)) a

theorem readOne_apply (x : Way (Fin 3)) (q : Fin 2) (b : Bool) :
    readOne x q b = x (asksFor q b) b := rfl

theorem readTwo_apply (s : Both (Fin 3)) (p : Fin 2) (b : Bool) (q : Fin 2) (d : Bool) :
    readTwo s p b q d = s (asksFor p b) b (asksFor q d) d := rfl

/-- What one reads with the two questions tells all, for a list with steady sums. -/
theorem readOne_tells {x : Way (Fin 3)} (hx : x ∈ steadySums (Fin 3))
    (h : ∀ q b, x (asksFor q b) b = 0) : x = 0 := by
  have h0 := h 0 true
  have h1 := h 0 false
  have h2 := h 1 true
  have h3 := h 1 false
  have e1 := hx 0 1
  have e2 := hx 0 2
  simp only [asksFor] at h0 h1 h2 h3
  funext q b
  fin_cases q <;> cases b <;> simp only [Pi.zero_apply] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- And so for two things, for a steady pair. -/
theorem readTwo_tells {s : Both (Fin 3)} (hs : s ∈ steadyPairs (Fin 3)) (h : readTwo s = 0) :
    s = 0 := by
  have h1 : ∀ q d, (fun p b => s p b (asksFor q d) d) = 0 := fun q d =>
    readOne_tells (fun p p' => hs.2 _ _ p p') fun p b =>
      congrFun (congrFun (congrFun (congrFun h p) b) q) d
  funext p b
  exact readOne_tells (x := s p b) (fun q q' => hs.1 p b q q') fun q d =>
    congrFun (congrFun (h1 q d) p) b

theorem readRow_apart {n : ℕ} (x : Fin n → Way (Fin 3)) :
    readRow (allApart x) = allApart fun i => readOne (x i) := rfl

/-- The two at `i` and `j` among others, read with the two questions. -/
theorem theTwoAt_readRow {n : ℕ} (w : Row (Fin 3) n) (i j : Fin n) (y : Fin n → Fin 2)
    (a : Fin n → Bool) : theTwoAt (readRow w) i j y a =
      readTwo (theTwoAt w i j (fun m => asksFor (y m) (a m)) a) := by
  funext p b q d
  have h : (fun m => asksFor (Function.update (Function.update y i p) j q m)
      (Function.update (Function.update a i b) j d m)) =
        Function.update (Function.update (fun m => asksFor (y m) (a m)) i (asksFor p b)) j
          (asksFor q d) := by
    funext m
    by_cases hj : m = j
    · subst hj
      simp only [Function.update_self]
    · by_cases hi : m = i
      · subst hi
        simp only [Function.update_of_ne hj, Function.update_self]
      · simp only [Function.update_of_ne hj, Function.update_of_ne hi]
  simp only [theTwoAt, readRow, readTwo_apply, h]

/-! ## The step -/

/-- The Hermitian matrices of pairs, as a real space. -/
def hermitianPairs (N : ℕ) : Submodule ℝ (PairMat N) where
  carrier := {R | R.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' h h' := h.add h'
  smul_mem' c R (h : R.IsHermitian) := by
    change (c • R).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, star_trivial]

/-- **There is a step** that goes along with sums and does half the trade to what one reads of each
Hermitian matrix with the two questions. (For a full list of three questions.) -/
theorem exists_read_step {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (hE : FullList E) :
    ∃ T : Both (Fin 2) →ₗ[ℝ] Both (Fin 2), ∀ R : PairMat 2, R.IsHermitian →
      T (readTwo (table E R)) = readTwo (table E (halfSwap (Fin 2) * R * (halfSwap (Fin 2))ᴴ)) := by
  let f : hermitianPairs 2 →ₗ[ℝ] Both (Fin 2) :=
    (readTwo ∘ₗ tableMap E) ∘ₗ (hermitianPairs 2).subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨R, hR⟩ h
    have h1 : table E R = 0 := readTwo_tells (table_steady E R) h
    have h2 : table E R = table E (0 : PairMat 2) := h1.trans (map_zero (tableMap E)).symm
    exact Subtype.ext (pair_table_tells hE hR Matrix.isHermitian_zero h2)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨(readTwo ∘ₗ tableMap E) ∘ₗ turnMap 2 ∘ₗ (hermitianPairs 2).subtype ∘ₗ g, fun R hR => ?_⟩
  have h : g (readTwo (table E R)) = ⟨R, hR⟩ := LinearMap.congr_fun hg ⟨R, hR⟩
  simp only [LinearMap.comp_apply, h]
  rfl

/-! ## The kind of thing -/

/-- Off the middle, by a little, in the direction of any Hermitian matrix with the trace nought. -/
theorem exists_off_middle {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.IsHermitian) (h0 : D.trace = 0) :
    ∃ t : ℝ, 0 < t ∧ Density ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • D) := by
  obtain ⟨c, hc, h1, -⟩ := exists_bound hD
  refine ⟨(2 * c)⁻¹, by positivity, ?_, ?_⟩
  · have h2 := h1.smul (a := (2 * c : ℝ)⁻¹) (by positivity)
    convert h2 using 1
    rw [smul_add, smul_smul]
    congr 2
    field_simp
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_smul, h0, smul_zero,
      add_zero, Fintype.card_fin, Complex.real_smul]
    norm_num

/-- The chances off the middle, for a question that yes and no share evenly. -/
theorem chances_off_middle {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ q, (E q).trace = 1)
    {D : Matrix (Fin 2) (Fin 2) ℂ} (h0 : D.trace = 0) (t : ℝ) (q : Fin 3) (b : Bool) :
    chances E ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • D) q b =
      1 / 2 + (if b then 1 else -1) * (t * (D * E q).trace.re) := by
  have h1 : (answer E q b).trace.re = 1 := by
    cases b
    · simp only [answer]
      rw [Matrix.trace_sub, Matrix.trace_one, ht, Fintype.card_fin]
      norm_num
    · simp only [answer]
      rw [ht, Complex.one_re]
  have h2 : (D * answer E q b).trace.re = (if b then 1 else -1) * (D * E q).trace.re := by
    cases b
    · simp only [answer]
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, h0]
      simp
    · simp [answer]
  simp only [chances, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, h1, h2]
  ring

/-- A quantum bit read with two questions made of three, in the ways in which the chances add up to
one. -/
def readBits (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (T : Both (Fin 2) →ₗ[ℝ] Both (Fin 2)) :
    KindOfThing (Fin 2) where
  ways := {x | (∃ r, Density r ∧ readOne (chances E r) = x) ∧ ∀ q, x q true + x q false = 1}
  step := T

section Bits

variable {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} {T : Both (Fin 2) →ₗ[ℝ] Both (Fin 2)}

/-- Whatever comes of steps is read off a matrix that is not below nought. -/
theorem read_of_steps (hE : FullList E) (hT : ∀ R : PairMat 2, R.IsHermitian →
      T (readTwo (table E R)) = readTwo (table E (halfSwap (Fin 2) * R * (halfSwap (Fin 2))ᴴ)))
    {n : ℕ} {w : Row (Fin 2) n} (hw : ComesOfSteps (readBits E T) w) :
    ∃ R : Mat 2 n, R.PosSemidef ∧ readRow (tableOfRow E R) = w := by
  induction hw with
  | apart x hx =>
    choose r hr hrx using fun i => (hx i).1
    refine ⟨product r, product_posSemidef fun i => (hr i).not_below, ?_⟩
    rw [table_product hE fun i => (hr i).not_below.isHermitian, readRow_apart]
    simp only [hrx]
  | step i j hij _ ih =>
    obtain ⟨R, hR, rfl⟩ := ih
    refine ⟨_, halfAt_turn_posSemidef i j hR, ?_⟩
    funext y a
    have h1 := hT _ (pairOnce_isHermitian hE hR.isHermitian i j (fun m => asksFor (y m) (a m)) a)
    change _ = T (theTwoAt (readRow (tableOfRow E R)) i j y a) (y i) (a i) (y j) (a j)
    rw [theTwoAt_readRow, theTwoAt_table E R hij, h1, readRow, table_of_the_two E _ hij,
      pairOnce_halfAt]
    rfl

/-- Two that are each on their own, read off the matrices side by side. -/
theorem read_own (hE : FullList E) {r r' : Matrix (Fin 2) (Fin 2) ℂ} (hr : Density r)
    (hr' : Density r') :
    onTheirOwn (readOne (chances E r)) (readOne (chances E r')) = readTwo (table E (r ⊗ₖ r')) := by
  rw [← on_their_own hE hr hr']
  rfl

end Bits

end Gather

/-- **That no chance falls below nought is not enough by itself.** There is a kind of thing with
two questions such that

* in each way of one thing no chance is below nought, and those of yes and no add up to one,
* no chance is ever below nought, whatever steps are taken by any two of any number of these things
  that begin each on its own,
* each question asks for something of its own, two steps are the trade for two that are each on
  their own, and a step changes nothing if a toss has settled which of the two is in which way,

and these things are not quantum things that are asked a full list of questions, with no number of
levels. -/
theorem never_below_is_not_enough : ∃ K : KindOfThing (Fin 2),
    (∀ x ∈ K.ways, ChancesOfOne x) ∧ NeverBelow K ∧ Asks K 1 ∧ Asks K 2 ∧ Asks K 3 ∧
      ¬∃ (N : ℕ) (E : Fin 2 → Matrix (Fin N) (Fin N) ℂ), FullList E ∧ K.ways ⊆ quantumWays E := by
  obtain ⟨E, hE, ht⟩ :
      ∃ E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, FullList E ∧ ∀ q, (E q).trace = 1 := by
    obtain ⟨E, hE, ht⟩ := exists_fullList 2 (by norm_num)
    exact ⟨E, hE, fun q => (ht q).trans (by norm_num)⟩
  obtain ⟨T, hT⟩ := exists_read_step hE
  have hherm : ∀ {r r' : Matrix (Fin 2) (Fin 2) ℂ}, Density r → Density r' →
      (r ⊗ₖ r').IsHermitian :=
    fun hr hr' => (hr.kronecker hr').not_below.isHermitian
  refine ⟨readBits E T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨⟨r, hr, rfl⟩, hx⟩
    exact ⟨fun q a => (chances_of_one hE hr).not_below _ _, hx⟩
  · intro n w hw y a
    obtain ⟨R, hR, rfl⟩ := read_of_steps hE hT hw
    exact tableOfRow_nonneg hE hR _ _
  · -- each question asks for something of its own
    have h0 : Density ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (0 : ℝ) • 0) := by
      rw [smul_zero, add_zero]
      refine ⟨Matrix.PosSemidef.one.smul (by norm_num), ?_⟩
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
      norm_num
    have key : ∀ (q : Fin 2) (D : Matrix (Fin 2) (Fin 2) ℂ), D.IsHermitian → D.trace = 0 →
        (∀ b, (D * E (asksFor q b)).trace.re = 2) →
        (∀ p, p ≠ q → ∀ b, (D * E (asksFor p b)).trace.re = 0) →
        ∃ x ∈ (readBits E T).ways, ∃ y ∈ (readBits E T).ways,
          x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p := by
      intro q D hD hD0 hq hp
      obtain ⟨t, ht0, hr⟩ := exists_off_middle hD hD0
      have e1 : ∀ p b, readOne (chances E
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (0 : ℝ) • 0)) p b = 1 / 2 := fun p b => by
        rw [readOne_apply, chances_off_middle ht (Matrix.trace_zero _ _)]
        simp
      have e2 : ∀ b, readOne (chances E
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • D)) q b =
            1 / 2 + (if b then 1 else -1) * (t * 2) := fun b => by
        rw [readOne_apply, chances_off_middle ht hD0, hq]
      have e3 : ∀ p, p ≠ q → ∀ b,
          readOne (chances E ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • D)) p b = 1 / 2 :=
        fun p hpq b => by
          rw [readOne_apply, chances_off_middle ht hD0, hp p hpq]
          simp
      refine ⟨_, ⟨⟨_, h0, rfl⟩, fun p => by rw [e1, e1]; norm_num⟩, _, ⟨⟨_, hr, rfl⟩, fun p => ?_⟩,
        fun h => ?_, fun p hpq => ?_⟩
      · by_cases hpq : p = q
        · subst hpq
          rw [e2, e2]
          simp only [ite_true, Bool.false_eq_true, ite_false]
          ring
        · rw [e3 p hpq, e3 p hpq]
          norm_num
      · have h1 := congrFun h true
        rw [e1, e2] at h1
        simp only [ite_true] at h1
        linarith
      · funext b
        rw [e1, e3 p hpq]
    intro q
    obtain ⟨D₀, h1, h2, h3, h4⟩ := exists_direction hE 0
    obtain ⟨D₁, k1, k2, k3, k4⟩ := exists_direction hE 1
    obtain ⟨D₂, l1, l2, l3, l4⟩ := exists_direction hE 2
    fin_cases q
    · refine key 0 D₀ h1 h2 (fun b => ?_) fun p hp b => ?_
      · simp only [asksFor]
        rw [h3]
        rfl
      · obtain rfl : p = 1 := by omega
        cases b <;> simp only [asksFor]
        · rw [h4 2 (by decide), Complex.zero_re]
        · rw [h4 1 (by decide), Complex.zero_re]
    · refine key 1 (D₁ + D₂) (k1.add l1) (by rw [Matrix.trace_add, k2, l2, add_zero]) (fun b => ?_)
        fun p hp b => ?_
      · cases b <;> simp only [asksFor]
        · rw [Matrix.add_mul, Matrix.trace_add, k4 2 (by decide), l3, zero_add]
          rfl
        · rw [Matrix.add_mul, Matrix.trace_add, k3, l4 1 (by decide), add_zero]
          rfl
      · obtain rfl : p = 0 := by omega
        simp only [asksFor]
        rw [Matrix.add_mul, Matrix.trace_add, k4 0 (by decide), l4 0 (by decide), add_zero,
          Complex.zero_re]
  · -- two steps are the trade
    rintro x ⟨⟨r, hr, rfl⟩, -⟩ y ⟨⟨r', hr', rfl⟩, -⟩
    change T (T _) = _
    have h1 := hherm hr hr'
    have h2 : (halfSwap (Fin 2) * (r ⊗ₖ r') * (halfSwap (Fin 2))ᴴ).IsHermitian :=
      Matrix.isHermitian_mul_mul_conjTranspose _ h1
    rw [read_own hE hr hr', hT _ h1, hT _ h2, turn_twice, read_own hE hr' hr]
  · -- nothing to trade, nothing happens
    rintro x ⟨⟨r, hr, rfl⟩, -⟩ y ⟨⟨r', hr', rfl⟩, -⟩
    change T _ = _
    have h1 : eitherWay (readOne (chances E r)) (readOne (chances E r')) =
        (1 / 2 : ℝ) • readTwo (table E (r ⊗ₖ r' + r' ⊗ₖ r)) := by
      have e : table E (r ⊗ₖ r' + r' ⊗ₖ r) = table E (r ⊗ₖ r') + table E (r' ⊗ₖ r) :=
        map_add (tableMap E) _ _
      rw [eitherWay, read_own hE hr hr', read_own hE hr' hr, e, map_add]
      funext p b q d
      simp only [toss, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [h1, map_smul, hT _ ((hherm hr hr').add (hherm hr' hr)), turn_either]
  · -- two questions are never a full list
    rintro ⟨N, E', hE', -⟩
    have h := hE'.card_add_one
    simp only [Fintype.card_fin] at h
    have h1 : N < 2 := by nlinarith
    interval_cases N <;> omega

/-- **Never below nought, but unsteady.** There is a kind of thing with two questions whose ways
have chances, for which no chance ever falls below nought, whatever steps are taken by any two of
any number of these things, and which meets the demands 1, 2 and 3. But there are two ways such
that for two things in these ways, each on its own, after one step how likely an answer of the one
is hangs on what the other is asked, one way round or the other. (This rests on the theorem of
part 2.) -/
theorem never_below_but_unsteady : ∃ K : KindOfThing (Fin 2),
    (∀ x ∈ K.ways, ChancesOfOne x) ∧ NeverBelow K ∧ Asks K 1 ∧ Asks K 2 ∧ Asks K 3 ∧
      ∃ x ∈ K.ways, ∃ y ∈ K.ways, K.step (onTheirOwn x y) ∉ steadyPairs (Fin 2) := by
  obtain ⟨K, h1, h0, d1, d2, d3, h⟩ := never_below_is_not_enough
  refine ⟨K, h1, h0, d1, d2, d3, ?_⟩
  by_contra hu
  push Not at hu
  obtain ⟨N, -, E, hE, hK, -⟩ :=
    less_is_enough (Fin 2) K ⟨fun x hx => (h1 x hx).add_up, hu⟩ h0 d1 d2 d3
  exact h ⟨N, E, hE, hK⟩

end HalfATrade
