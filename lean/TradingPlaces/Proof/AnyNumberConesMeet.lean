import TradingPlaces.Proof.AnyNumberConeParts

/-!
# Any number of things: one more, a step, an answer, and the cones as a whole (part 4)

**What is proved here.** The other parts of what `AnyNumberConeParts.lean` begins, and all of them
together. `M` is a kind of thing and `E` a full list of questions with finitely many questions,
one at least.

* `AnyNumber.coneOf_alone`: one more on its own, by the demand 3.
* `AnyNumber.coneOf_step`: half the trade of any two, by the demands 0, 4, 5 and 6.
* `AnyNumber.coneOf_heard_of`: when one has answered, what is left for the others is in the cone,
  if for the ways themselves no chance is below nought and what is left, scaled by the chance, is
  a way.
* `AnyNumber.coneOf_listed`: this holds for the answers of the list, by the demands 0 and 4.
* `AnyNumber.cones_of_demands`: so all that `Cones` asks for holds for the answers of the list.

**The way, in plain words.** Each part has to be shown for the ways themselves only. There it is
one of the demands, said in matrices. If the chance of an answer is nought, all chances of what is
left are nought, and so what is left is nought.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## One more on its own -/

theorem oneMore_size_left (t : ℝ) (R : Mat N n) (r : Matrix (Fin N) (Fin N) ℂ) :
    withOneMore (t • R) r = t • withOneMore R r := by
  ext k l
  simp only [withOneMore, Matrix.of_apply, Matrix.smul_apply, smul_mul_assoc]

theorem oneMore_size_right (t : ℝ) (R : Mat N n) (r : Matrix (Fin N) (Fin N) ℂ) :
    withOneMore R (t • r) = t • withOneMore R r := by
  ext k l
  simp only [withOneMore, Matrix.of_apply, Matrix.smul_apply, mul_smul_comm]

theorem oneMore_of_nought (R : Mat N n) : withOneMore R (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  ext k l
  simp only [withOneMore, Matrix.of_apply, Matrix.zero_apply, mul_zero]

theorem continuous_oneMoreAlone :
    Continuous fun p : Row Q n × Way Q => oneMoreAlone p.1 p.2 := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  have h1 : Continuous fun c : Way Q => c (x (Fin.last n)) (a (Fin.last n)) :=
    (continuous_apply (a (Fin.last n))).comp (continuous_apply (x (Fin.last n)))
  exact ((continuous_entry _ _).comp continuous_fst).mul (h1.comp continuous_snd)

/-- **One more on its own.** Take a full list with finitely many questions, one at least. Let the
demands 0 and 3 be met, let the ways of one thing, the rim counted in, be those of a quantum
thing, and let there be a way of `n + 1` things. Then a matrix in the cone of `n` things beside
any matrix of one thing that is not below nought is in the cone of `n + 1` things. -/
theorem coneOf_alone [Fintype Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0)
    (d3 : Asked M 3) (h : (M.rows (n + 1)).Nonempty) (hone : closure M.one = quantumWays E)
    {R : Mat N n} (hR : R ∈ coneOf E M n) {r : Matrix (Fin N) (Fin N) ℂ} (hr : r.PosSemidef) :
    withOneMore R r ∈ coneOf E M (n + 1) := by
  rcases nought_or_density hr with rfl | ⟨t, ht, s, hs, rfl⟩
  · rw [oneMore_of_nought]
    exact zero_mem_coneOf hE M d0 h
  · obtain ⟨u, hu, S, hS, rfl⟩ := hR
    rw [oneMore_size_left, oneMore_size_right]
    refine coneOf_size (coneOf_size ⟨1, zero_le_one, _, ⟨?_, ?_⟩, (one_smul _ _).symm⟩ ht) hu
    · exact withOneMore_isHermitian hS.1 hs.not_below.isHermitian
    · rw [table_withOneMore hE hS.1 hs.not_below.isHermitian]
      have h1 : chances E s ∈ closure M.one := by
        rw [hone]
        exact ⟨s, hs, rfl⟩
      exact map_mem_closure₂ continuous_oneMoreAlone hS.2 h1 fun w hw c hc => d3 n w hw c hc

/-! ## A step of any two -/

/-- **A step of any two.** Take a full list with finitely many questions, one at least. Let the
demands 0, 4, 5 and 6 be met, and let a step of two make of each way of two, which is the table of
a Hermitian matrix, the table of half the trade. Then half the trade of any two different ones
leads from the cone of `n` things to the cone of `n` things. -/
theorem coneOf_step [Fintype Q] [Nonempty Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0)
    (d4 : Asked M 4) (d5 : Asked M 5) (d6 : Asked M 6)
    (hs : ∀ s ∈ M.two, ∃ T : PairMat N, T.IsHermitian ∧ table E T = s ∧
      table E (halfSwap (Fin N) * T * (halfSwap (Fin N))ᴴ) = M.step s) {i j : Fin n} (hij : i ≠ j) :
    ∀ R ∈ coneOf E M n, halfAt i j * R * (halfAt i j)ᴴ ∈ coneOf E M n := by
  refine coneOf_to hE M d0 (continuous_turn _) (fun t R => ?_) fun R hR hw => ?_
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · refine mem_coneOf M (halfAt_turn_isHermitian i j hR)
      (step_in_many hE M d0 d4 d5 d6 (fun T hT h => ?_) hR hw hij).2
    obtain ⟨T', hT', h1, h2⟩ := hs _ h
    rw [← h2, pair_table_tells hE hT' hT h1]

/-! ## When one has answered -/

/-- If no chance is below nought and they add up to nought, the matrix is nought. -/
theorem eq_zero_of_chances [Nonempty Q] (hE : FullList E) {S : Mat N n} (hS : S.IsHermitian)
    (h : ∀ x a, 0 ≤ tableOfRow E S x a) (h0 : S.trace.re = 0) : S = 0 := by
  refine table_tells hE hS Matrix.isHermitian_zero ?_
  funext x a
  have h1 := sum_tableOfRow E S x
  rw [h0] at h1
  rw [(Finset.sum_eq_zero_iff_of_nonneg fun a _ => h x a).mp h1 a (Finset.mem_univ a)]
  simp [tableOfRow]

/-- **When one has answered.** Take a full list with finitely many questions, one at least, let
all answers come by chance, and let there be a way of `n` things. Let `A` be the Hermitian matrix
of an answer such that for each way of `n + 1` things no chance of what is left for the others is
below nought, and what is left, scaled by the chance of the answer, is a way of `n` things if this
chance is not nought. Then what is left of each matrix in the cone of `n + 1` things is in the
cone of `n` things. -/
theorem coneOf_heard_of [Fintype Q] [Nonempty Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0)
    (h : (M.rows n).Nonempty) (i : Fin (n + 1)) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (h1 : ∀ R : Mat N (n + 1), R.IsHermitian → tableOfRow E R ∈ M.rows (n + 1) →
      ∀ x a, 0 ≤ tableOfRow E (leftOnce i R A) x a)
    (h2 : ∀ R : Mat N (n + 1), R.IsHermitian → tableOfRow E R ∈ M.rows (n + 1) →
      (leftOnce i R A).trace.re ≠ 0 →
        tableOfRow E ((leftOnce i R A).trace.re⁻¹ • leftOnce i R A) ∈ M.rows n) :
    ∀ R ∈ coneOf E M (n + 1), leftOnce i R A ∈ coneOf E M n := by
  refine coneOf_to hE M d0 (continuous_leftOnce i A) (fun t R => leftOnce_real_smul i t R A)
    fun R hR hw => ?_
  have hS := leftOnce_isHermitian i hR hA
  by_cases h0 : (leftOnce i R A).trace.re = 0
  · rw [eq_zero_of_chances hE hS (h1 R hR hw) h0]
    exact zero_mem_coneOf hE M d0 h
  · obtain ⟨q⟩ := ‹Nonempty Q›
    have h3 : 0 ≤ (leftOnce i R A).trace.re := by
      rw [← sum_tableOfRow E _ fun _ => q]
      exact Finset.sum_nonneg fun a _ => h1 R hR hw _ a
    have h4 := coneOf_size (mem_coneOf M (hS.smul (IsSelfAdjoint.all _)) (h2 R hR hw h0)) h3
    rwa [smul_smul, mul_inv_cancel₀ h0, one_smul] at h4

/-- **When one has answered a question of the list.** Take a full list with finitely many
questions, one at least, let the demands 0 and 4 be met, and let there be a way of `n` things.
Then what is left of each matrix in the cone of `n + 1` things, once one of them has answered a
question of the list, is in the cone of `n` things. -/
theorem coneOf_listed [Fintype Q] [Nonempty Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0)
    (d4 : Asked M 4) (h : (M.rows n).Nonempty) (i : Fin (n + 1)) (q : Q) (b : Bool) :
    ∀ R ∈ coneOf E M (n + 1), leftOnce i R (answer E q b) ∈ coneOf E M n := by
  refine coneOf_heard_of hE M d0 h i (answer_isHermitian hE q b) (fun R _ hw x a => ?_)
    fun R _ hw h0 => ?_
  · rw [← andTheOneAt_table]
    exact (d0 _ _ hw).not_below _ _
  · rw [← andTheOneAt_scaled]
    exact d4 n _ hw i q b _ h0 fun x => sum_andTheOneAt E i R q b x

/-! ## All parts together -/

/-- **The cones of a kind of thing.** Take a full list with finitely many questions, one at least.
Let the eight demands be met for any number of things, let the ways of one thing, the rim counted
in, be those of a quantum thing, and let a step of two make of each way of two, which is the table
of a Hermitian matrix, the table of half the trade. Then the sizes of the matrices of the ways,
the rim counted in, are cones for any number of things, heard with the answers of the list. -/
theorem cones_of_demands {Q : Type} [Fintype Q] [Nonempty Q] {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (hE : FullList E) (M : Many Q) (h : ∀ i, Asked M i) (hone : closure M.one = quantumWays E)
    (hs : ∀ s ∈ M.two, ∃ T : PairMat N, T.IsHermitian ∧ table E T = s ∧
      table E (halfSwap (Fin N) * T * (halfSwap (Fin N))ᴴ) = M.step s) :
    Cones (listed E) (coneOf E M) := by
  have hne := rows_nonempty M (h 0) (h 2) (h 3) (h 4)
  exact
    { hermitian := fun n R hR => coneOf_hermitian hR
      closed := fun n => closed_coneOf hE M (h 0)
      add := fun n R hR S hS => coneOf_add M (h 1) hR hS
      size := fun n R hR t ht => coneOf_size hR ht
      none_there := coneOf_none hE M (h 0) (hne 0)
      one_there := coneOf_one hE M (h 0) (hne 1) hone
      alone := fun n R hR r hr => coneOf_alone hE M (h 0) (h 3) (hne (n + 1)) hone hR hr
      heard := by
        rintro n R hR i _ ⟨q, b, rfl⟩
        exact coneOf_listed hE M (h 0) (h 4) (hne n) i q b R hR
      step := fun n R hR i j hij => coneOf_step hE M (h 0) (h 4) (h 5) (h 6) hs hij R hR }

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
