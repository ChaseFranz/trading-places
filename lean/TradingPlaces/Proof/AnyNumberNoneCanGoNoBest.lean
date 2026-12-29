import TradingPlaces.Proof.AnyNumberNoneCanGoCoins
import TradingPlaces.Proof.ThingsNeverTheSame

/-!
# None of the eight can go: not all questions at their best at once (part 4, beyond claim P)

**What is proved here.**

* `not_all_at_an_end`: take a full list of questions with one question at least, and one quantum
  thing. There is no density matrix in which each question of the list is as likely to get a yes as
  it can be at all, or else as unlikely.
* `noQuantumThing_of_best`, `noQuantumThing_of_worst`: so if among the ways of one thing there is
  one that is the best for all questions at once, or the worst, the thing is no quantum thing,
  whatever the number of levels and the full list.
* `still_noQuantumThing`, `alike_noQuantumThing`: this is so for the worlds `still` and `alike`,
  with any finite number of questions from one on.

**The way, in plain words.** Let a density matrix `r` be the best for the question with the matrix
`E`, and let `c` be the chance of its yes. Then `c` times the matrix one less `E` is not below
nought, and the trace of its product with `r` is nought. So the product is nought, and `r E` is
`c r`. The same goes for the worst. If this holds for all questions of a full list, then `r` times
any matrix is a multiple of `r`. With two levels or more this makes `r` nought.
-/

namespace HalfATrade.AnyNumber.CanBe

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- If a matrix with two rows or more, multiplied by any matrix, is a multiple of itself, then there
is a nought in each place of its diagonal. -/
theorem diagonal_zero {r : Matrix (Fin N) (Fin N) ℂ} (hN : 2 ≤ N)
    (h : ∀ A : Matrix (Fin N) (Fin N) ℂ, ∃ c : ℂ, r * A = c • r) (i : Fin N) : r i i = 0 := by
  by_contra h0
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨b, hb⟩ := exists_ne i
  obtain ⟨c, hc⟩ := h (Matrix.single i i 1)
  obtain ⟨d, hd⟩ := h (Matrix.single i b 1)
  have h1 := congrFun (congrFun hc i) i
  have h2 := congrFun (congrFun hc i) b
  have h3 := congrFun (congrFun hd i) b
  rw [Matrix.mul_single_apply_same, Matrix.smul_apply, smul_eq_mul, mul_one] at h1 h3
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, Matrix.smul_apply, smul_eq_mul] at h2
  have h4 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h1
    exact h0 h1
  have h5 : r i b = 0 := (mul_eq_zero.mp h2.symm).resolve_left h4
  rw [h5, mul_zero] at h3
  exact h0 h3

/-- If a density matrix gives a question the best chance of yes of all density matrices, or the
worst, then the product with the matrix of the question is a multiple of the density matrix. -/
theorem at_an_end (hE : FullList E) {r : Matrix (Fin N) (Fin N) ℂ} (hr : Density r) (q : Q)
    (h : (∀ r', Density r' → (r' * E q).trace.re ≤ (r * E q).trace.re) ∨
      ∀ r', Density r' → (r * E q).trace.re ≤ (r' * E q).trace.re) :
    r * E q = ((r * E q).trace.re : ℂ) • r := by
  have hherm : (E q).IsHermitian := (hE.not_below q true).isHermitian
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (r * E q).trace.re := ⟨_, rfl⟩
  have hU : (c • (1 : Matrix (Fin N) (Fin N) ℂ) - E q).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)).sub hherm
  have e1 : ∀ r' : Matrix (Fin N) (Fin N) ℂ, r'.trace = 1 →
      (r' * (c • (1 : Matrix (Fin N) (Fin N) ℂ) - E q)).trace.re = c - (r' * E q).trace.re := by
    intro r' hr'
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, hr',
      Complex.sub_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
  have h2 : (r * (c • (1 : Matrix (Fin N) (Fin N) ℂ) - E q)).trace = 0 := by
    rw [← ofReal_trace_mul hr.not_below.isHermitian hU, e1 r hr.trace_one, hc, sub_self,
      Complex.ofReal_zero]
  have h3 : r * (c • (1 : Matrix (Fin N) (Fin N) ℂ) - E q) = 0 := by
    rcases h with h | h
    · have h1 : (c • (1 : Matrix (Fin N) (Fin N) ℂ) - E q).PosSemidef := by
        refine posSemidef_of_density hU fun r' hr' => ?_
        rw [e1 r' hr'.trace_one, sub_nonneg, hc]
        exact h r' hr'
      exact PairsCanBe.mul_eq_zero_of_trace hr.not_below h1 h2
    · have h1 : (-(c • (1 : Matrix (Fin N) (Fin N) ℂ) - E q)).PosSemidef := by
        refine posSemidef_of_density hU.neg fun r' hr' => ?_
        rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, e1 r' hr'.trace_one, neg_sub,
          sub_nonneg, hc]
        exact h r' hr'
      have h4 := PairsCanBe.mul_eq_zero_of_trace hr.not_below h1 (by
        rw [Matrix.mul_neg, Matrix.trace_neg, h2, neg_zero])
      rwa [Matrix.mul_neg, neg_eq_zero] at h4
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at h3
  rw [← hc, ← h3, Complex.coe_smul]

/-- **Not all questions at an end at once.** Take a full list of questions with one question at
least. For no density matrix of one quantum thing is each question of the list as likely to get a
yes as it is in any density matrix, or else as unlikely as it is in any. -/
theorem not_all_at_an_end [Fintype Q] [Nonempty Q] (hE : FullList E)
    {r : Matrix (Fin N) (Fin N) ℂ} (hr : Density r) :
    ¬∀ q, (∀ r', Density r' → (r' * E q).trace.re ≤ (r * E q).trace.re) ∨
      ∀ r', Density r' → (r * E q).trace.re ≤ (r' * E q).trace.re := by
  intro h
  have hN : 2 ≤ N := by
    have h1 := hE.card_add_one
    rw [Fintype.card_fin] at h1
    have h2 : 0 < Fintype.card Q := Fintype.card_pos
    by_contra h3
    have h4 : N ≤ 1 := by omega
    have h5 : N ^ 2 ≤ 1 := by
      calc N ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h4 2
        _ = 1 := one_pow 2
    omega
  have key := fun q => at_an_end hE hr q (h q)
  -- so each matrix is a number for `r`
  let S : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) :=
    { carrier := {A | ∃ c : ℂ, r * A = c • r}
      add_mem' := by
        rintro A B ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [Matrix.mul_add, ha, hb, add_smul]⟩
      zero_mem' := ⟨0, by rw [Matrix.mul_zero, zero_smul]⟩
      smul_mem' := by
        rintro d A ⟨a, ha⟩
        exact ⟨d * a, by rw [Matrix.mul_smul, ha, smul_smul]⟩ }
  have hS : Submodule.span ℂ (Set.range (withOne E)) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    rcases o with _ | q
    · exact ⟨1, by simp only [withOne, Matrix.mul_one, one_smul]⟩
    · exact ⟨_, key q⟩
  have hall : ∀ A : Matrix (Fin N) (Fin N) ℂ, ∃ c : ℂ, r * A = c • r := fun A =>
    hS (hE.enough (Submodule.mem_top (x := A)))
  have h0 : r.trace = 0 := Finset.sum_eq_zero fun i _ => diagonal_zero hN hall i
  rw [hr.trace_one] at h0
  exact one_ne_zero h0

/-- **What has a best for all questions at once is no quantum thing.** Let there be finitely many
questions, one at least, and let the set `X` of ways of one thing hold a way in which each question
is as likely to get a yes as in any other way of `X`. Then, whatever the number of levels and the
full list, the ways in `X`, the rim counted in, are not those of a quantum thing. -/
theorem noQuantumThing_of_best [Fintype Q] [Nonempty Q] {X : Set (Way Q)} {x₀ : Way Q} (h0 : x₀ ∈ X)
    (h : ∀ x ∈ X, ∀ q, x q true ≤ x₀ q true) : NoQuantumThing X := by
  intro N E hE he
  have hcl : closure X ⊆ {x | ∀ q, x q true ≤ x₀ q true} := by
    refine closure_minimal h ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_le
      ((continuous_apply true).comp (continuous_apply q)) continuous_const
  have h1 := subset_closure h0
  rw [he] at hcl h1
  obtain ⟨r, hr, rfl⟩ := h1
  exact not_all_at_an_end hE hr fun q => .inl fun r' hr' => hcl ⟨r', hr', rfl⟩ q

/-- **What has a worst for all questions at once is no quantum thing.** Let there be finitely many
questions, one at least, and let the set `X` of ways of one thing hold a way in which each question
is as unlikely to get a yes as in any other way of `X`. Then, whatever the number of levels and the
full list, the ways in `X`, the rim counted in, are not those of a quantum thing. -/
theorem noQuantumThing_of_worst [Fintype Q] [Nonempty Q] {X : Set (Way Q)} {x₀ : Way Q}
    (h0 : x₀ ∈ X) (h : ∀ x ∈ X, ∀ q, x₀ q true ≤ x q true) : NoQuantumThing X := by
  intro N E hE he
  have hcl : closure X ⊆ {x | ∀ q, x₀ q true ≤ x q true} := by
    refine closure_minimal h ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_le continuous_const
      ((continuous_apply true).comp (continuous_apply q))
  have h1 := subset_closure h0
  rw [he] at hcl h1
  obtain ⟨r, hr, rfl⟩ := h1
  exact not_all_at_an_end hE hr fun q => .inr fun r' hr' => hcl ⟨r', hr', rfl⟩ q

theorem chance_one_le {x : Way Q} (hx : ChancesOfOne x) (q : Q) : x q true ≤ 1 := by
  have h1 := hx.add_up q
  have h2 := hx.not_below q false
  linarith

/-- If one thing can be in any way that is chances, it is no quantum thing, whatever the finite
number of questions from one on. -/
theorem allChances_noQuantumThing [Fintype Q] [Nonempty Q] :
    NoQuantumThing {x : Way Q | ChancesOfOne x} := by
  refine noQuantumThing_of_best (x₀ := Worlds.leansBy fun _ => 1)
    (Worlds.chances_leansBy fun _ => by norm_num) fun x hx q => ?_
  refine (chance_one_le hx q).trans (le_of_eq ?_)
  simp only [Worlds.leansBy, Worlds.sg]
  norm_num

theorem still_noQuantumThing [Fintype Q] [Nonempty Q] : NoQuantumThing (still Q).one := by
  rw [still, allWith_one]
  exact allChances_noQuantumThing

theorem alike_noQuantumThing [Fintype Q] [Nonempty Q] : NoQuantumThing (alike Q).one := by
  have h1 : (alike Q).one = {x | ChancesOfOne x} := by
    ext x
    refine ⟨fun h => chances_rowOfOne.mp h.1, fun h => ⟨chances_rowOfOne.mpr h, fun σ y a => ?_⟩⟩
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rfl
  rw [h1]
  exact allChances_noQuantumThing

end HalfATrade.AnyNumber.CanBe
