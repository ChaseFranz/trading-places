import TradingPlaces.Proof.ThingsOfThingsWords

/-!
# Things of things are things: two quantum things cannot always say the same (part 3)

**What is proved.**

* `PairsCanBe.never_always_the_same`: take quantum things with any finite number of levels, two or
  more, asked any full list of questions. In no way in which two of them can be together do both
  always say the same, whichever question of the list both are asked.

**The way in plain words.** Let `R` be the density matrix of such a pair. That the one never says
yes to `q` while the other says no is this: `R` times the product of the two matrices is nought.
The same goes for no and yes. So `R` cannot tell whether the matrix of the question `q` stands on
the one side or on the other. This goes along with sums, and all matrices are made of those of a
full list. So `R` cannot tell for any matrix `X` whether it stands on the one side or on the other.
Take a product `X Y` on the one side, and carry over first `X`, then `Y`: it comes out on the other
side as `Y X`. So `R` cannot tell `X Y` from `Y X`. With two levels or more there are matrices for
which this makes `R` nought. That needs no even questions, no sharp ones, and nothing of the
demands.
-/

namespace HalfATrade
namespace PairsCanBe

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q n : Type*} [Fintype n]

/-- If two matrices are not below nought and the trace of their product is nought, then their
product is nought. -/
theorem mul_eq_zero_of_trace {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  classical
  open scoped MatrixOrder in
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  open scoped MatrixOrder in
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose] at hC hD
  have h1 : (C * A * Cᴴ).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hC, Matrix.trace_mul_comm, h]
  have h2 : C * A * Cᴴ = 0 := (hA.mul_mul_conjTranspose_same C).trace_eq_zero_iff.mp h1
  have h3 : D * Cᴴ = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← h2, hD]
    simp only [Matrix.mul_assoc]
  rw [hC, ← Matrix.mul_assoc, hD, Matrix.mul_assoc Dᴴ, h3, Matrix.mul_zero, Matrix.zero_mul]

variable [DecidableEq n]

/-- If a matrix of pairs cannot tell for any matrix on which of the two sides it stands, and if
there are two levels or more, then the matrix of pairs is nought. -/
theorem eq_zero_of_sides [Nontrivial n] {R : Matrix (n × n) (n × n) ℂ}
    (h : ∀ X : Matrix n n ℂ, R * (X ⊗ₖ (1 : Matrix n n ℂ)) = R * ((1 : Matrix n n ℂ) ⊗ₖ X)) :
    R = 0 := by
  have h1 : ∀ X Y : Matrix n n ℂ, R * ((X * Y) ⊗ₖ (1 : Matrix n n ℂ)) =
      R * ((Y * X) ⊗ₖ (1 : Matrix n n ℂ)) := by
    intro X Y
    have e1 : (X * Y) ⊗ₖ (1 : Matrix n n ℂ) = (X ⊗ₖ 1) * (Y ⊗ₖ 1) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e2 : ((1 : Matrix n n ℂ) ⊗ₖ X) * (Y ⊗ₖ (1 : Matrix n n ℂ)) = (Y ⊗ₖ 1) * (1 ⊗ₖ X) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.one_mul, Matrix.mul_one]
    have e3 : (1 : Matrix n n ℂ) ⊗ₖ (Y * X) = (1 ⊗ₖ Y) * (1 ⊗ₖ X) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e1, ← Matrix.mul_assoc, h X, Matrix.mul_assoc, e2, ← Matrix.mul_assoc, h Y, h (Y * X), e3,
      Matrix.mul_assoc]
  have h2 : ∀ i : n, R * (Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) = 0 := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    have h3 := h1 (Matrix.single i j 1) (Matrix.single j i 1)
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one] at h3
    have h4 := congrArg (· * (Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ))) h3
    simp only [Matrix.mul_assoc] at h4
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hj, mul_one, Matrix.one_mul, Matrix.zero_kronecker,
      Matrix.mul_zero] at h4
    exact h4
  have h5 : (1 : Matrix (n × n) (n × n) ℂ) =
      ∑ i, Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
      Prod.mk.injEq]
    rw [← Finset.sum_mul]
    by_cases hik : i = k
    · subst hik
      simp
    · have : ∀ x, ¬(x = i ∧ x = k) := fun x hx => hik (hx.1.symm.trans hx.2)
      simp [hik, this]
  rw [← Matrix.mul_one R, h5, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => h2 i

/-- **No matrix of pairs always gives the same answer.** Take matrices `E` from which, with the
matrix one, all matrices are made, and two levels or more. Let `R` be a matrix of pairs that is not
below nought. If the chance of yes and no is nought, and that of no and yes too, whichever question
both are asked, then `R` is nought. -/
theorem eq_zero_of_same [Nontrivial n] {E : Q → Matrix n n ℂ}
    (hp : ∀ q a, (answer E q a).PosSemidef)
    (hE : ⊤ ≤ Submodule.span ℂ (Set.range (withOne E))) {R : Matrix (n × n) (n × n) ℂ}
    (hR : R.PosSemidef) (h1 : ∀ q, (R * (answer E q true ⊗ₖ answer E q false)).trace = 0)
    (h2 : ∀ q, (R * (answer E q false ⊗ₖ answer E q true)).trace = 0) : R = 0 := by
  refine eq_zero_of_sides fun X => ?_
  have hX : X ∈ Submodule.span ℂ (Set.range (withOne E)) := hE trivial
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    rcases o with _ | q
    · rfl
    · have a1 := mul_eq_zero_of_trace hR ((hp q true).kronecker (hp q false)) (h1 q)
      have a2 := mul_eq_zero_of_trace hR ((hp q false).kronecker (hp q true)) (h2 q)
      have e1 : withOne E (some q) ⊗ₖ (1 : Matrix n n ℂ) =
          answer E q true ⊗ₖ answer E q true + answer E q true ⊗ₖ answer E q false := by
        rw [← Matrix.kronecker_add, answer_sum]
        rfl
      have e2 : (1 : Matrix n n ℂ) ⊗ₖ withOne E (some q) =
          answer E q true ⊗ₖ answer E q true + answer E q false ⊗ₖ answer E q true := by
        rw [← Matrix.add_kronecker, answer_sum]
        rfl
      rw [e1, e2, Matrix.mul_add, Matrix.mul_add, a1, a2]
  | zero => rw [Matrix.zero_kronecker, Matrix.kronecker_zero]
  | add x y _ _ hx hy =>
    rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.mul_add, Matrix.mul_add, hx, hy]
  | smul c x _ hx =>
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.mul_smul, hx]

omit [DecidableEq n] in
theorem density_ne_zero {R : Matrix n n ℂ} (hR : Density R) : R ≠ 0 := by
  rintro rfl
  have h := hR.trace_one
  rw [Matrix.trace_zero] at h
  exact zero_ne_one h

/-- **Two quantum things cannot always say the same.** Take quantum things with any finite number
of levels, two or more, asked any full list of questions. There is no way in which two of them can
be together such that, whichever question of the list both are asked, it never happens that one
says yes and the other no. -/
theorem never_always_the_same (hn : 2 ≤ Fintype.card n) {E : Q → Matrix n n ℂ} (hE : FullList E) :
    ¬∃ s ∈ (quantum E).two, ∀ q, s q true q false = 0 ∧ s q false q true = 0 := by
  rintro ⟨_, ⟨R, hR, rfl⟩, h⟩
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp hn
  have h0 : ∀ q a b, table E R q a q b = 0 →
      (R * (answer E q a ⊗ₖ answer E q b)).trace = 0 := by
    intro q a b h1
    rw [← ofReal_trace_mul hR.not_below.isHermitian
      ((hE.not_below q a).kronecker (hE.not_below q b)).isHermitian]
    exact_mod_cast h1
  exact density_ne_zero hR (eq_zero_of_same hE.not_below hE.enough hR.not_below
    (fun q => h0 q true false (h q).1) fun q => h0 q false true (h q).2)

end PairsCanBe
end HalfATrade
