import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-!
# Any number of things, the exact algebra: what leads from ways to ways (part 4)

*What is proved here.* `K` is any set of matrices of one size. `Keeps K W` says that `W R W*` is in
`K` for each `R` in `K`; `AnyMuch K X` says this of `1 + z X` for every number `z`. The second is
kept by sums (if the product is nought), by numbers in front, by turning with something that `K`
keeps, and by taking `X Y - Y X` (if the squares are nought and `X Y X` and `Y X Y`, too). And: a
space of matrices that holds the matrix one and one matrix with a single entry off the diagonal, and
that is kept by row operations with their undoing on the other side, holds all matrices.

*The way.* Multiplying out. For the last: from `C` the row operations give `E C - C E` and `E C E`.
-/

namespace HalfATrade.AnyNumber.Algebra

open Matrix Complex

section Kept

variable {ι : Type*} [Fintype ι]

/-- `W` leads from `K` to `K`. -/
def Keeps (K : Set (Matrix ι ι ℂ)) (W : Matrix ι ι ℂ) : Prop := ∀ R ∈ K, W * R * Wᴴ ∈ K

/-- `1 + z X` leads from `K` to `K`, whatever the number `z`. -/
def AnyMuch [DecidableEq ι] (K : Set (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) : Prop :=
  ∀ z : ℂ, Keeps K (1 + z • X)

variable {K : Set (Matrix ι ι ℂ)}

theorem Keeps.mul {V W : Matrix ι ι ℂ} (hV : Keeps K V) (hW : Keeps K W) : Keeps K (V * W) := by
  intro R hR
  have e : V * W * R * (V * W)ᴴ = V * (W * R * Wᴴ) * Vᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact hV _ (hW R hR)

/-- Numbers in front do not matter, if sizes are counted in. -/
theorem Keeps.num (hs : ∀ R ∈ K, ∀ t : ℝ, 0 ≤ t → t • R ∈ K) {W : Matrix ι ι ℂ} (hW : Keeps K W)
    (z : ℂ) : Keeps K (z • W) := by
  intro R hR
  have h1 := hs _ (hW R hR) (normSq z) (normSq_nonneg z)
  convert h1 using 1
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext p q
  simp [normSq_eq_conj_mul_self, mul_comm]

variable [DecidableEq ι]

theorem AnyMuch.keeps {X : Matrix ι ι ℂ} (h : AnyMuch K X) : Keeps K (1 + X) := by
  simpa using h 1

theorem AnyMuch.keeps_sub {X : Matrix ι ι ℂ} (h : AnyMuch K X) : Keeps K (1 - X) := by
  simpa [sub_eq_add_neg] using h (-1)

theorem AnyMuch.zero : AnyMuch K 0 := by
  intro z R hR
  simpa using hR

theorem AnyMuch.smul {X : Matrix ι ι ℂ} (h : AnyMuch K X) (c : ℂ) : AnyMuch K (c • X) := by
  intro z
  rw [smul_smul]
  exact h (z * c)

theorem AnyMuch.add {X Y : Matrix ι ι ℂ} (hX : AnyMuch K X) (hY : AnyMuch K Y) (h : X * Y = 0) :
    AnyMuch K (X + Y) := by
  intro z
  have e : 1 + z • (X + Y) = (1 + z • X) * (1 + z • Y) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, h, smul_zero, smul_add, add_zero]
    abel
  rw [e]
  exact (hX z).mul (hY z)

theorem AnyMuch.sum {κ : Type*} (s : Finset κ) (X : κ → Matrix ι ι ℂ)
    (hX : ∀ k ∈ s, AnyMuch K (X k))
    (h : ∀ k ∈ s, ∀ l ∈ s, X k * X l = 0) : AnyMuch K (∑ k ∈ s, X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AnyMuch.zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    refine (hX k (by simp)).add (ih (fun l hl => hX l (by simp [hl])) fun l hl m hm =>
      h l (by simp [hl]) m (by simp [hm])) ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun l hl => h k (by simp) l (by simp [hl])

/-- Turning with something that `K` keeps. -/
theorem AnyMuch.turn {X V W : Matrix ι ι ℂ} (hX : AnyMuch K X) (hV : Keeps K V) (hW : Keeps K W)
    (h : V * W = 1) : AnyMuch K (V * X * W) := by
  intro z
  have e : 1 + z • (V * X * W) = V * (1 + z • X) * W := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, h, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact (hV.mul (hX z)).mul hW

/-- Four in a row: there, there, back, back. -/
theorem four_in_a_row {A : Type*} [Ring A] {X Y : A} (hX : X * X = 0) (hY : Y * Y = 0)
    (hXY : X * Y * X = 0) (hYX : Y * X * Y = 0) :
    (1 + X) * (1 + Y) * (1 - X) * (1 - Y) = 1 + (X * Y - Y * X) := by
  have e : (1 + X) * (1 + Y) * (1 - X) * (1 - Y) = 1 + (X * Y - Y * X) - X * X - Y * Y + X * X * Y
      + Y * X * Y - X * Y * X - X * (Y * Y) + X * Y * X * Y := by noncomm_ring
  rw [e, hX, hY, hXY, hYX]
  simp

/-- `X Y - Y X`, if the squares are nought and `X Y X` and `Y X Y`, too. -/
theorem AnyMuch.bracket {X Y : Matrix ι ι ℂ} (hX : AnyMuch K X) (hY : AnyMuch K Y) (h1 : X * X = 0)
    (h2 : Y * Y = 0) (h3 : X * Y * X = 0) (h4 : Y * X * Y = 0) : AnyMuch K (X * Y - Y * X) := by
  intro z
  have e := four_in_a_row (X := z • X) (Y := Y) (by simp [h1]) h2 (by simp [h3]) (by simp [h4])
  have e' : 1 + z • (X * Y - Y * X) = (1 + z • X) * (1 + Y) * (1 - z • X) * (1 - Y) := by
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [e']
  exact (((hX z).mul hY.keeps).mul (hX.smul z).keeps_sub).mul hY.keeps_sub

/-- If sizes and the rim are counted in, then `X` itself leads from `K` to `K`. -/
theorem AnyMuch.itself {X : Matrix ι ι ℂ} (hX : AnyMuch K X) (hc : IsClosed K)
    (hs : ∀ R ∈ K, ∀ t : ℝ, 0 ≤ t → t • R ∈ K) : Keeps K X := by
  intro R hR
  have hcont : Continuous fun ε : ℂ =>
      (ε • (1 : Matrix ι ι ℂ) + X) * R * (ε • (1 : Matrix ι ι ℂ) + X)ᴴ := by
    fun_prop
  have hcl : IsClosed {ε : ℂ |
      (ε • (1 : Matrix ι ι ℂ) + X) * R * (ε • (1 : Matrix ι ι ℂ) + X)ᴴ ∈ K} :=
    hc.preimage hcont
  have hsub : ({0}ᶜ : Set ℂ) ⊆
      {ε : ℂ | (ε • (1 : Matrix ι ι ℂ) + X) * R * (ε • (1 : Matrix ι ι ℂ) + X)ᴴ ∈ K} := by
    intro ε hε
    have h0 : ε ≠ 0 := hε
    have e : ε • (1 : Matrix ι ι ℂ) + X = ε • (1 + ε⁻¹ • X) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [Set.mem_ofPred_eq, e]
    exact (hX ε⁻¹).num hs ε R hR
  have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  have h2 := (hd.mono hsub).closure_eq
  rw [hcl.closure_eq] at h2
  have h3 : (0 : ℂ) ∈ {ε : ℂ |
      (ε • (1 : Matrix ι ι ℂ) + X) * R * (ε • (1 : Matrix ι ι ℂ) + X)ᴴ ∈ K} :=
    h2.ge (Set.mem_univ 0)
  simpa using h3

end Kept

section Space

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **A space that is kept by row operations with their undoing holds all matrices,** if it holds
the matrix one and one matrix with a single entry off the diagonal. -/
theorem all_in_space (S : Submodule ℂ (Matrix m m ℂ)) (h1 : (1 : Matrix m m ℂ) ∈ S)
    (hturn : ∀ C ∈ S, ∀ c d : m, c ≠ d → ∀ w : ℂ,
      transvection c d w * C * transvection c d (-w) ∈ S)
    {a b : m} (hab : a ≠ b) (h : Matrix.single a b (1 : ℂ) ∈ S) (B : Matrix m m ℂ) : B ∈ S := by
  -- the first and the second order of the row operations
  have two : ∀ C ∈ S, ∀ c d : m, c ≠ d →
      Matrix.single c d 1 * C - C * Matrix.single c d 1 ∈ S ∧
        Matrix.single c d 1 * C * Matrix.single c d 1 ∈ S := by
    intro C hC c d hcd
    have e : ∀ w : ℂ, transvection c d w * C * transvection c d (-w) = C +
        w • (Matrix.single c d 1 * C - C * Matrix.single c d 1) -
          (w * w) • (Matrix.single c d 1 * C * Matrix.single c d 1) := by
      intro w
      have e1 : ∀ v : ℂ, transvection c d v = 1 + v • Matrix.single c d (1 : ℂ) := by
        intro v; simp [transvection]
      rw [e1, e1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul]
      module
    have p := hturn C hC c d hcd 1
    have q := hturn C hC c d hcd (-1)
    rw [e] at p q
    constructor
    · have r := S.smul_mem (1 / 2 : ℂ) (S.sub_mem p q)
      convert r using 1
      module
    · have r := S.sub_mem hC (S.smul_mem (1 / 2 : ℂ) (S.add_mem p q))
      convert r using 1
      module
  -- from one place off the diagonal to the others
  have back : ∀ a b : m, a ≠ b → Matrix.single a b (1 : ℂ) ∈ S → Matrix.single b a (1 : ℂ) ∈ S := by
    intro a b hab h
    have := (two _ h b a hab.symm).2
    simpa using this
  have row : ∀ a b c : m, a ≠ b → c ≠ b → Matrix.single a b (1 : ℂ) ∈ S →
      Matrix.single c b (1 : ℂ) ∈ S := by
    intro a b c hab hcb h
    by_cases hca : c = a
    · rwa [hca]
    · have := (two _ h c a hca).1
      rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hcb.symm, sub_zero,
        mul_one] at this
      exact this
  have col : ∀ a b d : m, a ≠ b → a ≠ d → Matrix.single a b (1 : ℂ) ∈ S →
      Matrix.single a d (1 : ℂ) ∈ S := fun a b d hab had h =>
    back _ _ had.symm (row _ _ _ hab.symm had.symm (back _ _ hab h))
  have off : ∀ c d : m, c ≠ d → Matrix.single c d (1 : ℂ) ∈ S := by
    intro c d hcd
    by_cases hd : a = d
    · subst hd
      exact row _ _ _ hab.symm hcd (back _ _ hab h)
    · exact row _ _ _ hd hcd (col _ _ _ hab hd h)
  -- the diagonal
  have diff : ∀ c d : m, Matrix.single d d (1 : ℂ) - Matrix.single c c 1 ∈ S := by
    intro c d
    by_cases hcd : c = d
    · rw [hcd, sub_self]; exact S.zero_mem
    · have := (two _ (off c d hcd) d c (Ne.symm hcd)).1
      rwa [single_mul_single_same, single_mul_single_same, mul_one] at this
  have on : ∀ d : m, Matrix.single d d (1 : ℂ) ∈ S := by
    intro d
    have hm : (Fintype.card m : ℂ) ≠ 0 := by
      have : Nonempty m := ⟨d⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : (∑ c : m, (Matrix.single d d (1 : ℂ) - Matrix.single c c 1)) + 1 =
        (Fintype.card m : ℂ) • Matrix.single d d (1 : ℂ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Matrix.sum_single_one,
        sub_add_cancel, Nat.cast_smul_eq_nsmul]
    have h2 := S.smul_mem (Fintype.card m : ℂ)⁻¹
      (S.add_mem (S.sum_mem fun c (_ : c ∈ Finset.univ) => diff c d) h1)
    rwa [hsum, smul_smul, inv_mul_cancel₀ hm, one_smul] at h2
  rw [matrix_eq_sum_single B]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have e : Matrix.single i j (B i j) = B i j • Matrix.single i j (1 : ℂ) := by simp
  rw [e]
  refine S.smul_mem _ ?_
  by_cases hij : i = j
  · subst hij; exact on i
  · exact off i j hij

end Space

end HalfATrade.AnyNumber.Algebra
