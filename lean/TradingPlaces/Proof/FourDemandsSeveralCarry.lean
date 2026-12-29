import TradingPlaces.Proof.FourDemandsWords
import TradingPlaces.Proof.ThingsEverySizeCoordinates

/-!
# Four demands: the step settles the list (part 5, claim W, tools)

Two full lists for quantum things, asked the same questions, can both go with the same step: *half
the trade* for the one list and *half the trade* for the other. What does this say of the lists?

What is proved here, in plain words:

* `Several.rest_turned`: what is left for the one of two things that were each on their own, if
  half the trade is done and then the other gives an answer: a mixture of the two, and what sets
  them apart, crossed over with the matrix of the answer between.
* `Several.between`: so if the same step is half the trade for both lists, and the one list allows
  no ways that the other does not, then the carry from the one list to the other goes along with
  this crossing over.

(What follows from it for the two lists is in `FourDemandsSeveralSettled.lean`.)

The way: write half the trade as the matrix one and the trade, add up, and look at what is left for
the one thing for each of the four parts by itself. The carry goes along with sums and multiples,
and it takes the density matrices of the one list to those of the other.
-/

namespace HalfATrade

open Matrix Levels EverySize
open scoped Kronecker ComplexOrder

namespace Several

/-! ## What is left after half the trade -/

section Left

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem rest_add (R S : Matrix (n × n) (n × n) ℂ) (B : Matrix n n ℂ) :
    rest (R + S) B = rest R B + rest S B := by
  ext i j
  simp only [rest, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq n] in
theorem rest_smul (c : ℂ) (R : Matrix (n × n) (n × n) ℂ) (B : Matrix n n ℂ) :
    rest (c • R) B = c • rest R B := by
  ext i j
  simp only [rest, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [DecidableEq n] in
theorem rest_sub (R S : Matrix (n × n) (n × n) ℂ) (B : Matrix n n ℂ) :
    rest (R - S) B = rest R B - rest S B := by
  ext i j
  simp only [rest, Matrix.of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq n] in
theorem rest_side (r s B : Matrix n n ℂ) : rest (r ⊗ₖ s) B = (s * B).trace • r := by
  ext i j
  simp only [rest, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem rest_side_swap (r s B : Matrix n n ℂ) : rest ((r ⊗ₖ s) * swap n) B = r * B * s := by
  ext i j
  rw [mul_swap]
  simp only [rest, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem rest_swap_side (r s B : Matrix n n ℂ) : rest (swap n * (r ⊗ₖ s)) B = s * B * r := by
  ext i j
  rw [swap_mul]
  simp only [rest, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **What is left for the one after half the trade and an answer of the other.** The two were each
on their own, with the matrices `r` and `s`, and `B` is the matrix of the answer. -/
theorem rest_turned (r s B : Matrix n n ℂ) :
    rest (halfSwap n * (r ⊗ₖ s) * (halfSwap n)ᴴ) B =
      (1 / 2 : ℂ) • ((s * B).trace • r + (r * B).trace • s) +
        (Complex.I / 2) • (r * B * s - s * B * r) := by
  rw [halfSwap_turn, swap_kronecker, rest_add, rest_smul, rest_smul, rest_add, rest_sub, rest_side,
    rest_side, rest_side_swap, rest_swap_side]

end Left

/-! ## Two lists and one step -/

section Lists

variable {Q n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {E : Q → Matrix n n ℂ} {F : Q → Matrix m m ℂ}

/-- A step is half the trade for a list: it does to the table of each Hermitian matrix of pairs what
half the trade does. -/
def GoesWith (E : Q → Matrix n n ℂ) (T : Both Q → Both Q) : Prop :=
  ∀ R : Matrix (n × n) (n × n) ℂ, R.IsHermitian →
    T (table E R) = table E (halfSwap n * R * (halfSwap n)ᴴ)

/-- If two Hermitian matrices of pairs have the same table, the one for the one list and the other
for the other, then all traces with products of questions agree, the matrix one counted in. -/
theorem products_agree [Nonempty Q] (hE : FullList E) (hF : FullList F)
    {R : Matrix (n × n) (n × n) ℂ} {S : Matrix (m × m) (m × m) ℂ} (hR : R.IsHermitian)
    (hS : S.IsHermitian) (h : table E R = table F S) (o u : Option Q) :
    (R * (withOne E o ⊗ₖ withOne E u)).trace = (S * (withOne F o ⊗ₖ withOne F u)).trace := by
  have key : ∀ p a q b, (R * (answer E p a ⊗ₖ answer E q b)).trace =
      (S * (answer F p a ⊗ₖ answer F q b)).trace := by
    intro p a q b
    have h1 := congrFun (congrFun (congrFun (congrFun h p) a) q) b
    simp only [table] at h1
    rw [← ofReal_trace_mul hR ((hE.not_below p a).kronecker (hE.not_below q b)).isHermitian,
      ← ofReal_trace_mul hS ((hF.not_below p a).kronecker (hF.not_below q b)).isHermitian, h1]
  obtain ⟨z⟩ := ‹Nonempty Q›
  have hE1 : withOne E none = answer E z true + answer E z false := (answer_sum E z).symm
  have hF1 : withOne F none = answer F z true + answer F z false := (answer_sum F z).symm
  rcases o with _ | p <;> rcases u with _ | q
  · rw [hE1, hF1]
    simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add, key]
  · rw [hE1, hF1]
    simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add]
    rw [show withOne E (some q) = answer E q true from rfl,
      show withOne F (some q) = answer F q true from rfl, key, key]
  · rw [hE1, hF1]
    simp only [Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add]
    rw [show withOne E (some p) = answer E p true from rfl,
      show withOne F (some p) = answer F p true from rfl, key, key]
  · exact key p true q true

/-- The carry from the one list to the other takes a density matrix to one with the same chances, if
the one list allows no more ways than the other. -/
theorem carry_density (hE : FullList E) (hF : FullList F) (h : (quantum E).one ⊆ (quantum F).one)
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦ : ∀ X o, (Φ X * withOne F o).trace = (X * withOne E o).trace) {r : Matrix n n ℂ}
    (hr : Density r) : Density (Φ r) ∧ chances F (Φ r) = chances E r := by
  have htr : (Φ r).trace = r.trace := by
    have h3 : (Φ r * 1).trace = (r * 1).trace := hΦ r none
    rwa [Matrix.mul_one, Matrix.mul_one] at h3
  refine ⟨⟨carry_posSemidef hE hF h hΦ hr.not_below, htr.trans hr.trace_one⟩, ?_⟩
  funext q a
  cases a
  · change (Φ r * (1 - F q)).trace.re = (r * (1 - E q)).trace.re
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_one,
      Matrix.mul_one, htr]
    exact congrArg (fun z => (r.trace - z).re) (hΦ r (some q))
  · exact congrArg Complex.re (hΦ r (some q))

/-- **The carry goes along with the crossing over.** Two full lists, one question at least; the same
step goes with both; and the one list allows no ways that the other does not. Then the carry takes
`r B s - s B r`, with `B` the matrix of a question of the one list or the matrix one, to the same
made with what the carry makes of `r` and `s` and with the matrix of this question in the other
list. -/
theorem between [Nonempty Q] (hE : FullList E) (hF : FullList F)
    (h : (quantum E).one ⊆ (quantum F).one) {T : Both Q → Both Q} (hTE : GoesWith E T)
    (hTF : GoesWith F T) {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦ : ∀ X o, (Φ X * withOne F o).trace = (X * withOne E o).trace) (u : Option Q)
    (r s : Matrix n n ℂ) : Φ (r * withOne E u * s - s * withOne E u * r) =
      Φ r * withOne F u * Φ s - Φ s * withOne F u * Φ r := by
  have hn := hE.nonempty
  -- first for density matrices
  have h1 : ∀ r s : Matrix n n ℂ, Density r → Density s →
      Φ (r * withOne E u * s - s * withOne E u * r) =
        Φ r * withOne F u * Φ s - Φ s * withOne F u * Φ r := by
    intro r s hr hs
    obtain ⟨hr', hr2⟩ := carry_density hE hF h hΦ hr
    obtain ⟨hs', hs2⟩ := carry_density hE hF h hΦ hs
    have h2 : table E (r ⊗ₖ s) = table F (Φ r ⊗ₖ Φ s) := by
      rw [← on_their_own hE hr hs, ← on_their_own hF hr' hs', hr2, hs2]
    have h3 : table E (halfSwap n * (r ⊗ₖ s) * (halfSwap n)ᴴ) =
        table F (halfSwap m * (Φ r ⊗ₖ Φ s) * (halfSwap m)ᴴ) := by
      rw [← hTE _ (hr.kronecker hs).not_below.isHermitian,
        ← hTF _ (hr'.kronecker hs').not_below.isHermitian, h2]
    have h4 : Φ (rest (halfSwap n * (r ⊗ₖ s) * (halfSwap n)ᴴ) (withOne E u)) =
        rest (halfSwap m * (Φ r ⊗ₖ Φ s) * (halfSwap m)ᴴ) (withOne F u) := by
      refine list_tells hF fun o => ?_
      rw [hΦ, trace_rest_mul, trace_rest_mul]
      exact products_agree hE hF (hr.kronecker hs).turn.not_below.isHermitian
        (hr'.kronecker hs').turn.not_below.isHermitian h3 o u
    rw [rest_turned, rest_turned, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      hΦ, hΦ] at h4
    have h5 := add_left_cancel h4
    have hI : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
    exact smul_right_injective _ hI h5
  -- then for all matrices
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ := LinearMap.mk₂ ℂ
    (fun r s => Φ (r * withOne E u * s - s * withOne E u * r) -
      (Φ r * withOne F u * Φ s - Φ s * withOne F u * Φ r))
    (fun r r' s => by simp only [Matrix.add_mul, Matrix.mul_add, map_add, map_sub]; abel)
    (fun c r s => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul, map_sub, smul_sub])
    (fun r s s' => by simp only [Matrix.add_mul, Matrix.mul_add, map_add, map_sub]; abel)
    (fun c r s => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul, map_sub, smul_sub])
  have h6 : L = 0 := by
    refine LinearMap.ext_on span_density fun r hr => ?_
    refine LinearMap.ext_on span_density fun s hs => ?_
    exact sub_eq_zero.mpr (h1 r s hr hs)
  exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun h6 r) s)

end Lists

end Several

end HalfATrade
