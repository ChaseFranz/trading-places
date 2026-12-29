import TradingPlaces.Proof.JustQuantumBackToCones

/-!
# Quantum things meet what is asked of sheets (part 2)

**What is proved.**

* `HalfATrade.quantum_meets_sheets`: what the density matrices give for a full list of questions,
  and half the trade, meet all that `CoreOfSheets` asks for, and even with all rules in the place
  of those of the list.
* `HalfATrade.exists_map_of_sheets`: for each full list there is a linear map of all sheets that
  turns the matrix of pairs by half the trade. So what `CoreOfSheets` asks for can be met.
* `HalfATrade.list_iff_quantum`: if `JustQuantum.CoreOfLists` holds, a body and a map of sheets
  meet what `CoreOfSheets` asks for if and only if they come from quantum things in this way.
  `CoreOfLists` is taken for granted here and not proved.

**The way, in plain words.** The matrices that are not below nought are a proper cone: each
Hermitian matrix is the difference of two of them, so they span all, and a convex set that does so
has inner points. The body of this cone is what the density matrices give, and what is known of
the body of a proper cone holds for it. A rule that is not below nought on the body has a matrix
that is not below nought. The trace of two such matrices, multiplied, is not below nought, and
half the trade keeps such matrices.
-/

namespace HalfATrade
namespace FromCones

open Matrix
open Levels
open World_ (Sheet pair)
open scoped Kronecker ComplexOrder TensorProduct

variable {Q : Type} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## The matrices that are not below nought are a proper cone -/

theorem exists_density (hE : FullList E) : ∃ r : Matrix (Fin N) (Fin N) ℂ, Density r := by
  have := hE.nonempty
  refine ⟨_, density_of (Matrix.PosSemidef.one (n := Fin N) (R := ℂ)) ?_⟩
  rw [Matrix.trace_one, Fintype.card_fin]
  exact_mod_cast (Fin.pos (Classical.arbitrary (Fin N))).ne'

/-- **The rows whose matrices are not below nought are a proper cone**, for each linear bijection
of the rows onto the Hermitian matrices. -/
theorem psd_proper [Fintype Q]
    (Ψ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :
    JustQuantum.IsProperCone {w | (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef} := by
  let f : (Option Q → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)).subtype ∘ₗ Ψ.toLinearMap
  have hf : ∀ w, f w = (Ψ w : Matrix (Fin N) (Fin N) ℂ) := fun w => rfl
  have hadd : ∀ x y, (Ψ x : Matrix (Fin N) (Fin N) ℂ).PosSemidef →
      (Ψ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef →
      (Ψ (x + y) : Matrix (Fin N) (Fin N) ℂ).PosSemidef := by
    intro x y hx hy
    rw [← hf, map_add]
    exact hx.add hy
  have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x, (Ψ x : Matrix (Fin N) (Fin N) ℂ).PosSemidef →
      (Ψ (c • x) : Matrix (Fin N) (Fin N) ℂ).PosSemidef := by
    intro c hc x hx
    rw [← hf, map_smul]
    exact hx.smul hc
  refine ⟨?_, fun x hx y hy => hadd x y hx hy, fun c hc x hx => hsmul c hc x hx, ?_, ?_⟩
  · exact (isClosed_setOfPred_posSemidef (n := Fin N) (R := ℂ)).preimage
      f.continuous_of_finiteDimensional
  · intro x hx hx'
    have h1 : (Ψ x : Matrix (Fin N) (Fin N) ℂ).PosSemidef := hx
    have h2 : (Ψ (-x) : Matrix (Fin N) (Fin N) ℂ).PosSemidef := hx'
    have h3 := h2.trace_nonneg
    rw [← hf, map_neg, Matrix.trace_neg, hf, neg_nonneg] at h3
    have h4 := h1.trace_eq_zero_iff.mp (le_antisymm h3 h1.trace_nonneg)
    exact (LinearEquiv.map_eq_zero_iff Ψ).mp (Subtype.ext h4)
  · have hconv : Convex ℝ {w | (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef} :=
      fun x hx y hy a b ha hb _ => hadd _ _ (hsmul a ha x hx) (hsmul b hb y hy)
    have h0 : (0 : Option Q → ℝ) ∈ {w | (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef} := by
      change (Ψ 0 : Matrix (Fin N) (Fin N) ℂ).PosSemidef
      rw [← hf, map_zero]
      exact Matrix.PosSemidef.zero
    rw [hconv.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, h0⟩, eq_top_iff]
    intro w _
    obtain ⟨c, hc, h1, -⟩ := exists_bound (Ψ w).2
    have hone : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ selfAdjoint (Matrix (Fin N) (Fin N) ℂ) :=
      Matrix.isHermitian_one
    have h2 : (Ψ (Ψ.symm (c • ⟨1, hone⟩) + w) : Matrix (Fin N) (Fin N) ℂ).PosSemidef := by
      rw [map_add, LinearEquiv.apply_symm_apply]
      exact h1
    have h3 : (Ψ (Ψ.symm (c • ⟨1, hone⟩)) : Matrix (Fin N) (Fin N) ℂ).PosSemidef := by
      rw [LinearEquiv.apply_symm_apply]
      exact (Matrix.PosSemidef.one (n := Fin N) (R := ℂ)).smul hc.le
    have h4 := vsub_mem_vectorSpan ℝ (s := {w | (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef}) h2 h3
    simpa using h4

/-! ## The body that the density matrices give -/

section Bodies

variable {Ψ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ)}

/-- For a matrix that is not below nought no entry is above the first. -/
theorem psd_fits (hE : FullList E)
    (hΨ : ∀ w i, ((Ψ w : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace = (w i : ℂ)) :
    Fits (LinearEquiv.refl ℝ (Option Q → ℝ))
      {w | (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef} := by
  intro w hw q
  have hw' : (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef := hw
  have h1 : ((Ψ w : Matrix (Fin N) (Fin N) ℂ) * E q).trace = ((w none + w (some q)) / 2 : ℝ) := by
    have h2 : E q = (1 / 2 : ℂ) • (yesLessNo E none + yesLessNo E (some q)) := withOne_eq E (some q)
    rw [h2, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, hΨ, hΨ,
      smul_eq_mul]
    push_cast
    ring
  have h3 := trace_mul_nonneg hw' (hE.not_below q true)
  have h4 := trace_mul_nonneg hw' (hE.not_below q false)
  simp only [answer] at h3 h4
  have h5 : (Ψ w : Matrix (Fin N) (Fin N) ℂ).trace = ((w none : ℝ) : ℂ) := by
    simpa [yesLessNo] using hΨ w none
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, h1, h5, ← Complex.ofReal_sub] at h4
  rw [h1] at h3
  have h6 : 0 ≤ (w none + w (some q)) / 2 := by exact_mod_cast h3
  have h7 : 0 ≤ w none - (w none + w (some q)) / 2 := by exact_mod_cast h4
  rw [LinearEquiv.refl_apply, abs_le]
  constructor <;> linarith

/-- The body that the density matrices give is the body of the cone of the matrices that are not
below nought. -/
theorem body_eq (hE : FullList E) {S : Set (Q → ℝ)} (hne : S.Nonempty)
    (hS : S = {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re})
    (hΨ : ∀ w i, ((Ψ w : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace = (w i : ℂ)) :
    S = body (LinearEquiv.refl ℝ (Option Q → ℝ))
      {w | (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef} := by
  ext X
  change _ ↔ (Ψ (row X) : Matrix (Fin N) (Fin N) ℂ).PosSemidef
  rw [← cone_iff hE hne hS hΨ]
  refine ⟨row_mem, fun h => ?_⟩
  obtain ⟨Y, hY, e⟩ := exists_row h rfl
  have h1 : X = Y := funext fun q => congrFun e (some q)
  rw [h1]
  exact hY

end Bodies

/-! ## The map of sheets -/

section Maps

/-- If the matrix of pairs is traded, the sheet is traded. -/
theorem sheetOf_swap (E : Q → Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (i j : Option Q) :
    sheetOf E (swap (Fin N) * R * swap (Fin N)) i j = sheetOf E R j i := by
  simp only [sheetOf]
  rw [← swap_kronecker (yesLessNo E i) (yesLessNo E j)]
  congr 1
  calc (swap (Fin N) * R * swap (Fin N) * (yesLessNo E i ⊗ₖ yesLessNo E j)).trace
      = (swap (Fin N) * (R * swap (Fin N) * (yesLessNo E i ⊗ₖ yesLessNo E j))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (R * swap (Fin N) * (yesLessNo E i ⊗ₖ yesLessNo E j) * swap (Fin N)).trace :=
        Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Half the trade, done twice, trades the matrix of pairs. -/
theorem turn_twice (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    halfSwap (Fin N) * (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) * (halfSwap (Fin N))ᴴ =
      swap (Fin N) * R * swap (Fin N) := by
  have h : (halfSwap (Fin N))ᴴ * (halfSwap (Fin N))ᴴ = swap (Fin N) := by
    rw [← Matrix.conjTranspose_mul, halfSwap_mul_halfSwap, swap_conj]
  calc halfSwap (Fin N) * (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) * (halfSwap (Fin N))ᴴ
      = (halfSwap (Fin N) * halfSwap (Fin N)) * R *
          ((halfSwap (Fin N))ᴴ * (halfSwap (Fin N))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [halfSwap_mul_halfSwap, h]

/-- The sheet of two density matrices, each on its own, is the pair of their rows. -/
theorem sheetOf_kronecker (hE : FullList E) {r r' : Matrix (Fin N) (Fin N) ℂ} (hr : Density r)
    (hr' : Density r') {X Y : Q → ℝ} (hX : ∀ q, X q = (r * yesLessNo E (some q)).trace.re)
    (hY : ∀ q, Y q = (r' * yesLessNo E (some q)).trace.re) :
    sheetOf E (r ⊗ₖ r') = fun i j => row X i * row Y j := by
  have h : ∀ {s : Matrix (Fin N) (Fin N) ℂ}, Density s → ∀ {Z : Q → ℝ},
      (∀ q, Z q = (s * yesLessNo E (some q)).trace.re) →
      ∀ i, (s * yesLessNo E i).trace = (row Z i : ℂ) := by
    intro s hs Z hZ i
    rw [← ofReal_trace_mul hs.not_below.isHermitian (yesLessNo_hermitian hE i)]
    cases i with
    | none => simp [row, yesLessNo, hs.trace_one]
    | some q =>
      rw [← hZ q]
      rfl
  funext i j
  rw [sheetOf, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, h hr hX, h hr' hY,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end Maps

/-! ## Rules -/

section Rules

variable [Fintype Q]

/-- The matrix of a rule. -/
noncomputable def ruleMatrix (E : Q → Matrix (Fin N) (Fin N) ℂ) (e : Option Q → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, e i • yesLessNo E i

/-- What two rules give for the sheet of a matrix of pairs is the trace with the matrices of the
two rules. -/
theorem ofSheet_sheetOf (E : Q → Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (e f : Option Q → ℝ) :
    ofSheet (sheetOf E R) e f = (R * (ruleMatrix E e ⊗ₖ ruleMatrix E f)).trace.re := by
  have h : ruleMatrix E e ⊗ₖ ruleMatrix E f =
      ∑ i, ∑ j, (e i * f j) • (yesLessNo E i ⊗ₖ yesLessNo E j) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [ruleMatrix, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      Finset.sum_mul_sum, Complex.real_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul]
  rfl

/-- The matrix of a rule that is not below nought on what the density matrices give is not below
nought. -/
theorem ruleMatrix_posSemidef [DecidableEq Q] (hE : FullList E) {S : Set (Q → ℝ)} (hne : S.Nonempty)
    (hS : S = {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re})
    {e : Option Q → ℝ} (he : ∀ Z ∈ S, 0 ≤ ofRow e (row Z)) : (ruleMatrix E e).PosSemidef := by
  obtain ⟨Ψ, hΨ⟩ := exists_bijection hE
  have hh : (ruleMatrix E e).IsHermitian := by
    rw [Matrix.IsHermitian, ruleMatrix, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, (yesLessNo_hermitian hE i).eq, star_trivial]
  refine posSemidef_of_trace hh fun X hX => ?_
  obtain ⟨w, hw⟩ : ∃ w, (Ψ w : Matrix (Fin N) (Fin N) ℂ) = X :=
    ⟨Ψ.symm ⟨X, hX.isHermitian⟩, congrArg Subtype.val (Ψ.apply_symm_apply _)⟩
  have h1 : (X * ruleMatrix E e).trace.re = rule e w := by
    rw [← hw, ruleMatrix, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, rule_apply, ofRow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, hΨ, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
  rw [h1]
  obtain ⟨c, hc, Z, hZ, rfl⟩ := (cone_iff hE hne hS hΨ w).mpr (by rw [hw]; exact hX)
  rw [map_smul]
  exact mul_nonneg hc (he Z hZ)

end Rules

end FromCones

open FromCones Levels Matrix
open scoped ComplexOrder

/-- **Quantum things meet all that is asked of sheets, even with all rules.** Let there be a full
list of questions, one or more, for quantum things with `N` levels, let `S` be what the density
matrices give, and let `T` turn the matrix of pairs by half the trade. Then `S` is convex and
compact, it has inner points, and no leaning is above one. `T`, done twice, is the trade, and it
leaves two that are alike as they are. And no two rules that are not below nought on `S`, one for
each thing, give less than nought for two that were each on its own and were taken through `T`. -/
theorem quantum_meets_sheets {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {N : ℕ}
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) {S : Set (Q → ℝ)}
    (hS : S = {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re})
    {T : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)}
    (hT : ∀ F : Option Q → Option Q → ℝ, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
      R.IsHermitian ∧ sheetOf E R = F ∧
        sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = T F) :
    Convex ℝ S ∧ IsCompact S ∧ (interior S).Nonempty ∧ (∀ X ∈ S, ∀ q, |X q| ≤ 1) ∧
      (∀ F i j, T (T F) i j = F j i) ∧
      (∀ X ∈ S, T (fun i j => row X i * row X j) = fun i j => row X i * row X j) ∧
      ∀ X ∈ S, ∀ Y ∈ S, ∀ e f : Option Q → ℝ, (∀ Z ∈ S, 0 ≤ ofRow e (row Z)) →
        (∀ Z ∈ S, 0 ≤ ofRow f (row Z)) → 0 ≤ ofSheet (T (fun i j => row X i * row Y j)) e f := by
  have hne : S.Nonempty := by
    obtain ⟨r, hr⟩ := exists_density hE
    rw [hS]
    exact ⟨_, r, hr, fun q => rfl⟩
  have hturn : ∀ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian →
      T (sheetOf E R) = sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) := by
    intro R hR
    obtain ⟨R', hR', h1, h2⟩ := hT (sheetOf E R)
    rw [← h2, sheetOf_injective hE hR' hR h1]
  obtain ⟨Ψ, hΨ⟩ := exists_bijection hE
  have hP := psd_fits hE hΨ
  have hC := psd_proper Ψ
  have hB := body_eq hE hne hS hΨ
  refine ⟨?_, ?_, ?_, ?_, fun F i j => ?_, fun X hX => ?_, fun X hX Y hY e f he hf => ?_⟩
  · rw [hB]
    exact body_convex hC
  · rw [hB]
    exact body_compact hC hP
  · rw [hB]
    exact body_inner hC hP
  · rw [hB]
    exact body_bound hP
  · obtain ⟨R, hR, rfl, -⟩ := hT F
    rw [hturn R hR, hturn _ (Matrix.isHermitian_mul_mul_conjTranspose _ hR), turn_twice,
      sheetOf_swap]
  · have hX' := hX
    rw [hS] at hX'
    obtain ⟨r, hr, h1⟩ := hX'
    rw [← sheetOf_kronecker hE hr hr h1 h1, hturn _ (hr.kronecker hr).not_below.isHermitian,
      halfSwap_alike]
  · have hX' := hX
    have hY' := hY
    rw [hS] at hX' hY'
    obtain ⟨r, hr, h1⟩ := hX'
    obtain ⟨r', hr', h2⟩ := hY'
    have h3 := (hr.kronecker hr').not_below
    rw [← sheetOf_kronecker hE hr hr' h1 h2, hturn _ h3.isHermitian, ofSheet_sheetOf]
    have h4 := trace_mul_nonneg (h3.mul_mul_conjTranspose_same (halfSwap (Fin N)))
      ((ruleMatrix_posSemidef hE hne hS he).kronecker (ruleMatrix_posSemidef hE hne hS hf))
    exact (Complex.nonneg_iff.mp h4).1

/-- **For each full list of questions there is such a map.** Let there be a full list of questions
for quantum things with `N` levels. Then there is a linear map of all sheets that turns the matrix
of pairs by half the trade. -/
theorem exists_map_of_sheets {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) :
    ∃ T : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ),
      ∀ F : Option Q → Option Q → ℝ, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
        R.IsHermitian ∧ sheetOf E R = F ∧
          sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = T F := by
  obtain ⟨Ψ, hΨ⟩ := exists_bijection hE
  let f : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ →ₗ[ℝ] (Option Q → Option Q → ℝ) :=
    { toFun := fun R => sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ)
      map_add' := fun R R' => by
        funext i j
        simp [sheetOf, Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun c R => by
        funext i j
        simp [sheetOf] }
  refine ⟨f ∘ₗ JustQuantum.mat Ψ ∘ₗ (toSheet Q).symm.toLinearMap, fun F => ?_⟩
  refine ⟨JustQuantum.mat Ψ ((toSheet Q).symm F), mat_hermitian Ψ _, ?_, rfl⟩
  rw [sheetOf_mat Ψ hΨ, LinearEquiv.apply_symm_apply]

/-- **With the list only: these and no others, if the claim for cones holds.** Take `CoreOfLists`
for granted. Let there be a finite list of questions, one or more, a set `S` of leanings and a
linear map `T` of all sheets. Then `S` and `T` meet all that `CoreOfSheets` asks for if and only
if there is a full list of questions for quantum things with `N` levels, `N` from two on, such
that `S` is what the density matrices give and `T` turns the matrix of pairs by half the trade. -/
theorem list_iff_quantum (core : JustQuantum.CoreOfLists) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (S : Set (Q → ℝ))
    (T : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)) :
    (Convex ℝ S ∧ IsCompact S ∧ (interior S).Nonempty ∧ (∀ X ∈ S, ∀ q, |X q| ≤ 1) ∧
      (∀ F i j, T (T F) i j = F j i) ∧
      (∀ X ∈ S, T (fun i j => row X i * row X j) = fun i j => row X i * row X j) ∧
      ∀ X ∈ S, ∀ Y ∈ S, ∀ e : Option Q → ℝ, (∀ Z ∈ S, 0 ≤ ofRow e (row Z)) → ∀ q, ∀ b : ℝ,
        b = 1 ∨ b = -1 → 0 ≤ ofSheet (T (fun i j => row X i * row Y j)) e (twiceTheChance q b)) ↔
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      S = {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re} ∧
      ∀ F : Option Q → Option Q → ℝ, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
        R.IsHermitian ∧ sheetOf E R = F ∧
        sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = T F := by
  constructor
  · rintro ⟨hC, hK, hi, hb, h1, h2, h3⟩
    exact core_of_sheets core Q S T hC hK hi hb h1 h2 h3
  · rintro ⟨N, -, E, hE, hS, hT⟩
    obtain ⟨hC, hK, hi, hb, h1, h2, h3⟩ := quantum_meets_sheets hE hS hT
    exact ⟨hC, hK, hi, hb, h1, h2, fun X hX Y hY e he q b hb' => h3 X hX Y hY e _ he fun Z hZ =>
      ofList_not_below hb _ ⟨q, b, hb', rfl⟩ _ (row_mem hZ)⟩

end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
