import TradingPlaces.Proof.JustQuantumFromConesB
import TradingPlaces.Proof.JustQuantumFromConesC

/-!
# From cones to sheets (part 2)

**What is proved.** `HalfATrade.core_of_sheets`: if the claim holds for proper cones, pairs and
lists of rules (`JustQuantum.CoreOfLists`), it holds for bodies of leanings and linear maps of
sheets (`CoreOfSheets`). `CoreOfLists` is taken for granted here and not proved.

**The way, in plain words.**

1. The body gives a proper cone, the questions give a list of rules, and the map of sheets gives a
   map of pairs (first and second part).
2. `CoreOfLists` gives a linear bijection of the rows onto the Hermitian matrices of some size. It
   takes the cone onto the matrices that are not below nought, and the map to conjugation by half
   the trade.
3. The first entry of a row need not be the trace of its matrix yet. But it is a rule that is
   above nought on the whole cone, the row nought left out. So it is the trace with a matrix above
   nought, and this is `Bᴴ B` for some `B`. If each matrix is taken between `B` and its adjoint,
   the first entry is the trace. The rest stays as it was (`FromCones.exists_fitting`).
4. Half the sum of the first entry and the entry of a question is a rule that is not below nought
   on the cone, and not above the first entry. So it is the trace with a matrix that can stand for
   a question (`FromCones.exists_questions`).
5. The entries of a row tell the row, and nothing else is asked of a full list
   (`FromCones.fullList_of`).
6. The members of the body are the rows with first entry one, so they belong to the density
   matrices. The sheet of the matrix of a pair is the pair as a sheet (`FromCones.sheetOf_mat`).

Steps 3 to 6 are `FromCones.of_bijection`. They do not ask where the bijection comes from.
-/

namespace HalfATrade
namespace FromCones

open Matrix
open Levels
open World_ (Sheet pair)
open scoped Kronecker ComplexOrder TensorProduct

variable {Q : Type*} {N : ℕ}

/-! ## The first entry becomes the trace -/

/-- **The bijection can be changed so that the first entry of a row is the trace.** Let a linear
bijection of the rows onto the Hermitian matrices take the cone over `S` onto the matrices that
are not below nought. Then there is a matrix `B` that can be undone, such that the first entry of
each row is the trace of its matrix, once this has been taken between `B` and the adjoint of `B`.
-/
theorem exists_fitting {S : Set (Q → ℝ)}
    (Φ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ y, y ∈ cone S ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef) :
    ∃ B B' : Matrix (Fin N) (Fin N) ℂ, ∃ hB : B * B' = 1, ∀ w,
      (Φ.trans (between B B' hB) w : Matrix (Fin N) (Fin N) ℂ).trace = (w none : ℂ) := by
  obtain ⟨A, hA, hf⟩ := exists_matrix
    ((LinearMap.proj none : (Option Q → ℝ) →ₗ[ℝ] ℝ) ∘ₗ Φ.symm.toLinearMap)
  have hf' : ∀ w, (Φ w * A : Matrix (Fin N) (Fin N) ℂ).trace.re = w none := by
    intro w
    rw [← hf (Φ w)]
    simp
  have hpos : A.PosDef := by
    refine posDef_of_trace hA fun X hX hne => ?_
    have h1 : Φ (Φ.symm ⟨X, hX.isHermitian⟩) = ⟨X, hX.isHermitian⟩ := Φ.apply_symm_apply _
    have h2 := hf' (Φ.symm ⟨X, hX.isHermitian⟩)
    have h3 : Φ.symm ⟨X, hX.isHermitian⟩ ∈ cone S := by
      rw [h, h1]
      exact hX
    rw [h1] at h2
    change (X * A).trace.re = _ at h2
    rw [h2]
    obtain ⟨c, hc, Y, hY, e⟩ := h3
    have h4 : Φ.symm ⟨X, hX.isHermitian⟩ none = c := by
      rw [e]
      simp [row]
    rw [h4]
    refine lt_of_le_of_ne hc fun h5 => hne ?_
    rw [← h5, zero_smul] at e
    rw [e, map_zero] at h1
    exact (congrArg Subtype.val h1).symm
  obtain ⟨B, B', hr, hB⟩ := exists_root hpos
  refine ⟨B, B', hB, fun w => ?_⟩
  rw [LinearEquiv.trans_apply, between_apply, Matrix.trace_mul_cycle, hr, Matrix.trace_mul_comm,
    ← ofReal_trace_mul (Φ w).2 hA, hf']

/-! ## The questions -/

/-- **Each question has a matrix.** Let a linear bijection of the rows onto the Hermitian matrices
take the cone over `S` onto the matrices that are not below nought, and the first entry to the
trace, and let no leaning in `S` be above one. Then there is a matrix for each question, such that
neither the matrix of yes nor that of no is below nought, and each entry of a row is the trace of
its matrix with the matrix that belongs to this entry. -/
theorem exists_questions {S : Set (Q → ℝ)}
    (Φ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ y, y ∈ cone S ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef)
    (htr : ∀ w, (Φ w : Matrix (Fin N) (Fin N) ℂ).trace = (w none : ℂ))
    (hb : ∀ X ∈ S, ∀ q, |X q| ≤ 1) :
    ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, (∀ q a, (answer E q a).PosSemidef) ∧
      ∀ w i, ((Φ w : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace = (w i : ℂ) := by
  have key : ∀ q : Q, ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧
      ∀ w, ((Φ w : Matrix (Fin N) (Fin N) ℂ) * A).trace.re = (w none + w (some q)) / 2 := by
    intro q
    obtain ⟨A, hA, hf⟩ := exists_matrix (((1 / 2 : ℝ) •
      ((LinearMap.proj none : (Option Q → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (some q))) ∘ₗ
        Φ.symm.toLinearMap)
    refine ⟨A, hA, fun w => ?_⟩
    rw [← hf (Φ w)]
    simp
    ring
  choose E hE1 hE2 using key
  have hrow : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.PosSemidef →
      ∃ w, (Φ w : Matrix (Fin N) (Fin N) ℂ) = X ∧ ∀ q, |w (some q)| ≤ w none := by
    intro X hX
    have h1 : Φ (Φ.symm ⟨X, hX.isHermitian⟩) = ⟨X, hX.isHermitian⟩ := Φ.apply_symm_apply _
    have h3 : Φ.symm ⟨X, hX.isHermitian⟩ ∈ cone S := by
      rw [h, h1]
      exact hX
    refine ⟨Φ.symm ⟨X, hX.isHermitian⟩, congrArg Subtype.val h1, fun q => ?_⟩
    obtain ⟨c, hc, Y, hY, e⟩ := h3
    rw [e]
    simp only [Pi.smul_apply, row, smul_eq_mul, mul_one, abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (hb Y hY q)
  refine ⟨E, ?_, ?_⟩
  · rintro q (_ | _)
    · refine posSemidef_of_trace (Matrix.isHermitian_one.sub (hE1 q)) fun X hX => ?_
      obtain ⟨w, rfl, hw⟩ := hrow X hX
      simp only [answer]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, htr, hE2,
        Complex.ofReal_re]
      linarith [(abs_le.mp (hw q)).2]
    · refine posSemidef_of_trace (hE1 q) fun X hX => ?_
      obtain ⟨w, rfl, hw⟩ := hrow X hX
      simp only [answer]
      rw [hE2]
      linarith [(abs_le.mp (hw q)).1]
  · rintro w (_ | q)
    · simp only [yesLessNo]
      rw [Matrix.mul_one, htr]
    · simp only [yesLessNo]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, htr,
        ← ofReal_trace_mul (Φ w).2 (hE1 q), hE2, smul_eq_mul]
      push_cast
      ring

/-- **The questions are a full list.** Let there be a matrix for each question, such that neither
the matrix of yes nor that of no is below nought, and let each entry of a row be the trace of its
matrix with the matrix that belongs to this entry. Then the matrix one and the matrices of the
questions are a basis of all matrices. -/
theorem fullList_of [Fintype Q] [DecidableEq Q]
    (Φ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (h0 : ∀ q a, (answer E q a).PosSemidef)
    (h : ∀ w i, ((Φ w : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace = (w i : ℂ)) :
    FullList E := by
  have h1 : ∀ w, ((Φ w : Matrix (Fin N) (Fin N) ℂ) * withOne E none).trace = (w none : ℂ) :=
    fun w => h w none
  have h2 : ∀ w q, ((Φ w : Matrix (Fin N) (Fin N) ℂ) * withOne E (some q)).trace =
      ((w none : ℂ) + w (some q)) / 2 := by
    intro w q
    have e : withOne E (some q) = (1 / 2 : ℂ) • (yesLessNo E none + yesLessNo E (some q)) := by
      simp only [withOne, yesLessNo]
      module
    rw [e, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, h, h, smul_eq_mul]
    ring
  refine ⟨h0, Fintype.linearIndependent_iff.mpr fun g hg => ?_, fun M _ => ?_⟩
  · have h3 : ∀ w : Option Q → ℝ,
        g none * w none + ∑ q, g (some q) * (((w none : ℂ) + w (some q)) / 2) = 0 := by
      intro w
      have h4 := congrArg (fun X => ((Φ w : Matrix (Fin N) (Fin N) ℂ) * X).trace) hg
      simp only [Fintype.sum_option, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, h1, h2, Matrix.mul_zero,
        Matrix.trace_zero] at h4
      exact h4
    have h5 : ∀ q, g (some q) = 0 := by
      intro q
      have h6 := h3 (Pi.single (some q) 1)
      simpa [Pi.single_apply, apply_ite Complex.ofReal, ite_div] using h6
    rintro (_ | q)
    · have h6 := h3 (Pi.single none 1)
      simpa [h5] using h6
    · exact h5 q
  · have e : M = ∑ i, ((Φ (Pi.single i 1) : Matrix (Fin N) (Fin N) ℂ) * M).trace •
        yesLessNo E i := by
      refine sub_eq_zero.mp (eq_zero_of_hermitian fun X hX => ?_)
      obtain ⟨w, hw⟩ : ∃ w, (Φ w : Matrix (Fin N) (Fin N) ℂ) = X :=
        ⟨Φ.symm ⟨X, hX⟩, congrArg Subtype.val (Φ.apply_symm_apply _)⟩
      have h3 : (Φ w : Matrix (Fin N) (Fin N) ℂ) =
          ∑ i, w i • (Φ (Pi.single i 1) : Matrix (Fin N) (Fin N) ℂ) := by
        have h4 : w = ∑ i, w i • (Pi.single i 1 : Option Q → ℝ) := by
          funext i
          simp [Pi.single_apply]
        conv_lhs => rw [h4, map_sum]
        simp
      rw [← hw, Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
      conv_lhs => rw [h3]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.real_smul, smul_eq_mul, mul_comm]
    have hmem : ∀ i, withOne E i ∈ Submodule.span ℂ (Set.range (withOne E)) :=
      fun i => Submodule.subset_span ⟨i, rfl⟩
    rw [e]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    cases i with
    | none => exact hmem none
    | some q => exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem (some q))) (hmem none)

/-! ## Sheets -/

/-- **The sheet of the matrix of a pair is the pair as a sheet**, if each entry of a row is the
trace of its matrix with the matrix that belongs to this entry. -/
theorem sheetOf_mat [Fintype Q] [DecidableEq Q]
    (Φ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ w i, ((Φ w : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace = (w i : ℂ))
    (w : (Option Q → ℝ) ⊗[ℝ] (Option Q → ℝ)) :
    sheetOf E (JustQuantum.mat Φ w) = toSheet Q w := by
  let f : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ →ₗ[ℝ] Sheet Q :=
    { toFun := sheetOf E
      map_add' := fun R R' => by
        funext i j
        simp [sheetOf, Matrix.add_mul]
      map_smul' := fun c R => by
        funext i j
        simp [sheetOf] }
  have h1 : f ∘ₗ JustQuantum.mat Φ = (toSheet Q).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    change sheetOf E (JustQuantum.mat Φ (x ⊗ₜ y)) = toSheet Q (x ⊗ₜ y)
    funext i j
    rw [toSheet_tmul, mat_tmul, sheetOf, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, h, h,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  exact LinearMap.congr_fun h1 w

/-! ## All together -/

/-- **What such a bijection gives.** Let `S` be a body of leanings, none of them above one, and
`T` a linear map of sheets. Let a linear bijection of the rows onto the Hermitian `N` by `N`
matrices take the cone over `S` onto the matrices that are not below nought, and let it take `T`,
as a map of pairs, to conjugation by half the trade. Then there is a full list of questions for
quantum things with `N` levels, such that `S` is what density matrices give, and each sheet is the
sheet of a Hermitian matrix of pairs which `T` turns by half the trade. -/
theorem of_bijection [Fintype Q] [DecidableEq Q] {S : Set (Q → ℝ)}
    {T : Sheet Q →ₗ[ℝ] Sheet Q} (hb : ∀ X ∈ S, ∀ q, |X q| ≤ 1)
    (Φ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (hΦ : ∀ y, y ∈ cone S ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef)
    (hT : ∀ w, JustQuantum.mat Φ (onPairs T w) =
      JustQuantum.Uh (Fin N) * JustQuantum.mat Φ w * (JustQuantum.Uh (Fin N))ᴴ) :
    ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      S = {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re} ∧
      ∀ F : Sheet Q, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
        R.IsHermitian ∧ sheetOf E R = F ∧
        sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = T F := by
  obtain ⟨B, B', hB, htr⟩ := exists_fitting Φ hΦ
  have hΨ : ∀ y, y ∈ cone S ↔
      (Φ.trans (between B B' hB) y : Matrix (Fin N) (Fin N) ℂ).PosSemidef :=
    fun y => (hΦ y).trans (between_posSemidef B B' hB (Φ y)).symm
  have hT' : ∀ w, JustQuantum.mat (Φ.trans (between B B' hB)) (onPairs T w) =
      halfSwap (Fin N) * JustQuantum.mat (Φ.trans (between B B' hB)) w * (halfSwap (Fin N))ᴴ := by
    intro w
    rw [mat_between, mat_between, hT, same_turn, halfSwap_both]
  generalize Φ.trans (between B B' hB) = Ψ at htr hΨ hT'
  obtain ⟨E, hE0, hE⟩ := exists_questions Ψ hΨ htr hb
  refine ⟨E, fullList_of Ψ hE0 hE, ?_, fun F => ?_⟩
  · ext X
    constructor
    · intro hX
      refine ⟨Ψ (row X), ⟨(hΨ _).mp (row_mem hX), ?_⟩, fun q => ?_⟩
      · rw [htr]
        simp [row]
      · rw [hE, Complex.ofReal_re]
        rfl
    · rintro ⟨r, hr, hX⟩
      obtain ⟨w, hw⟩ : ∃ w, (Ψ w : Matrix (Fin N) (Fin N) ℂ) = r :=
        ⟨Ψ.symm ⟨r, hr.not_below.isHermitian⟩, congrArg Subtype.val (Ψ.apply_symm_apply _)⟩
      have h4 : w none = 1 := by
        have h5 := htr w
        rw [hw, hr.trace_one] at h5
        exact_mod_cast h5.symm
      obtain ⟨Y, hY, rfl⟩ := exists_row ((hΨ w).mpr (by rw [hw]; exact hr.not_below)) h4
      have h6 : X = Y := by
        funext q
        rw [hX q, ← hw, hE, Complex.ofReal_re]
        rfl
      rw [h6]
      exact hY
  · refine ⟨JustQuantum.mat Ψ ((toSheet Q).symm F), mat_hermitian Ψ _, ?_, ?_⟩
    · rw [sheetOf_mat Ψ hE, LinearEquiv.apply_symm_apply]
    · rw [← hT', sheetOf_mat Ψ hE, toSheet_onPairs, LinearEquiv.apply_symm_apply]

/-- There are two entries or more if there is a question. -/
theorem two_entries [Fintype Q] [Nonempty Q] : 2 ≤ Module.finrank ℝ (Option Q → ℝ) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option]
  have := Fintype.card_pos (α := Q)
  omega

end FromCones

open FromCones in
/-- **From cones to sheets.** If the claim holds for proper cones, pairs and lists of rules
(`CoreOfLists`), then it holds for bodies of leanings and linear maps of sheets (`CoreOfSheets`).
This takes `CoreOfLists` for granted and does not prove it. -/
theorem core_of_sheets (core : JustQuantum.CoreOfLists) : CoreOfSheets := by
  intro Q _ _ _ S T hC hK hi hb h1 h2 h3
  obtain ⟨N, hN, Φ, hΦ, hT⟩ := core (Option Q → ℝ) (cone S) (ofList Q) (onPairs T)
    (cone_proper hC hK hi) two_entries (half_trade hb h1 h2 h3)
  exact ⟨N, hN, of_bijection hb Φ hΦ hT⟩

end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
