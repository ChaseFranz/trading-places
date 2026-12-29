import TradingPlaces.Proof.JustQuantumBackToConesB
import TradingPlaces.Proof.JustQuantumFromCones

/-!
# From sheets back to cones (part 2)

**What is proved.**

* `HalfATrade.lists_of_sheets`: if the claim holds for bodies of leanings and linear maps of
  sheets (`CoreOfSheets`), it holds for proper cones, pairs and lists of rules
  (`JustQuantum.CoreOfLists`).
* `HalfATrade.lists_iff_sheets`: so the two joints say the same. Nothing is lost on the way from
  the one to the other. Neither of them is proved here.

**The way, in plain words.**

1. The rules of the list that make a basis give coordinates, and these give a body of leanings and
   a map of sheets as `CoreOfSheets` asks for (first and second part).
2. `CoreOfSheets` gives a full list of questions. The traces with its matrices tell each Hermitian
   matrix, and each row of numbers comes from one. This is a linear bijection of the rows onto the
   Hermitian matrices (`FromCones.exists_bijection`).
3. The body is what density matrices give. So the cone over it belongs to the matrices that are
   not below nought (`FromCones.cone_iff`).
4. A Hermitian matrix of pairs is told by its sheet (`FromCones.sheetOf_injective`). So the matrix
   which `CoreOfSheets` gives for a sheet is the matrix of the pair, and half the trade turns it.
-/

namespace HalfATrade
namespace FromCones

open Matrix
open Levels
open World_ (Sheet pair)
open scoped Kronecker ComplexOrder TensorProduct

/-! ## A full list gives a bijection -/

section FullLists

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

theorem yesLessNo_hermitian (hE : FullList E) (i : Option Q) : (yesLessNo E i).IsHermitian := by
  cases i with
  | none => exact Matrix.isHermitian_one
  | some q =>
    have h := (hE.not_below q true).isHermitian
    refine Matrix.IsHermitian.sub ?_ Matrix.isHermitian_one
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    congr 1

/-- The matrix one and the matrices of the questions, told by those that belong to the entries. -/
theorem withOne_eq (E : Q → Matrix (Fin N) (Fin N) ℂ) (i : Option Q) :
    withOne E i = (1 / 2 : ℂ) • (yesLessNo E none + yesLessNo E i) := by
  cases i <;> simp only [withOne, yesLessNo] <;> module

/-- The traces with the matrices that belong to the entries tell a matrix. -/
theorem same_of_entries (hE : FullList E) {r r' : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i, (r * yesLessNo E i).trace = (r' * yesLessNo E i).trace) : r = r' := by
  refine sub_eq_zero.mp (eq_zero_of_list hE ?_)
  have h1 : ∀ i, ((r - r') * yesLessNo E i).trace = 0 := fun i => by
    rw [Matrix.sub_mul, Matrix.trace_sub, h, sub_self]
  intro i
  rw [withOne_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, h1, h1,
    add_zero, smul_zero]

/-- For each row there is a Hermitian matrix with these entries. -/
theorem exists_hermitian [Fintype Q] [DecidableEq Q] (hE : FullList E) (w : Option Q → ℝ) :
    ∃ r : Matrix (Fin N) (Fin N) ℂ, r.IsHermitian ∧
      ∀ i, (r * yesLessNo E i).trace = (w i : ℂ) := by
  choose D hD1 hD2 hD3 hD4 using exists_direction hE
  have hN : (N : ℂ) ≠ 0 := by
    obtain ⟨i⟩ := hE.nonempty
    exact_mod_cast (i.pos).ne'
  have hY : ∀ q p, (D q * yesLessNo E (some p)).trace = if q = p then 4 else 0 := by
    intro q p
    simp only [yesLessNo]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      hD2, sub_zero]
    split_ifs with hqp
    · rw [← hqp, hD3, smul_eq_mul]
      norm_num
    · rw [hD4 q p (Ne.symm hqp), smul_zero]
  obtain ⟨r0, h0, h1⟩ : ∃ r : Matrix (Fin N) (Fin N) ℂ, r.IsHermitian ∧ r.trace = 1 := by
    refine ⟨((N : ℝ)⁻¹ : ℝ) • 1,
      Matrix.IsHermitian.smul Matrix.isHermitian_one (star_trivial _), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ hN
  have h2 : ∀ q, (((r0 * yesLessNo E (some q)).trace.re : ℝ) : ℂ) =
      (r0 * yesLessNo E (some q)).trace := fun q => ofReal_trace_mul h0 (yesLessNo_hermitian hE _)
  refine ⟨w none • r0 +
    ∑ q, ((w (some q) - w none * (r0 * yesLessNo E (some q)).trace.re) / 4) • D q, ?_, ?_⟩
  · refine (h0.smul (star_trivial _)).add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.conjTranspose_smul, (hD1 q).eq, star_trivial]
  · rintro (_ | p)
    · simp only [yesLessNo, Matrix.mul_one]
      rw [Matrix.trace_add, Matrix.trace_smul, h1, Matrix.trace_sum]
      simp [hD2]
    · rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul,
        Matrix.trace_sum]
      simp only [Matrix.smul_mul, Matrix.trace_smul, hY, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Complex.real_smul]
      push_cast
      linear_combination (-(w none : ℂ)) * h2 p

/-- A Hermitian matrix of pairs is told by its sheet. -/
theorem sheetOf_injective (hE : FullList E) {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hR : R.IsHermitian) (hR' : R'.IsHermitian) (h : sheetOf E R = sheetOf E R') : R = R' := by
  refine sub_eq_zero.mp (eq_zero_of_products hE ?_)
  have h1 : ∀ i j, ((R - R') * (yesLessNo E i ⊗ₖ yesLessNo E j)).trace = 0 := by
    intro i j
    have hK : (yesLessNo E i ⊗ₖ yesLessNo E j).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (yesLessNo_hermitian hE i).eq,
        (yesLessNo_hermitian hE j).eq]
    have h2 : (R * (yesLessNo E i ⊗ₖ yesLessNo E j)).trace.re =
        (R' * (yesLessNo E i ⊗ₖ yesLessNo E j)).trace.re := congrFun (congrFun h i) j
    rw [Matrix.sub_mul, Matrix.trace_sub, ← ofReal_trace_mul hR hK, ← ofReal_trace_mul hR' hK, h2,
      sub_self]
  intro i j
  rw [withOne_eq E i, withOne_eq E j]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.add_kronecker,
    Matrix.kronecker_add, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, h1,
    add_zero, smul_zero]

variable [Fintype Q] [DecidableEq Q]

/-- **A full list gives a linear bijection of the rows onto the Hermitian matrices**, such that
each entry of a row is the trace of its matrix with the matrix that belongs to this entry. -/
theorem exists_bijection (hE : FullList E) :
    ∃ Ψ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ),
      ∀ w i, ((Ψ w : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace = (w i : ℂ) := by
  let θ : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] (Option Q → ℝ) :=
    { toFun := fun r i => ((r : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace.re
      map_add' := fun r s => by
        funext i
        simp [Matrix.add_mul]
      map_smul' := fun c r => by
        funext i
        simp }
  have hθ : ∀ r i, ((θ r i : ℝ) : ℂ) = ((r : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace :=
    fun r i => ofReal_trace_mul r.2 (yesLessNo_hermitian hE i)
  have hinj : Function.Injective θ := by
    intro r s h
    refine Subtype.ext (same_of_entries hE fun i => ?_)
    rw [← hθ, ← hθ, h]
  have hsurj : Function.Surjective θ := by
    intro w
    obtain ⟨r, hr, h⟩ := exists_hermitian hE w
    refine ⟨⟨r, hr⟩, funext fun i => ?_⟩
    have h1 : ((θ ⟨r, hr⟩ i : ℝ) : ℂ) = (w i : ℂ) := (hθ ⟨r, hr⟩ i).trans (h i)
    exact_mod_cast h1
  refine ⟨(LinearEquiv.ofBijective θ ⟨hinj, hsurj⟩).symm, fun w i => ?_⟩
  rw [← hθ]
  congr 1
  exact congrFun ((LinearEquiv.ofBijective θ ⟨hinj, hsurj⟩).apply_symm_apply w) i

omit [Fintype Q] [DecidableEq Q] in
/-- **The cone over what the density matrices give** belongs to the matrices that are not below
nought. -/
theorem cone_iff (hE : FullList E) {S : Set (Q → ℝ)} (hne : S.Nonempty)
    (hS : S = {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re})
    {Ψ : (Option Q → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ)}
    (hΨ : ∀ w i, ((Ψ w : Matrix (Fin N) (Fin N) ℂ) * yesLessNo E i).trace = (w i : ℂ))
    (w : Option Q → ℝ) : w ∈ cone S ↔ (Ψ w : Matrix (Fin N) (Fin N) ℂ).PosSemidef := by
  constructor
  · rintro ⟨c, hc, X, hX, rfl⟩
    rw [hS] at hX
    obtain ⟨r, hr, hX⟩ := hX
    have h1 : (Ψ (row X) : Matrix (Fin N) (Fin N) ℂ) = r := by
      refine same_of_entries hE ?_
      rintro (_ | q)
      · rw [hΨ]
        simp [row, yesLessNo, hr.trace_one]
      · rw [hΨ, ← ofReal_trace_mul hr.not_below.isHermitian (yesLessNo_hermitian hE _), ← hX q]
        rfl
    rw [map_smul]
    change (c • (Ψ (row X) : Matrix (Fin N) (Fin N) ℂ)).PosSemidef
    rw [h1]
    exact hr.not_below.smul hc
  · intro h
    have htr : (Ψ w : Matrix (Fin N) (Fin N) ℂ).trace = (w none : ℂ) := by
      simpa [yesLessNo] using hΨ w none
    have h0 : 0 ≤ w none := by
      have h1 := h.trace_nonneg
      rw [htr] at h1
      exact_mod_cast h1
    rcases h0.eq_or_lt with h1 | h1
    · obtain ⟨X, hX⟩ := hne
      have h2 : (Ψ w : Matrix (Fin N) (Fin N) ℂ) = 0 := by
        rw [← h.trace_eq_zero_iff, htr, ← h1, Complex.ofReal_zero]
      have h3 : w = 0 := (LinearEquiv.map_eq_zero_iff Ψ).mp (Subtype.ext h2)
      exact ⟨0, le_rfl, X, hX, by rw [h3, zero_smul]⟩
    · have hne' : (Ψ w : Matrix (Fin N) (Fin N) ℂ).trace ≠ 0 := by
        rw [htr]
        exact_mod_cast h1.ne'
      refine ⟨w none, h0, fun q => (w none)⁻¹ * w (some q), ?_, ?_⟩
      · rw [hS]
        refine ⟨_, density_of h hne', fun q => ?_⟩
        rw [Matrix.smul_mul, Matrix.trace_smul, htr, hΨ, smul_eq_mul, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      · funext i
        cases i with
        | none => simp [row]
        | some q => simp [row, mul_inv_cancel_left₀ h1.ne']

end FullLists

end FromCones

open FromCones Levels Matrix World_
open scoped TensorProduct

/-- **From sheets back to cones.** If the claim holds for bodies of leanings and linear maps of
sheets (`CoreOfSheets`), then it holds for proper cones, pairs and lists of rules (`CoreOfLists`).
This takes `CoreOfSheets` for granted and does not prove it. -/
theorem lists_of_sheets (sheets : CoreOfSheets) : JustQuantum.CoreOfLists := by
  intro W _ _ _ _ _ _ _ C F T hC h2 hT
  obtain ⟨m, b, hb⟩ := exists_basis hT.tells_all h2
  obtain ⟨l, hl1, hl2⟩ := exists_coordinates b
  have hP : Fits l C := fits_of_rules (fun i => hT.rules _ (hb i)) hl1 hl2
  have hi := body_inner hC hP
  have hne : (body l C).Nonempty := hi.mono interior_subset
  have twice : ∀ G i j, onSheets l T (onSheets l T G) i j = G j i := by
    intro G i j
    obtain ⟨w, rfl⟩ := (pairSheet l).surjective G
    rw [onSheets_pairSheet, onSheets_pairSheet, hT.twice, pairSheet_comm]
    rfl
  have alike : ∀ X ∈ body l C, onSheets l T (fun i j => row X i * row X j) =
      fun i j => row X i * row X j := by
    intro X hX
    rw [← pairSheet_rows l X X, onSheets_pairSheet, hT.alike _ hX]
  obtain ⟨N, hN, E, hE, hS, hF⟩ := sheets (Fin (m + 1)) (body l C) (onSheets l T) (body_convex hC)
    (body_compact hC hP) hi (body_bound hP) twice alike (still_on_sheets hC hT hb hl1 hl2 hne)
  obtain ⟨Ψ, hΨ⟩ := exists_bijection hE
  refine ⟨N, hN, l.trans Ψ, fun y => ?_, fun w => ?_⟩
  · rw [mem_iff hC hP hne y, cone_iff hE hne hS hΨ, LinearEquiv.trans_apply]
  · have hm : ∀ w, sheetOf E (JustQuantum.mat (l.trans Ψ) w) = pairSheet l w := by
      intro w
      have h : JustQuantum.mat (l.trans Ψ) =
          JustQuantum.mat Ψ ∘ₗ (TensorProduct.congr l l).toLinearMap :=
        TensorProduct.ext' fun x y => rfl
      rw [h]
      exact sheetOf_mat Ψ hΨ _
    obtain ⟨R, hR, hR1, hR2⟩ := hF (pairSheet l w)
    have e1 : R = JustQuantum.mat (l.trans Ψ) w :=
      sheetOf_injective hE hR (mat_hermitian _ _) (hR1.trans (hm w).symm)
    have e2 : halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ = JustQuantum.mat (l.trans Ψ) (T w) :=
      sheetOf_injective hE (Matrix.isHermitian_mul_mul_conjTranspose _ hR) (mat_hermitian _ _)
        (by rw [hR2, onSheets_pairSheet, hm])
    rw [← e2, e1, same_turn]

/-- **The two joints say the same.** The claim for proper cones, pairs and lists of rules holds if
and only if the claim for bodies of leanings and linear maps of sheets holds. Neither of them is
proved here. -/
theorem lists_iff_sheets : JustQuantum.CoreOfLists ↔ CoreOfSheets :=
  ⟨core_of_sheets, lists_of_sheets⟩

end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
