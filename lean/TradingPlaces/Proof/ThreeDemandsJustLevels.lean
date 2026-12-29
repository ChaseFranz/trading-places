import TradingPlaces.Proof.ThreeDemandsJustPure

/-!
# Three demands: levels within levels (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

A part of the question *can anything else be let in?*

What is proved here, in plain words:

* `levels_in_levels`: let quantum things with `N` levels, two or more, be asked a list `E` that
  tells all, and quantum things with `N'` levels a list `E'` that tells all, for the same questions.
  Let each way of the first be a way of the second. And let one and the same step be half the trade
  for both. Then the first are the second, kept to `N` of their levels: there is a matrix `V` that
  takes the `N` levels one to one into the `N'` levels and keeps all lengths and angles
  (`Vᴴ V = 1`), and the matrix of each question of `E` is that of `E'` seen from there
  (`E q = Vᴴ * E' q * V`).

The way: the map that carries the matrices over takes two sharp opposites to two sharp opposites
(`sharp_opposites`). From there on it goes along with products of the matrices that have a single
one, and so with all products. Such a map is `a ↦ V a Vᴴ`.
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N N' : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
  {E' : Q → Matrix (Fin N') (Fin N') ℂ}

namespace Three

/-! ## Matrices with a single one -/

/-- The matrix that has a one at the place `i`, `j` and nought everywhere else. -/
def unit (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ := Matrix.single i j 1

theorem unit_mul_same (i j k : Fin N) : unit i j * unit j k = unit i k := by
  simp [unit]

theorem unit_mul_ne (i : Fin N) {j k : Fin N} (h : j ≠ k) (l : Fin N) :
    unit i j * unit k l = 0 := by
  simp [unit, h]

theorem unit_star (i j : Fin N) : (unit i j)ᴴ = unit j i := by
  rw [unit, Matrix.conjTranspose_single, star_one, unit]

theorem density_unit (i : Fin N) : Density (unit i i) := by
  refine ⟨?_, by simp [unit]⟩
  rw [unit, ← Matrix.diagonal_single]
  refine Matrix.PosSemidef.diagonal fun k => ?_
  by_cases h : k = i
  · subst h
    simp
  · simp [h]

/-- Two linear maps that say the same of each matrix with a single one are the same. -/
theorem ext_units {V : Type*} [AddCommGroup V] [Module ℂ V] {f g : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] V}
    (h : ∀ i j, f (unit i j) = g (unit i j)) : f = g := by
  refine (Matrix.stdBasis ℂ (Fin N) (Fin N)).ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [Matrix.stdBasis_eq_single]
  exact h i j

/-- If two matrices have the same trace, and the same trace with each question of a list that tells
all, they are the same. -/
theorem eq_of_list (hE : TellsAll E) {a b : Matrix (Fin N) (Fin N) ℂ} (h1 : a.trace = b.trace)
    (h2 : ∀ q, (a * E q).trace = (b * E q).trace) : a = b := by
  refine eq_of_trace_mul fun X => ?_
  let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ a)
  let g : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ b)
  have h3 : f = g := by
    refine LinearMap.ext_on (top_le_iff.mp hE.enough) ?_
    rintro _ ⟨_ | q, rfl⟩
    · change (a * 1).trace = (b * 1).trace
      rw [Matrix.mul_one, Matrix.mul_one, h1]
    · exact h2 q
  exact LinearMap.congr_fun h3 X

/-! ## Taken in from the one side -/

section Absorb

variable {m : Type*} [Fintype m] {P X : Matrix m m ℂ}

theorem absorb_left (hP : P * P = P) (h : P * X - X * P = X) : P * X = X := by
  have h1 : P * X * P = 0 := by
    have h2 := congrArg (P * ·) h
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hP] at h2
    exact sub_eq_self.mp h2
  have h3 : X * P = 0 := by
    have h2 := congrArg (· * P) h
    simp only [Matrix.sub_mul] at h2
    rw [h1, Matrix.mul_assoc, hP, zero_sub] at h2
    have h4 : (2 : ℂ) • (X * P) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  rwa [h3, sub_zero] at h

theorem absorb_right (hP : P * P = P) (h : X * P - P * X = X) : X * P = X := by
  have h1 : P * X * P = 0 := by
    have h2 := congrArg (· * P) h
    simp only [Matrix.sub_mul] at h2
    rw [Matrix.mul_assoc X, hP] at h2
    exact sub_eq_self.mp h2
  have h3 : P * X = 0 := by
    have h2 := congrArg (P * ·) h
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hP] at h2
    rw [h1, zero_sub] at h2
    have h4 : (2 : ℂ) • (P * X) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  rwa [h3, sub_zero] at h

end Absorb

/-! ## The map goes along with products -/

section Products

variable {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N') (Fin N') ℂ}

/-- **Sharp opposites go over to sharp opposites.** Conditions: `E` tells all, `Φ` carries the
matrices over, it goes along with the bracket, and `i` is not `j`. Then the matrix with a single one
at `i`, `i` goes over to the density matrix of a single vector, and its product with what comes of
the one at `j`, `j` is nought. -/
theorem carried_sharp (hE : TellsAll E) (hN : 1 ≤ N) (hΦ : Carried E E' Φ)
    (hB : ∀ a b, Φ (a * b - b * a) = Φ a * Φ b - Φ b * Φ a) {i j : Fin N} (hij : i ≠ j) :
    ∃ u : Fin N' → ℂ, star u ⬝ᵥ u = 1 ∧ Φ (unit i i) = vecMulVec u (star u) ∧
      Φ (unit j j) * Φ (unit i i) = 0 := by
  refine sharp_opposites (hΦ.density _ (density_unit i)) (hΦ.density _ (density_unit j)) ?_
    (F := Φ (unit i j)) ?_ ?_
  · intro h
    have h1 : unit i i = unit j j := by
      refine eq_of_list hE ?_ fun q => ?_
      · rw [(density_unit i).trace_one, (density_unit j).trace_one]
      · have e1 := hΦ.same (unit i i) q true
        have e2 := hΦ.same (unit j j) q true
        rw [h] at e1
        exact e1.symm.trans e2
    have h2 := congrFun (congrFun h1 i) i
    simp [unit, hij.symm] at h2
  · have h1 := hB (unit i i - unit j j) (unit i j)
    have h2 : (unit i i - unit j j) * unit i j - unit i j * (unit i i - unit j j) =
        (2 : ℂ) • unit i j := by
      rw [Matrix.sub_mul, Matrix.mul_sub, unit_mul_same, unit_mul_same, unit_mul_ne _ hij.symm,
        unit_mul_ne _ hij.symm, two_smul]
      abel
    rw [h2, map_smul, map_sub] at h1
    exact h1.symm
  · have h1 := hB (unit i j) (unit j i)
    rw [unit_mul_same, unit_mul_same, map_sub, ← unit_star i j, hΦ.star hN] at h1
    exact h1.symm

/-- **The map goes along with products.** Conditions: `E` tells all, there are two levels or more,
`Φ` carries the matrices over, and it goes along with the bracket. -/
theorem carried_mul (hE : TellsAll E) (hN : 2 ≤ N) (hΦ : Carried E E' Φ)
    (hB : ∀ a b, Φ (a * b - b * a) = Φ a * Φ b - Φ b * Φ a) (a b : Matrix (Fin N) (Fin N) ℂ) :
    Φ (a * b) = Φ a * Φ b := by
  have hN1 : 1 ≤ N := by omega
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have hsq : ∀ i, Φ (unit i i) * Φ (unit i i) = Φ (unit i i) := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨u, hu, h1, -⟩ := carried_sharp hE hN1 hΦ hB hj.symm
    rw [h1, Matrix.vecMulVec_mul_vecMulVec, hu, one_smul]
  have hne : ∀ {i j}, i ≠ j → Φ (unit i i) * Φ (unit j j) = 0 := by
    intro i j hij
    obtain ⟨-, -, -, h1⟩ := carried_sharp hE hN1 hΦ hB hij.symm
    exact h1
  have hl : ∀ i j, Φ (unit i i) * Φ (unit i j) = Φ (unit i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact hsq i
    · refine absorb_left (hsq i) ?_
      rw [← hB, unit_mul_same, unit_mul_ne _ (Ne.symm hij), sub_zero]
  have hr : ∀ i j, Φ (unit i j) * Φ (unit j j) = Φ (unit i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact hsq i
    · refine absorb_right (hsq j) ?_
      rw [← hB, unit_mul_same, unit_mul_ne _ (Ne.symm hij), sub_zero]
  have h0 : ∀ i {j k} l, j ≠ k → Φ (unit i j) * Φ (unit k l) = 0 := by
    intro i j k l hjk
    calc Φ (unit i j) * Φ (unit k l)
        = Φ (unit i j) * (Φ (unit j j) * Φ (unit k k)) * Φ (unit k l) := by
          rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, hl]
      _ = 0 := by rw [hne hjk, Matrix.mul_zero, Matrix.zero_mul]
  have h1 : ∀ i j l, Φ (unit i j) * Φ (unit j l) = Φ (unit i l) := by
    intro i j l
    by_cases hij : i = j
    · subst hij
      exact hl i l
    by_cases hli : l = i
    · subst hli
      have h2 := hB (unit l j) (unit j l)
      rw [unit_mul_same, unit_mul_same, map_sub] at h2
      have h3 := congrArg (Φ (unit l l) * ·) h2
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc] at h3
      rw [hsq, hne hij, hl, h0 l l hij, Matrix.zero_mul, sub_zero, sub_zero] at h3
      exact h3.symm
    · have h2 := hB (unit i j) (unit j l)
      rw [unit_mul_same, unit_mul_ne _ hli, sub_zero, h0 _ _ hli, sub_zero] at h2
      exact h2.symm
  have h2 : ∀ i j b, Φ (unit i j * b) = Φ (unit i j) * Φ b := by
    intro i j b
    have h3 : Φ.comp (LinearMap.mulLeft ℂ (unit i j)) =
        (LinearMap.mulLeft ℂ (Φ (unit i j))).comp Φ := by
      refine ext_units fun k l => ?_
      change Φ (unit i j * unit k l) = Φ (unit i j) * Φ (unit k l)
      by_cases hjk : j = k
      · subst hjk
        rw [unit_mul_same, h1]
      · rw [unit_mul_ne _ hjk, map_zero, h0 _ _ hjk]
    exact LinearMap.congr_fun h3 b
  have h3 : Φ.comp (LinearMap.mulRight ℂ b) = (LinearMap.mulRight ℂ (Φ b)).comp Φ :=
    ext_units fun i j => h2 i j b
  exact LinearMap.congr_fun h3 a

/-- **Such a map is a change of levels.** Conditions as before. Then there is a matrix `V` with
`Vᴴ V = 1`, and `Φ a` is `V a Vᴴ` for each matrix `a`. -/
theorem carried_by_levels (hE : TellsAll E) (hN : 2 ≤ N) (hΦ : Carried E E' Φ)
    (hB : ∀ a b, Φ (a * b - b * a) = Φ a * Φ b - Φ b * Φ a) :
    ∃ V : Matrix (Fin N') (Fin N) ℂ, Vᴴ * V = 1 ∧ ∀ a, Φ a = V * a * Vᴴ := by
  have hN1 : 1 ≤ N := by omega
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have hM := carried_mul hE hN hΦ hB
  let o : Fin N := ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := exists_ne o
  obtain ⟨u, hu, h1, -⟩ := carried_sharp hE hN1 hΦ hB hp.symm
  have h2 : Φ (unit o o) *ᵥ u = u := by
    rw [h1, Matrix.vecMulVec_mulVec, hu, MulOpposite.op_one, one_smul]
  let V : Matrix (Fin N') (Fin N) ℂ := Matrix.of fun k i => (Φ (unit i o) *ᵥ u) k
  refine ⟨V, ?_, fun a => ?_⟩
  · ext i j
    have h3 : (Vᴴ * V) i j = star (Φ (unit i o) *ᵥ u) ⬝ᵥ (Φ (unit j o) *ᵥ u) := rfl
    rw [h3, Matrix.star_mulVec, ← hΦ.star hN1, unit_star, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← hM]
    by_cases hij : i = j
    · subst hij
      rw [unit_mul_same, h2, hu, Matrix.one_apply_eq]
    · rw [unit_mul_ne _ hij, map_zero, Matrix.zero_mulVec, dotProduct_zero, Matrix.one_apply_ne hij]
  · let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N') (Fin N') ℂ :=
      { toFun := fun a => V * a * Vᴴ
        map_add' := fun a b => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c a => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have h3 : Φ = f := by
      refine ext_units fun i j => ?_
      have h4 : V * unit i j * Vᴴ =
          vecMulVec (Φ (unit i o) *ᵥ u) (star (Φ (unit j o) *ᵥ u)) := by
        rw [unit, Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec,
          Matrix.vecMulVec_mul, Matrix.mulVec_single_one]
        congr 1
        funext l
        rw [Matrix.single_one_vecMul]
        rfl
      change Φ (unit i j) = V * unit i j * Vᴴ
      rw [h4, Matrix.star_mulVec, ← Matrix.mul_vecMulVec, ← Matrix.vecMulVec_mul, ← h1,
        ← hΦ.star hN1, unit_star, ← hM, ← hM, unit_mul_same, unit_mul_same]
    exact LinearMap.congr_fun h3 a

end Products

end Three

open Three

/-- **Levels within levels.** Conditions: `E` is a list of questions for quantum things with `N`
levels, two or more, and it tells all; `E'` is a list for quantum things with `N'` levels, for the
same questions, and it tells all; one and the same step is half the trade for both; and each way of
one of the first things is a way of one of the second. Then the first are the second, kept to some
of their levels: there is a matrix `V` with `Vᴴ V = 1`, and `E q = Vᴴ * E' q * V` for each
question. -/
theorem levels_in_levels (hE : TellsAll E) (hE' : TellsAll E') (hN : 2 ≤ N)
    {T : Both Q →ₗ[ℝ] Both Q} (hT : StepIsHalfTheTrade E T) (hT' : StepIsHalfTheTrade E' T)
    (h : quantumWays E ⊆ quantumWays E') :
    ∃ V : Matrix (Fin N') (Fin N) ℂ, Vᴴ * V = 1 ∧ ∀ q, E q = Vᴴ * E' q * V := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Φ, hΦ⟩ := exists_carried hE.not_below hE' hN1 h
  obtain ⟨V, hV, h1⟩ := carried_by_levels hE hN hΦ
    (carried_bracket hE.not_below hE' hN1 hΦ hT hT')
  refine ⟨V, hV, fun q => eq_of_trace_mul fun a => ?_⟩
  have h2 := hΦ.same a q true
  simp only [answer] at h2
  rw [Matrix.trace_mul_comm, ← h2, h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.trace_mul_comm _ a]
  simp only [Matrix.mul_assoc]

end HalfATrade
