import TradingPlaces.Proof.JustQuantumZeros

/-!
# Just the quantum things: a step, the same step undone, and no third (part 2)

*What is proved.*

* `the_words_tell_the_step`, without the joint: if in two worlds one thing can be in the same
  ways, the rim counted in, and in both the things are quantum things, half traded, then the
  numbers of levels are the same, and the second step does what the first does, or what the first
  undone does, to all ways of two that are in both worlds.
* `quantum_ways_of_one_tell_the_step`, `quantum_no_third_step`, given the third joint
  (`CoreOfSheets`): the same for worlds that meet all demands but the last.

*The way, in plain words.* The two worlds may have different matrices `E` and `E'` for the
questions. One linear map leads from the first to the second (`passage`). It takes what is not
below nought to what is not below nought, since the ways are the same. So the second half trade,
seen in the matrices of the first world, is a map of pairs that keeps the zeros
(`JustQuantumZeros.lean`). So it is half the trade or half the trade undone. It is not needed that
the ways of two are those of density matrices of pairs. -/

namespace HalfATrade
namespace JustWorld

open Matrix
open Levels
open scoped Kronecker ComplexOrder

section Both

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two linear maps of the matrices of pairs that do the same to all products are the same. -/
theorem ext_products {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] V} (h : ∀ a b : Matrix n n ℂ, f (a ⊗ₖ b) = g (a ⊗ₖ b)) :
    f = g := by
  refine LinearMap.ext fun R => ?_
  rw [Matrix.matrix_eq_sum_single R, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : Matrix.single p q (R p q) =
      Matrix.single p.1 q.1 (R p q) ⊗ₖ Matrix.single p.2 q.2 1 := by
    rw [Matrix.single_kronecker_single, mul_one]
  rw [e]
  exact h _ _

/-- A linear map of matrices, done for both things. -/
noncomputable def both (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ where
  toFun R := ∑ p, ∑ q, R p q • (L (Matrix.single p.1 q.1 1) ⊗ₖ L (Matrix.single p.2 q.2 1))
  map_add' R R' := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c R := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem both_kronecker (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (a b : Matrix n n ℂ) :
    both L (a ⊗ₖ b) = L a ⊗ₖ L b := by
  let K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    Matrix.kroneckerBilinear (R := ℂ)
  have h : K.compr₂ (both L) = K.compl₁₂ L L := by
    refine LinearMap.ext_basis (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) ?_
    rintro ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
    change both L (Matrix.single i j 1 ⊗ₖ Matrix.single k l 1) =
      L (Matrix.single i j 1) ⊗ₖ L (Matrix.single k l 1)
    rw [Matrix.single_kronecker_single, mul_one]
    simp only [both, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (i, k), Finset.sum_eq_single (j, l)]
    · simp
    · intro q _ hq
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hq), zero_smul]
    · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Matrix.single_apply_of_row_ne (Ne.symm hq), zero_smul]
    · simp
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

theorem both_odd (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (a b : Matrix n n ℂ) :
    both L (odd a b) = odd (L a) (L b) := by
  rw [odd, map_sub, both_kronecker, both_kronecker, odd]

/-- If the trace of the product of two matrices that are not below nought is nought, the product is
nought. -/
theorem mul_eq_zero_of_trace {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  open scoped MatrixOrder in
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  open scoped MatrixOrder in
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose] at hC hD
  have h1 : C * Dᴴ = 0 := by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, ← h, hC, hD, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  calc A * B = Cᴴ * (C * Dᴴ) * D := by rw [hC, hD]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq n] in
/-- A matrix with which no density matrix has a trace below nought is not below nought. -/
theorem posSemidef_of_traces {A : Matrix n n ℂ} (h : ∀ r, Density r → 0 ≤ (r * A).trace) :
    A.PosSemidef := by
  have h1 : ∀ P : Matrix n n ℂ, P.PosSemidef → 0 ≤ (P * A).trace := by
    intro P hP
    by_cases h0 : P.trace = 0
    · rw [hP.trace_eq_zero_iff.mp h0, Matrix.zero_mul, Matrix.trace_zero]
    · have h2 := h _ (density_of hP h0)
      have h3 : (P * A).trace = P.trace * (P.trace⁻¹ • P * A).trace := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h0,
          one_mul]
      rw [h3]
      exact mul_nonneg hP.trace_nonneg h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have h2 := h1 _ (Matrix.posSemidef_vecMulVec_self_star x)
  rwa [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h2

end Both

/-! ## Half a trade, seen in other matrices -/

section Seen

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Half the trade undone, done to the rules after a change `L` of the matrices, and seen before
it. -/
noncomputable def seen (L : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
  (both L.symm.toLinearMap).comp (((LinearMap.mulRight ℂ (halfSwap n)).comp
    (LinearMap.mulLeft ℂ (halfSwap n)ᴴ)).comp (both L.toLinearMap))

theorem seen_apply (L : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ) (K : Matrix (n × n) (n × n) ℂ) :
    seen L K = both L.symm.toLinearMap ((halfSwap n)ᴴ * both L.toLinearMap K * halfSwap n) := rfl

theorem both_symm (L : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ) (K : Matrix (n × n) (n × n) ℂ) :
    both L.toLinearMap (both L.symm.toLinearMap K) = K := by
  have h : (both L.toLinearMap).comp (both L.symm.toLinearMap) = LinearMap.id := by
    refine ext_products fun a b => ?_
    simp [both_kronecker]
  exact LinearMap.congr_fun h K

/-- What half the trade undone makes of what sets two apart. -/
theorem halfSwap_back_odd (a b : Matrix n n ℂ) :
    (halfSwap n)ᴴ * odd a b * halfSwap n = -Complex.I • (odd a b * swap n) := by
  have h1 : swap n * odd a b = -(odd a b * swap n) := by
    have h2 := congrArg (· * swap n) (swap_odd a b)
    simpa only [Matrix.mul_assoc, swap_mul_swap, Matrix.mul_one, Matrix.neg_mul] using h2
  rw [halfSwap_turn_back, swap_odd, h1]
  module

/-- What two leave to the trace that have nothing in common with the one. -/
theorem trace_odd_swap {a b x f : Matrix n n ℂ} (h1 : x * a = 0) (h2 : a * x = 0) :
    (odd a b * swap n * (x ⊗ₖ f)).trace = 0 := by
  have h3 : (a ⊗ₖ b * swap n * (x ⊗ₖ f)).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h1,
      Matrix.zero_kronecker, Matrix.zero_mul, Matrix.trace_zero]
  have h4 : (b ⊗ₖ a * swap n * (x ⊗ₖ f)).trace = 0 := by
    have h5 : swap n * (x ⊗ₖ f) = (f ⊗ₖ x) * swap n := by
      rw [← swap_kronecker x f, Matrix.mul_assoc _ (swap n), swap_mul_swap, Matrix.mul_one]
    rw [Matrix.mul_assoc, h5, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h2,
      Matrix.kronecker_zero, Matrix.zero_mul, Matrix.trace_zero]
  rw [odd, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, h3, h4, sub_self]

/-- **Seen in other matrices, half the trade keeps the zeros,** if the change of the matrices
takes the density matrices to the density matrices, forth and back. -/
theorem keeps_seen {L : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ}
    (forth : ∀ r, Density r → ∃ r', Density r' ∧ ∀ A, (r' * L A).trace = (r * A).trace)
    (back : ∀ r', Density r' → ∃ r, Density r ∧ ∀ A, (r' * L A).trace = (r * A).trace) :
    Keeps (seen L) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (seen L).comp (seen L) =
        (LinearMap.mulRight ℂ (swap n)).comp (LinearMap.mulLeft ℂ (swap n)) := by
      refine ext_products fun a b => ?_
      change seen L (seen L (a ⊗ₖ b)) = swap n * (a ⊗ₖ b) * swap n
      have h1 : (halfSwap n)ᴴ * (halfSwap n)ᴴ = swap n := by
        rw [← Matrix.conjTranspose_mul, halfSwap_mul_halfSwap, swap_conj]
      rw [seen_apply, seen_apply, both_symm, swap_kronecker]
      have h2 : (halfSwap n)ᴴ * ((halfSwap n)ᴴ * both L.toLinearMap (a ⊗ₖ b) * halfSwap n) *
          halfSwap n = swap n * both L.toLinearMap (a ⊗ₖ b) * swap n := by
        calc _ = ((halfSwap n)ᴴ * (halfSwap n)ᴴ) * both L.toLinearMap (a ⊗ₖ b) *
              (halfSwap n * halfSwap n) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, halfSwap_mul_halfSwap]
      rw [h2, both_kronecker, swap_kronecker, both_kronecker]
      simp
    exact fun R => LinearMap.congr_fun h R
  · intro a b
    have h1 : (halfSwap n)ᴴ * (L a ⊗ₖ L b + L b ⊗ₖ L a) * halfSwap n =
        L a ⊗ₖ L b + L b ⊗ₖ L a := by
      have h2 : swap n * (L a ⊗ₖ L b + L b ⊗ₖ L a) * swap n = L a ⊗ₖ L b + L b ⊗ₖ L a := by
        rw [Matrix.mul_add, Matrix.add_mul, swap_kronecker, swap_kronecker, add_comm]
      have h3 : swap n * (L a ⊗ₖ L b + L b ⊗ₖ L a) = (L a ⊗ₖ L b + L b ⊗ₖ L a) * swap n := by
        have h4 := congrArg (· * swap n) h2
        simpa only [Matrix.mul_assoc, swap_mul_swap, Matrix.mul_one] using h4
      rw [halfSwap_turn_back, h2, h3, sub_self, smul_zero, sub_zero]
      module
    rw [seen_apply, map_add, both_kronecker, both_kronecker]
    change both L.symm.toLinearMap ((halfSwap n)ᴴ * (L a ⊗ₖ L b + L b ⊗ₖ L a) * halfSwap n) = _
    rw [h1, map_add, both_kronecker, both_kronecker]
    simp
  · intro ψ η hη y f
    -- what the change does to the traces
    have move : ∀ {x f x' f' : Matrix n n ℂ}, (∀ A, (x' * L A).trace = (x * A).trace) →
        (∀ A, (f' * L A).trace = (f * A).trace) → ∀ K : Matrix (n × n) (n × n) ℂ,
        (both L.symm.toLinearMap K * (x ⊗ₖ f)).trace = (K * (x' ⊗ₖ f')).trace := by
      intro x f x' f' hx hf K
      let l : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] ℂ := ((Matrix.traceLinearMap (n × n) ℂ ℂ).comp
        (LinearMap.mulRight ℂ (x ⊗ₖ f))).comp (both L.symm.toLinearMap)
      let r : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (n × n) ℂ ℂ).comp
        (LinearMap.mulRight ℂ (x' ⊗ₖ f'))
      have h : l = r := by
        refine ext_products fun a b => ?_
        change (both L.symm.toLinearMap (a ⊗ₖ b) * (x ⊗ₖ f)).trace = ((a ⊗ₖ b) * (x' ⊗ₖ f')).trace
        have h1 : ∀ {z z' : Matrix n n ℂ}, (∀ A, (z' * L A).trace = (z * A).trace) →
            ∀ a, (L.symm a * z).trace = (a * z').trace := by
          intro z z' hz a
          rw [Matrix.trace_mul_comm, ← hz, L.apply_symm_apply, Matrix.trace_mul_comm]
        rw [both_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.trace_kronecker, Matrix.trace_kronecker]
        change (L.symm a * x).trace * (L.symm b * f).trace = _
        rw [h1 hx, h1 hf]
      exact LinearMap.congr_fun h K
    have hpos : ∀ A : Matrix n n ℂ, A.PosSemidef → (L A).PosSemidef := by
      refine fun A hA => posSemidef_of_traces fun r' hr' => ?_
      obtain ⟨r, hr, h1⟩ := back r' hr'
      rw [h1]
      exact trace_mul_nonneg hr.not_below hA
    -- for two density matrices
    have main : ∀ x f, Density x → Density f → (x * dy ψ ψ).trace = 0 →
        (seen L (odd (dy ψ ψ) y) * (x ⊗ₖ f)).trace = 0 := by
      intro x f hx hf h0
      obtain ⟨x', hx', h1⟩ := forth x hx
      obtain ⟨f', hf', h2⟩ := forth f hf
      have hψ : (L (dy ψ ψ)).PosSemidef := hpos _ (posSemidef_vecMulVec_self_star ψ)
      have h3 : x' * L (dy ψ ψ) = 0 :=
        mul_eq_zero_of_trace hx'.not_below hψ (by rw [h1, h0])
      have h4 : L (dy ψ ψ) * x' = 0 := by
        have h5 := congrArg Matrix.conjTranspose h3
        rwa [Matrix.conjTranspose_mul, hx'.not_below.isHermitian.eq, hψ.isHermitian.eq,
          Matrix.conjTranspose_zero] at h5
      rw [seen_apply, move h1 h2, both_odd, halfSwap_back_odd, Matrix.smul_mul, Matrix.trace_smul]
      change -Complex.I • (odd (L (dy ψ ψ)) (L y) * swap n * (x' ⊗ₖ f')).trace = 0
      rw [trace_odd_swap h3 h4, smul_zero]
    have hψη : (dy η η * dy ψ ψ).trace = 0 := by rw [trace_dy_mul, hη, zero_mul]
    have hP : (dy η η).PosSemidef := posSemidef_vecMulVec_self_star η
    by_cases h0 : (dy η η).trace = 0
    · rw [hP.trace_eq_zero_iff.mp h0, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.trace_zero]
    · have : Nonempty n := by
        by_contra hn
        rw [not_nonempty_iff] at hn
        exact h0 (by simp [Matrix.trace])
      have h1 := density_of hP h0
      have h2 : dy η η = (dy η η).trace • ((dy η η).trace⁻¹ • dy η η) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      let l : Matrix n n ℂ →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (n × n) ℂ ℂ).comp
        ((LinearMap.mulLeft ℂ (seen L (odd (dy ψ ψ) y))).comp
          (Matrix.kroneckerBilinear (R := ℂ) ((dy η η).trace⁻¹ • dy η η)))
      have h3 : l = 0 := by
        refine LinearMap.ext_on span_density fun f hf => ?_
        refine main _ f h1 hf ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, hψη, smul_zero]
      have h4 : (seen L (odd (dy ψ ψ) y) * (((dy η η).trace⁻¹ • dy η η) ⊗ₖ f)).trace = 0 :=
        LinearMap.congr_fun h3 f
      rw [h2, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, h4, smul_zero]

end Seen

/-! ## From one full list to another -/

section Change

variable {Q : Type*} {N : ℕ} {E E' : Q → Matrix (Fin N) (Fin N) ℂ}

/-- The linear map that takes the matrices of one full list to those of another. -/
noncomputable def passage (hE : FullList E) (hE' : FullList E') :
    Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  (Module.Basis.mk hE.apart hE.enough).equiv (Module.Basis.mk hE'.apart hE'.enough)
    (Equiv.refl _)

theorem passage_withOne (hE : FullList E) (hE' : FullList E') (i : Option Q) :
    passage hE hE' (withOne E i) = withOne E' i := by
  have h := Module.Basis.equiv_apply (b := Module.Basis.mk hE.apart hE.enough) i
    (Module.Basis.mk hE'.apart hE'.enough) (Equiv.refl _)
  rwa [Module.Basis.mk_apply, Equiv.refl_apply, Module.Basis.mk_apply] at h

theorem passage_answer (hE : FullList E) (hE' : FullList E') (q : Q) (a : Bool) :
    passage hE hE' (answer E q a) = answer E' q a := by
  have h1 : passage hE hE' 1 = 1 := passage_withOne hE hE' none
  have h2 : passage hE hE' (E q) = E' q := passage_withOne hE hE' (some q)
  cases a
  · simp only [answer, map_sub, h1, h2]
  · exact h2

/-- Two density matrices that give the same way, each with its own list, give the same traces. -/
theorem same_traces (hE : FullList E) (hE' : FullList E') {r r' : Matrix (Fin N) (Fin N) ℂ}
    (hr : Density r) (hr' : Density r') (h : chances E' r' = chances E r)
    (A : Matrix (Fin N) (Fin N) ℂ) : (r' * passage hE hE' A).trace = (r * A).trace := by
  have h1 : ((Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ r')).comp
      (passage hE hE').toLinearMap =
        (Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ r) := by
    refine (Module.Basis.mk hE.apart hE.enough).ext fun i => ?_
    rw [Module.Basis.mk_apply]
    change (r' * passage hE hE' (withOne E i)).trace = (r * withOne E i).trace
    rw [passage_withOne]
    cases i with
    | none => simp only [withOne, Matrix.mul_one, hr.trace_one, hr'.trace_one]
    | some q =>
      have h2 : (r' * E' q).trace.re = (r * E q).trace.re := congrFun (congrFun h q) true
      have h3 : (E q).IsHermitian := (hE.not_below q true).isHermitian
      have h4 : (E' q).IsHermitian := (hE'.not_below q true).isHermitian
      simp only [withOne]
      rw [← ofReal_trace_mul hr.not_below.isHermitian h3,
        ← ofReal_trace_mul hr'.not_below.isHermitian h4]
      exact congrArg _ h2
  exact LinearMap.congr_fun h1 A

/-- The matrices of the answers span all matrices, if there is a question. -/
theorem span_answers [Nonempty Q] (hE : FullList E) :
    Submodule.span ℂ (Set.range fun x : Q × Bool => answer E x.1 x.2) = ⊤ := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have h : ∀ x : Q × Bool, answer E x.1 x.2 ∈
      Submodule.span ℂ (Set.range fun x : Q × Bool => answer E x.1 x.2) :=
    fun x => Submodule.subset_span ⟨x, rfl⟩
  rw [eq_top_iff]
  refine le_trans hE.enough (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  cases i with
  | none =>
    change (1 : Matrix (Fin N) (Fin N) ℂ) ∈ _
    rw [← answer_sum E q]
    exact Submodule.add_mem _ (h (q, true)) (h (q, false))
  | some q => exact h (q, true)

/-- Two matrices of pairs that give the same table, each with its own list, give the same traces. -/
theorem same_traces_of_pairs [Nonempty Q] (hE : FullList E) (hE' : FullList E')
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ} (hR : R.IsHermitian) (hR' : R'.IsHermitian)
    (h : table E' R' = table E R) (K : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    (R' * both (passage hE hE').toLinearMap K).trace = (R * K).trace := by
  let l : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ →ₗ[ℂ] ℂ :=
    ((Matrix.traceLinearMap (Fin N × Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ R')).comp
      (both (passage hE hE').toLinearMap)
  let m : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin N × Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ R)
  let B : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ]
      Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := Matrix.kroneckerBilinear (R := ℂ)
  have h1 : B.compr₂ l = B.compr₂ m := by
    refine LinearMap.ext_on (span_answers hE) ?_
    rintro _ ⟨⟨p, a⟩, rfl⟩
    refine LinearMap.ext_on (span_answers hE) ?_
    rintro _ ⟨⟨q, b⟩, rfl⟩
    change (R' * both (passage hE hE').toLinearMap (answer E p a ⊗ₖ answer E q b)).trace =
      (R * (answer E p a ⊗ₖ answer E q b)).trace
    rw [both_kronecker]
    change (R' * (passage hE hE' (answer E p a) ⊗ₖ passage hE hE' (answer E q b))).trace = _
    rw [passage_answer, passage_answer,
      ← ofReal_trace_mul hR ((hE.not_below p a).kronecker (hE.not_below q b)).isHermitian,
      ← ofReal_trace_mul hR' ((hE'.not_below p a).kronecker (hE'.not_below q b)).isHermitian]
    exact congrArg _ (congrFun (congrFun (congrFun (congrFun h p) a) q) b)
  have h2 : l = m := ext_products fun a b => LinearMap.congr_fun (LinearMap.congr_fun h1 a) b
  exact LinearMap.congr_fun h2 K

end Change

end JustWorld

open JustWorld
open Matrix Levels
open scoped Kronecker ComplexOrder

/-- **The words tell the step.** Let the things of two worlds with the same questions be quantum
things, half traded, with `N` levels in the one and `N'` in the other, and let one thing be able
to be in the same ways in both, the rim counted in. Then the numbers of levels are the same. And
the second step does the same as the first to each way of two that is in both worlds, or it does
to each of these what the first one undone does (that is, the first step and then the trade).
(Neither the joint nor any demand is needed here.) -/
theorem the_words_tell_the_step {Q : Type*} {W W' : World Q} {N N' : ℕ}
    (h : QuantumThingsHalfTraded N W) (h' : QuantumThingsHalfTraded N' W')
    (hone : closure W'.one = closure W.one) :
    N' = N ∧ ((∀ s ∈ W.two, s ∈ W'.two → W'.step s = W.step s) ∨
      ∀ s ∈ W.two, s ∈ W'.two → W'.step s = trade (W.step s)) := by
  obtain ⟨E, hE, hEone, hs⟩ := h
  obtain ⟨E', hE', hEone', hs'⟩ := h'
  have : Finite (Option Q) := Module.Finite.finite_basis (Module.Basis.mk hE.apart hE.enough)
  have : Finite Q := Finite.of_injective _ (Option.some_injective Q)
  have := Fintype.ofFinite Q
  have hN : N' = N := by
    have h1 := hE.card_add_one
    have h2 := hE'.card_add_one
    rw [h1, Fintype.card_fin, Fintype.card_fin] at h2
    exact (Nat.pow_left_injective (n := 2) (by norm_num) h2).symm
  subst hN
  refine ⟨rfl, ?_⟩
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact Or.inl fun s _ _ => funext fun p => (hQ.false p).elim
  have hways : quantumWays E' = quantumWays E := by rw [← hEone, ← hEone', hone]
  have hkeep : Keeps (seen (passage hE hE')) := by
    refine keeps_seen (fun r hr => ?_) fun r' hr' => ?_
    · obtain ⟨r', hr', h1⟩ : chances E r ∈ quantumWays E' := by
        rw [hways]
        exact ⟨r, hr, rfl⟩
      exact ⟨r', hr', same_traces hE hE' hr hr' h1⟩
    · obtain ⟨r, hr, h1⟩ : chances E' r' ∈ quantumWays E := by
        rw [← hways]
        exact ⟨r', hr', rfl⟩
      exact ⟨r, hr, same_traces hE hE' hr hr' h1.symm⟩
  -- the second step, seen in the first matrices
  have key : ∀ s ∈ W.two, s ∈ W'.two → ∃ R, table E R = s ∧
      table E (halfSwap (Fin N') * R * (halfSwap (Fin N'))ᴴ) = W.step s ∧ ∀ p a q b,
        W'.step s p a q b =
          (R * seen (passage hE hE') (answer E p a ⊗ₖ answer E q b)).trace.re := by
    intro s h1 h2
    obtain ⟨R, hR1, hR2, hR3⟩ := hs s h1
    obtain ⟨R', hR1', hR2', hR3'⟩ := hs' s h2
    refine ⟨R, hR2, hR3, fun p a q b => ?_⟩
    rw [← same_traces_of_pairs hE hE' hR1 hR1' (hR2'.trans hR2.symm), seen_apply, both_symm,
      both_kronecker, ← hR3']
    change _ = (R' * ((halfSwap (Fin N'))ᴴ * (passage hE hE' (answer E p a) ⊗ₖ
      passage hE hE' (answer E q b)) * halfSwap (Fin N'))).trace.re
    rw [passage_answer, passage_answer]
    simp only [table]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rcases hkeep.one_or_other with h1 | h1
  · right
    intro s h2 h3
    obtain ⟨R, -, h4, h5⟩ := key s h2 h3
    rw [← h4, ← table_swap]
    funext p a q b
    rw [h5, h1]
    have h6 : swap (Fin N') * (halfSwap (Fin N') * R * (halfSwap (Fin N'))ᴴ) * swap (Fin N') =
        (halfSwap (Fin N'))ᴴ * R * halfSwap (Fin N') := by
      calc _ = (swap (Fin N') * halfSwap (Fin N')) * R *
            ((halfSwap (Fin N'))ᴴ * swap (Fin N')) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [swap_mul_halfSwap, halfSwap_conj_mul_swap]
    rw [h6]
    simp only [table]
    congr 1
    rw [Matrix.mul_assoc (halfSwap (Fin N')) _ (halfSwap (Fin N'))ᴴ, ← Matrix.mul_assoc R,
      ← Matrix.mul_assoc (R * _), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  · left
    intro s h2 h3
    obtain ⟨R, -, h4, h5⟩ := key s h2 h3
    rw [← h4]
    funext p a q b
    rw [h5, h1]
    simp only [table]
    congr 1
    rw [Matrix.mul_assoc (halfSwap (Fin N'))ᴴ _ (halfSwap (Fin N')), ← Matrix.mul_assoc R,
      ← Matrix.mul_assoc (R * _), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]

/-- **The ways of one thing tell the step, given the joint.** Let the joint (`CoreOfSheets`) hold.
Let two worlds with the same finite list of questions, not empty, both meet all demands but the
last, and let one thing be able to be in the same ways in both. Then the second step does the same
as the first to each way of two that is in both worlds, or it does to each of these what the first
one undone does (that is, the first step and then the trade). -/
theorem quantum_ways_of_one_tell_the_step (core : CoreOfSheets) {Q : Type} [Finite Q] [Nonempty Q]
    {W W' : World Q} (h : ∀ i, i ≠ 8 → Demand W i) (h' : ∀ i, i ≠ 8 → Demand W' i)
    (hone : W'.one = W.one) :
    (∀ s ∈ W.two, s ∈ W'.two → W'.step s = W.step s) ∨
      ∀ s ∈ W.two, s ∈ W'.two → W'.step s = trade (W.step s) := by
  have := Fintype.ofFinite Q
  obtain ⟨N, -, -, h1⟩ := just_the_quantum_things core Q W h
  obtain ⟨N', -, -, h2⟩ := just_the_quantum_things core Q W' h'
  exact (the_words_tell_the_step h1 h2 (by rw [hone])).2

/-- Whether a step meets the demands hangs only on what it does to the ways in which the two can
be. -/
theorem JustWorld.only_on_two {Q : Type*} {W : World Q} (h : ∀ i, i ≠ 8 → Demand W i)
    {step' : Both Q → Both Q} (hs : ∀ s ∈ W.two, step' s = W.step s) :
    ∀ i, i ≠ 8 → Demand ⟨W.one, W.two, step'⟩ i := by
  have h1 := h 1 (by decide)
  have h3 := h 3 (by decide)
  have h5 := h 5 (by decide)
  intro i hi
  match i with
  | 0 => exact h 0 hi
  | 1 =>
    refine ⟨h1.1, fun s h6 t h7 c hc hc' => ?_⟩
    obtain ⟨h8, h9⟩ := h1.2 s h6 t h7 c hc hc'
    refine ⟨h8, ?_⟩
    change step' (toss c s t) = toss c (step' s) (step' t)
    rw [hs _ h8, hs _ h6, hs _ h7, h9]
  | 2 => exact h 2 hi
  | 3 => exact h3
  | 4 => exact h 4 hi
  | 5 =>
    intro s h6
    change step' s ∈ W.two
    rw [hs s h6]
    exact h5 s h6
  | 6 =>
    intro s h6
    change step' (step' s) = trade s
    rw [hs s h6, hs _ (h5 s h6)]
    exact h 6 hi s h6
  | 7 =>
    intro x hx
    change step' (onTheirOwn x x) = onTheirOwn x x
    rw [hs _ (h3 x hx x hx)]
    exact h 7 hi x hx
  | 8 => exact absurd rfl hi

/-- **A step, the same step undone, and no third, given the joint.** Let the joint
(`CoreOfSheets`) hold, and let a world with a finite list of questions, not empty, meet all
demands but the last. Keep its ways of one thing and its ways of two things. Then another step
meets all demands but the last with them exactly when it does to each way of two what the step
does, or does to each way of two what the step undone does (that is, the step and then the trade).
-/
theorem quantum_no_third_step (core : CoreOfSheets) {Q : Type} [Finite Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, i ≠ 8 → Demand W i) (step' : Both Q → Both Q) :
    (∀ i, i ≠ 8 → Demand ⟨W.one, W.two, step'⟩ i) ↔
      (∀ s ∈ W.two, step' s = W.step s) ∨ ∀ s ∈ W.two, step' s = trade (W.step s) := by
  constructor
  · intro h'
    rcases quantum_ways_of_one_tell_the_step core h h' rfl with h1 | h1
    · exact Or.inl fun s hs => h1 s hs hs
    · exact Or.inr fun s hs => h1 s hs hs
  · rintro (h1 | h1)
    · exact JustWorld.only_on_two h h1
    · have h2 : ∀ i, i ≠ 8 → Demand (undone W) i := fun i hi =>
        undone_meets W (h 5 (by decide)) (h 6 (by decide)) i (h i hi)
      exact JustWorld.only_on_two h2 h1

end HalfATrade
