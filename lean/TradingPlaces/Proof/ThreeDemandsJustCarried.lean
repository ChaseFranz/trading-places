import TradingPlaces.Proof.ThreeDemandsJust

/-!
# Three demands: two lists of matrices for the same things (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is the first of the files on the question *can anything else be let in?* Let two lists of
matrices be given for the same questions, `E` for quantum things with `N` levels and `E'` for
quantum things with `N'` levels. Let each way of a thing with `N` levels, read with `E`, be a way of
a thing with `N'` levels, read with `E'`.

What is proved here, in plain words:

* `exists_carried`: then a linear map `Φ` carries each matrix over, so that it gives the same
  chances as before, and it takes density matrices to density matrices.
* `carried_bracket`: if moreover one and the same step is half the trade with both lists, then `Φ`
  goes along with `a * b - b * a`. (This is where the step comes in. It also rules out the mirror
  image.)

The way: half the trade of two that are each on their own leaves for the one a half of each of the
two, and `(i / 2) (a * b - b * a)` besides.
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N N' : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
  {E' : Q → Matrix (Fin N') (Fin N') ℂ}

namespace Three

/-- **Carried over.** `Φ` takes density matrices to density matrices, and what it makes of a matrix
gives with the list `E'` the same as the matrix gave with the list `E`. -/
structure Carried (E : Q → Matrix (Fin N) (Fin N) ℂ) (E' : Q → Matrix (Fin N') (Fin N') ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N') (Fin N') ℂ) : Prop where
  density : ∀ r, Density r → Density (Φ r)
  same : ∀ a q b, (Φ a * answer E' q b).trace = (a * answer E q b).trace

/-- Two density matrices with the same chances give the same complex traces with each answer. -/
theorem same_traces (hE : NotBelow E) (hE' : NotBelow E') {r : Matrix (Fin N) (Fin N) ℂ}
    {r' : Matrix (Fin N') (Fin N') ℂ} (hr : Density r) (hr' : Density r')
    (h : chances E' r' = chances E r) (q : Q) (b : Bool) :
    (r' * answer E' q b).trace = (r * answer E q b).trace := by
  have h1 : (r' * answer E' q b).trace.re = (r * answer E q b).trace.re :=
    congrFun (congrFun h q) b
  rw [← ofReal_trace_mul hr'.not_below.isHermitian (hE' q b).isHermitian, h1,
    ofReal_trace_mul hr.not_below.isHermitian (hE q b).isHermitian]

/-- **There is a map that carries all matrices over.** Conditions: no matrix of an answer of `E` is
below nought, `E'` tells all, there is a level at least, and each way of a quantum thing with the
list `E` is one with the list `E'`. -/
theorem exists_carried (hE : NotBelow E) (hE' : TellsAll E') (hN : 1 ≤ N)
    (h : quantumWays E ⊆ quantumWays E') :
    ∃ Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N') (Fin N') ℂ, Carried E E' Φ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- there is a density matrix, so there is a level of the other kind, too
  have hN' : 1 ≤ N' := by
    have h1 : Density ((1 : Matrix (Fin N) (Fin N) ℂ).trace⁻¹ • 1) :=
      density_of Matrix.PosSemidef.one (by simp; omega)
    obtain ⟨r', hr', -⟩ := h ⟨_, h1, rfl⟩
    by_contra h2
    have h3 : N' = 0 := by omega
    subst h3
    have h4 := hr'.trace_one
    simp [Matrix.trace] at h4
  obtain ⟨S, hS⟩ := exists_full_part hE' hN'
  let B := Module.Basis.mk hS.apart hS.enough
  have hB : ∀ o, B o = withOne (fun q : S => E' q) o := fun o => by simp [B]
  let Ψ : Matrix (Fin N') (Fin N') ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    B.constr ℂ (withOne fun q : S => E q)
  have hΨ : ∀ o, Ψ (withOne (fun q : S => E' q) o) = withOne (fun q : S => E q) o := fun o => by
    rw [← hB, Module.Basis.constr_basis]
  let Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N') (Fin N') ℂ :=
    { toFun := fun a => Matrix.of fun i j => (a * Ψ (Matrix.single j i 1)).trace
      map_add' := fun a b => by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c a => by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.trace_smul,
          RingHom.id_apply] }
  have hΦ : ∀ a X, (Φ a * X).trace = (a * Ψ X).trace := by
    intro a X
    let f : Matrix (Fin N') (Fin N') ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap (Fin N') ℂ ℂ).comp (LinearMap.mulLeft ℂ (Φ a))
    let g : Matrix (Fin N') (Fin N') ℂ →ₗ[ℂ] ℂ :=
      ((Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ a)).comp Ψ
    have h1 : f = g := by
      refine (Matrix.stdBasis ℂ (Fin N') (Fin N')).ext fun ij => ?_
      obtain ⟨j, i⟩ := ij
      rw [Matrix.stdBasis_eq_single]
      change (Φ a * Matrix.single j i 1).trace = (a * Ψ (Matrix.single j i 1)).trace
      rw [Matrix.trace_mul_single]
      simp [Φ]
    exact LinearMap.congr_fun h1 X
  -- a density matrix goes over to the density matrix with the same chances
  have hd : ∀ r, Density r → ∃ r', Density r' ∧ chances E' r' = chances E r ∧ Φ r = r' := by
    intro r hr
    obtain ⟨r', hr', h1⟩ := h ⟨r, hr, rfl⟩
    refine ⟨r', hr', h1, eq_of_trace_mul fun X => ?_⟩
    rw [hΦ]
    let f : Matrix (Fin N') (Fin N') ℂ →ₗ[ℂ] ℂ :=
      ((Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ r)).comp Ψ
    let g : Matrix (Fin N') (Fin N') ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap (Fin N') ℂ ℂ).comp (LinearMap.mulLeft ℂ r')
    have h2 : f = g := by
      refine B.ext fun o => ?_
      change (r * Ψ (B o)).trace = (r' * B o).trace
      rw [hB, hΨ]
      cases o with
      | none =>
        simp only [withOne]
        rw [Matrix.mul_one, Matrix.mul_one, hr.trace_one, hr'.trace_one]
      | some q => exact (same_traces hE hE'.not_below hr hr' h1 q true).symm
    exact LinearMap.congr_fun h2 X
  refine ⟨Φ, fun r hr => ?_, fun a q b => ?_⟩
  · obtain ⟨r', hr', -, h1⟩ := hd r hr
    rw [h1]
    exact hr'
  · let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ := ((Matrix.traceLinearMap (Fin N') ℂ ℂ).comp
      (LinearMap.mulRight ℂ (answer E' q b))).comp Φ
    let g : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulRight ℂ (answer E q b))
    have h1 : f = g := by
      refine LinearMap.ext_on span_density fun r hr => ?_
      change (Φ r * answer E' q b).trace = (r * answer E q b).trace
      obtain ⟨r', hr', h2, h3⟩ := hd r hr
      rw [h3]
      exact same_traces hE hE'.not_below hr hr' h2 q b
    exact LinearMap.congr_fun h1 a

/-! ## What half the trade leaves for the one -/

section Turn

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem trace_mul_swap (X Y : Matrix m m ℂ) : ((X ⊗ₖ Y) * swap m).trace = (X * Y).trace := by
  rw [Levels.mul_swap]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, id, Prod.swap_prod_mk]

/-- **What half the trade leaves for the one.** Two were each on their own with the matrices `a` and
`b`. The trace with `A` for the one, and with nothing asked of the other. -/
theorem turn_left (a b A : Matrix m m ℂ) :
    (halfSwap m * (a ⊗ₖ b) * (halfSwap m)ᴴ * (A ⊗ₖ (1 : Matrix m m ℂ))).trace =
      (1 / 2 : ℂ) * ((a * A).trace * b.trace + (b * A).trace * a.trace) +
        Complex.I / 2 * ((a * b - b * a) * A).trace := by
  have h1 : ((a ⊗ₖ b) * swap m * (A ⊗ₖ (1 : Matrix m m ℂ))).trace = (a * b * A).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      trace_mul_swap, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : (swap m * (a ⊗ₖ b) * (A ⊗ₖ (1 : Matrix m m ℂ))).trace = (b * a * A).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      trace_mul_swap, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [halfSwap_turn, swap_kronecker]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, h1, h2]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Matrix.trace_kronecker, Matrix.mul_one, Matrix.mul_one]

end Turn

/-! ## The map goes along with the bracket -/

section Bracket

variable {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N') (Fin N') ℂ}

/-- The map keeps the trace. -/
theorem Carried.trace (hΦ : Carried E E' Φ) (hN : 1 ≤ N) (a : Matrix (Fin N) (Fin N) ℂ) :
    (Φ a).trace = a.trace := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h : (Matrix.traceLinearMap (Fin N') ℂ ℂ).comp Φ = Matrix.traceLinearMap (Fin N) ℂ ℂ := by
    refine LinearMap.ext_on span_density fun r hr => ?_
    change (Φ r).trace = r.trace
    rw [(hΦ.density r hr).trace_one, hr.trace_one]
  exact LinearMap.congr_fun h a

/-- The map goes along with turning a matrix over its diagonal and taking the conjugate. -/
theorem Carried.star (hΦ : Carried E E' Φ) (hN : 1 ≤ N) (a : Matrix (Fin N) (Fin N) ℂ) :
    Φ aᴴ = (Φ a)ᴴ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N') (Fin N') ℂ :=
    { toFun := fun a => (Φ aᴴ)ᴴ
      map_add' := fun a b => by
        rw [Matrix.conjTranspose_add, map_add, Matrix.conjTranspose_add]
      map_smul' := fun c a => by
        rw [Matrix.conjTranspose_smul, map_smul, Matrix.conjTranspose_smul, star_star,
          RingHom.id_apply] }
  have h : f = Φ := by
    refine LinearMap.ext_on span_density fun r hr => ?_
    change (Φ rᴴ)ᴴ = Φ r
    rw [hr.not_below.isHermitian.eq, (hΦ.density r hr).not_below.isHermitian.eq]
  have h1 := LinearMap.congr_fun h a
  rw [← h1]
  exact (Matrix.conjTranspose_conjTranspose _).symm

/-- The table of two density matrices side by side is carried over. -/
theorem Carried.table (hΦ : Carried E E' Φ) (a b : Matrix (Fin N) (Fin N) ℂ) :
    table E' (Φ a ⊗ₖ Φ b) = table E (a ⊗ₖ b) := by
  funext p c q d
  simp only [Levels.table]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Matrix.trace_kronecker, hΦ.same, hΦ.same]

/-- For two density matrices the map goes along with the bracket. -/
theorem carried_bracket_density (hE : NotBelow E) (hE' : TellsAll E') (hN : 1 ≤ N)
    (hΦ : Carried E E' Φ) {T : Both Q →ₗ[ℝ] Both Q} (hT : StepIsHalfTheTrade E T)
    (hT' : StepIsHalfTheTrade E' T) {a b : Matrix (Fin N) (Fin N) ℂ} (ha : Density a)
    (hb : Density b) : Φ (a * b - b * a) = Φ a * Φ b - Φ b * Φ a := by
  have ha' := hΦ.density a ha
  have hb' := hΦ.density b hb
  have hq : ∀ q, (Φ (a * b - b * a) * E' q).trace = ((Φ a * Φ b - Φ b * Φ a) * E' q).trace := by
    intro q
    have h1 : table E (halfSwap (Fin N) * (a ⊗ₖ b) * (halfSwap (Fin N))ᴴ) =
        table E' (halfSwap (Fin N') * (Φ a ⊗ₖ Φ b) * (halfSwap (Fin N'))ᴴ) := by
      rw [← hT _ (ha.kronecker hb).not_below.isHermitian,
        ← hT' _ (ha'.kronecker hb').not_below.isHermitian, hΦ.table]
    have h2 := table_one E (halfSwap (Fin N) * (a ⊗ₖ b) * (halfSwap (Fin N))ᴴ) q true q
    have h3 := table_one E' (halfSwap (Fin N') * (Φ a ⊗ₖ Φ b) * (halfSwap (Fin N'))ᴴ) q true q
    rw [h1, h3, turn_left, turn_left, hΦ.same, hΦ.same, ha.trace_one, hb.trace_one, ha'.trace_one,
      hb'.trace_one, Complex.add_re, Complex.add_re, add_right_inj] at h2
    have h4 : ∀ {n : ℕ} {x y F : Matrix (Fin n) (Fin n) ℂ}, x.IsHermitian → y.IsHermitian →
        F.IsHermitian → ((x * y - y * x) * F).trace =
          -(2 * Complex.I) * ((Complex.I / 2 * ((x * y - y * x) * F).trace).re : ℂ) := by
      intro n x y F hx hy hF
      have h5 : (Complex.I • (x * y - y * x)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hx.eq, hy.eq, Complex.star_def,
          Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
      have h6 := ofReal_trace_mul h5 hF
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h6
      have h7 : (Complex.I / 2 * ((x * y - y * x) * F).trace).re =
          (Complex.I * ((x * y - y * x) * F).trace).re / 2 := by
        rw [div_mul_eq_mul_div, ← Complex.ofReal_ofNat, Complex.div_ofReal_re]
      rw [h7]
      push_cast
      rw [h6]
      linear_combination ((x * y - y * x) * F).trace * Complex.I_mul_I
    have e1 := h4 ha.not_below.isHermitian hb.not_below.isHermitian (hE q true).isHermitian
    have e2 := h4 ha'.not_below.isHermitian hb'.not_below.isHermitian
      (hE'.not_below q true).isHermitian
    have e3 := hΦ.same (a * b - b * a) q true
    rw [e1, ← h2, ← e2] at e3
    exact e3
  refine sub_eq_zero.mp (eq_of_trace_mul (B := 0) fun X => ?_)
  let f : Matrix (Fin N') (Fin N') ℂ →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Fin N') ℂ ℂ).comp
    (LinearMap.mulLeft ℂ (Φ (a * b - b * a) - (Φ a * Φ b - Φ b * Φ a)))
  have h1 : f = 0 := by
    refine LinearMap.ext_on (top_le_iff.mp hE'.enough) ?_
    rintro _ ⟨_ | q, rfl⟩
    · change ((Φ (a * b - b * a) - (Φ a * Φ b - Φ b * Φ a)) * 1).trace = 0
      rw [Matrix.mul_one, Matrix.trace_sub, hΦ.trace hN, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm a, Matrix.trace_mul_comm (Φ a), sub_self, sub_self, sub_self]
    · change ((Φ (a * b - b * a) - (Φ a * Φ b - Φ b * Φ a)) * E' q).trace = 0
      rw [Matrix.sub_mul, Matrix.trace_sub, hq, sub_self]
  have h2 := LinearMap.congr_fun h1 X
  rw [Matrix.zero_mul, Matrix.trace_zero]
  exact h2

/-- **The map goes along with the bracket.** Conditions: no matrix of an answer of `E` is below
nought, `E'` tells all, there is a level at least, `Φ` carries the matrices over, and one and the
same step is half the trade with both lists. Then `Φ (a * b - b * a)` is `Φ a * Φ b - Φ b * Φ a` for
any two matrices. -/
theorem carried_bracket (hE : NotBelow E) (hE' : TellsAll E') (hN : 1 ≤ N) (hΦ : Carried E E' Φ)
    {T : Both Q →ₗ[ℝ] Both Q} (hT : StepIsHalfTheTrade E T) (hT' : StepIsHalfTheTrade E' T)
    (a b : Matrix (Fin N) (Fin N) ℂ) : Φ (a * b - b * a) = Φ a * Φ b - Φ b * Φ a := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 : ∀ (b : Matrix (Fin N) (Fin N) ℂ), Density b → ∀ a, Φ (a * b - b * a) =
      Φ a * Φ b - Φ b * Φ a := by
    intro b hb a
    have h2 : Φ.comp (LinearMap.mulRight ℂ b - LinearMap.mulLeft ℂ b) =
        (LinearMap.mulRight ℂ (Φ b) - LinearMap.mulLeft ℂ (Φ b)).comp Φ :=
      LinearMap.ext_on span_density fun r hr =>
        carried_bracket_density hE hE' hN hΦ hT hT' hr hb
    exact LinearMap.congr_fun h2 a
  have h2 : Φ.comp (LinearMap.mulLeft ℂ a - LinearMap.mulRight ℂ a) =
      (LinearMap.mulLeft ℂ (Φ a) - LinearMap.mulRight ℂ (Φ a)).comp Φ :=
    LinearMap.ext_on span_density fun r hr => h1 r hr a
  exact LinearMap.congr_fun h2 b

end Bracket
end Three

end HalfATrade
