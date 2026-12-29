import TradingPlaces.Proof.AnyNumberAlgebraRows
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Any number of things, the exact algebra: the whole rim, and the rules (part 4)

*What is proved here.* `rim_from_corner`: if one corner is there in every size and all row
operations lead from ways to ways, then every way on the rim is there. `rim_from_some`: if sizes and
limits are counted in, too, one matrix with a number above nought somewhere on its diagonal is
enough. `Moves.otherSide`: what can be done to the ways can be done to the rules, that is, to all
matrices `P` such that the trace of `P R` is not below nought for each way `R`; and the rules are
always closed under sums, sizes and limits. `answers_rule`: if one and the same answer `A` can be
heard at the last place again and again, then `A` at each place is a rule.

*The way.* A vector with the entry `v p` other than nought is a multiple of `(1 + X) e_p`, and `1 +
X` adds multiples of the row `p` to the other rows. `1 + z E` for great `z`, made smaller, comes
near `E` itself; `E` with the single entry in the row `p` and the column `q` leaves of a way only
its number at `q`, and puts it at `p`. For the rules: the trace of `W* P W R` is that of `P (W R
W*)`.
-/

namespace HalfATrade.AnyNumber.Algebra

open Matrix Complex
open scoped ComplexOrder

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (Matrix ι ι ℂ)}

/-- Multiples of one row are added to the others: a vector of the rim out of one corner. -/
theorem rim_from_corner (hrows : ∀ p q : ι, p ≠ q → AnyMuch K (Matrix.single p q 1)) {p : ι}
    (hp : ∀ t : ℝ, 0 ≤ t → t • Matrix.single p p (1 : ℂ) ∈ K) {v : ι → ℂ} (hv : v p ≠ 0) :
    vecMulVec v (star v) ∈ K := by
  let X : Matrix ι ι ℂ := ∑ q ∈ Finset.univ.erase p, (v q / v p) • Matrix.single q p 1
  have hX : AnyMuch K X := by
    refine AnyMuch.sum _ _ (fun q hq => (hrows q p (Finset.ne_of_mem_erase hq)).smul _) ?_
    intro q _ r hr
    rw [Matrix.smul_mul, Matrix.mul_smul,
      single_mul_single_of_ne _ _ _ _ (Finset.ne_of_mem_erase hr).symm, smul_zero, smul_zero]
  have h1 := hX.keeps _ (hp (normSq (v p)) (normSq_nonneg _))
  have hcol : ∀ k, (1 + X) k p = v k / v p := by
    intro k
    have hXk : X k p = ∑ q ∈ Finset.univ.erase p, ((v q / v p) • Matrix.single q p (1 : ℂ)) k p :=
      Matrix.sum_apply _ _ _ _
    rw [Matrix.add_apply, hXk]
    by_cases hk : k = p
    · subst hk
      rw [Matrix.one_apply_eq, div_self hv, Finset.sum_eq_zero, add_zero]
      intro q hq
      simp [Finset.ne_of_mem_erase hq]
    · rw [Matrix.one_apply_ne hk, zero_add, Finset.sum_eq_single k]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) h
  convert h1 using 1
  ext k l
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single p]
  · rw [Matrix.mul_single_apply_same, conjTranspose_apply, hcol, hcol, vecMulVec_apply,
      Pi.star_apply]
    rw [star_div₀, Complex.real_smul, normSq_eq_conj_mul_self]
    have h2 : star (v p) ≠ 0 := star_ne_zero.mpr hv
    simp only [star_def] at h2 ⊢
    field_simp
  · intro m _ hm
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- **The rules:** all matrices `P` such that the trace of `P R` is not below nought, for each `R`
in `K`. -/
def rules (K : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) := {P | ∀ R ∈ K, 0 ≤ (P * R).trace}

omit [DecidableEq ι] in
theorem rules_closed : IsClosed (rules K) := by
  have e : rules K = ⋂ R ∈ K, {P : Matrix ι ι ℂ | 0 ≤ (P * R).trace} := by
    ext P; simp [rules]
  rw [e]
  refine isClosed_biInter fun R _ => isClosed_le continuous_const ?_
  fun_prop

omit [DecidableEq ι] in
theorem rules_add {P P' : Matrix ι ι ℂ} (h : P ∈ rules K) (h' : P' ∈ rules K) :
    P + P' ∈ rules K := by
  intro R hR
  rw [Matrix.add_mul, trace_add]
  exact add_nonneg (h R hR) (h' R hR)

omit [DecidableEq ι] in
theorem rules_size {P : Matrix ι ι ℂ} (h : P ∈ rules K) (t : ℝ) (ht : 0 ≤ t) : t • P ∈ rules K := by
  intro R hR
  rw [Matrix.smul_mul, trace_smul, Complex.real_smul]
  exact mul_nonneg (by exact_mod_cast ht) (h R hR)

omit [DecidableEq ι] in
/-- What leads from ways to ways leads, turned round, from rules to rules. -/
theorem rules_keeps {W : Matrix ι ι ℂ} (h : Keeps K W) : Keeps (rules K) Wᴴ := by
  intro P hP R hR
  have h1 := hP _ (h R hR)
  rw [conjTranspose_conjTranspose]
  convert h1 using 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- If each way on the rim is a rule, then no way is below nought. -/
theorem posSemidef_of_rules (h : ∀ v : ι → ℂ, vecMulVec v (star v) ∈ rules K) {R : Matrix ι ι ℂ}
    (hR : R ∈ K) : R.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_of_complex]
  intro v
  have h1 := h v R hR
  rwa [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec] at h1

/-- What is not below nought is a sum of ways on the rim. -/
theorem posSemidef_sum (hadd : ∀ R ∈ K, ∀ S ∈ K, R + S ∈ K)
    (h : ∀ v : ι → ℂ, vecMulVec v (star v) ∈ K) {R : Matrix ι ι ℂ} (hR : R.PosSemidef) : R ∈ K := by
  open scoped MatrixOrder in
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.PosSemidef.nonneg hR)
  have e : R = ∑ k, vecMulVec (star (C k)) (star (star (C k))) := by
    rw [hC, star_eq_conjTranspose]
    ext p q
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  rw [e]
  have h0 : (0 : Matrix ι ι ℂ) ∈ K := by simpa using h 0
  exact Finset.sum_induction _ (· ∈ K) (fun a b ha hb => hadd a ha b hb) h0 fun k _ => h _

end General

/-! ## From any one way -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (Matrix ι ι ℂ)}

/-- What is left of `R` if it is met with a single entry on both sides. -/
theorem single_around (p q : ι) (R : Matrix ι ι ℂ) :
    Matrix.single p q (1 : ℂ) * R * (Matrix.single p q (1 : ℂ))ᴴ = R q q • Matrix.single p p 1 := by
  rw [conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one, Matrix.smul_single,
    smul_eq_mul, mul_one]

/-- One number above nought on the diagonal is enough to have every corner in every size. -/
theorem corners (hrows : ∀ p q : ι, p ≠ q → AnyMuch K (Matrix.single p q 1)) (hc : IsClosed K)
    (hs : ∀ R ∈ K, ∀ t : ℝ, 0 ≤ t → t • R ∈ K) {R : Matrix ι ι ℂ} (hR : R ∈ K) {q : ι} {c : ℝ}
    (hc0 : 0 < c) (hq : R q q = c) (p : ι) (t : ℝ) (ht : 0 ≤ t) :
    t • Matrix.single p p (1 : ℂ) ∈ K := by
  have other : ∀ (R : Matrix ι ι ℂ), R ∈ K → ∀ (q : ι) (c : ℝ), 0 < c → R q q = c → ∀ p, p ≠ q →
      ∀ t : ℝ, 0 ≤ t → t • Matrix.single p p (1 : ℂ) ∈ K := by
    intro R hR q c hc0 hq p hpq t ht
    have h1 := (hrows p q hpq).itself hc hs R hR
    rw [single_around, hq] at h1
    have h2 := hs _ h1 (t / c) (div_nonneg ht hc0.le)
    convert h2 using 1
    ext k l
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    field_simp
  by_cases hpq : p = q
  · subst hpq
    by_cases h : ∃ p', p' ≠ p
    · obtain ⟨p', hp'⟩ := h
      refine other _ (other R hR p c hc0 hq p' hp' 1 zero_le_one) p' 1 one_pos ?_ p hp'.symm t ht
      simp
    · push Not at h
      have h2 := hs _ hR (t / c) (div_nonneg ht hc0.le)
      convert h2 using 1
      ext k l
      rw [h k, h l]
      simp only [Matrix.smul_apply, Complex.real_smul, hq, Matrix.single_apply_same, mul_one]
      push_cast
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      field_simp
  · exact other R hR q c hc0 hq p hpq t ht

/-- **The whole rim** out of one matrix with a number above nought on its diagonal. -/
theorem rim_from_some (hrows : ∀ p q : ι, p ≠ q → AnyMuch K (Matrix.single p q 1)) (hc : IsClosed K)
    (hs : ∀ R ∈ K, ∀ t : ℝ, 0 ≤ t → t • R ∈ K) {R : Matrix ι ι ℂ} (hR : R ∈ K) {q : ι} {c : ℝ}
    (hc0 : 0 < c) (hq : R q q = c) (v : ι → ℂ) : vecMulVec v (star v) ∈ K := by
  by_cases hv : v = 0
  · subst hv
    have := hs R hR 0 le_rfl
    simpa using this
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
    exact rim_from_corner hrows (corners hrows hc hs hR hc0 hq p) hp

end General

variable {N n : ℕ}

theorem atPlace_conj (i : Fin n) (A : Matrix (Fin N) (Fin N) ℂ) :
    (atPlace i A : Mat N n)ᴴ = atPlace i Aᴴ := by
  ext k l
  simp only [conjTranspose_apply, atPlace, Matrix.of_apply]
  have e : (∀ j, j ≠ i → l j = k j) ↔ ∀ j, j ≠ i → k j = l j :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ i → k j = l j
  · rw [ite_eq_left (e.mpr h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h (e.mp h'), ite_eq_right h, star_zero]

/-- **The other side.** What can be done to the ways can be done to the rules. -/
theorem Moves.otherSide {K : Set (Mat N n)} (h : Moves K) : Moves (rules K) where
  hand := by
    intro i a b hab s
    have h1 := rules_keeps (h.hand i b a hab.symm (star s))
    rw [atPlace_conj] at h1
    convert h1 using 2
    simp [transvection, conjTranspose_add, conjTranspose_single]
  half := by
    intro i j hij
    have h1 := rules_keeps (h.back hij)
    rwa [conjTranspose_conjTranspose] at h1

/-! ## Hearing -/

/-- To hear the one at `i` with the answer `A` and the others with the answers `B` is to hear them
all. -/
theorem heard_trace (i : Fin (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Fin n → Matrix (Fin N) (Fin N) ℂ) (R : Mat N (n + 1)) :
    (each (Fin.insertNth (α := fun _ => Matrix (Fin N) (Fin N) ℂ) i A B) * R).trace =
      (each B * leftOnce i R A).trace := by
  have hL : (each (Fin.insertNth (α := fun _ => Matrix (Fin N) (Fin N) ℂ) i A B) * R).trace =
      ∑ b, ∑ k : Fin n → Fin N, ∑ a, ∑ l : Fin n → Fin N, (A b a * ∏ m, B m (k m) (l m)) *
        R (Fin.insertNth (α := fun _ => Fin N) i a l)
          (Fin.insertNth (α := fun _ => Fin N) i b k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← (Fin.insertNthEquiv (fun _ => Fin N) i).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← (Fin.insertNthEquiv (fun _ => Fin N) i).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    rw [each_apply, Fin.prod_univ_succAbove _ i]
    simp [Fin.insertNthEquiv]
  have hR : (each B * leftOnce i R A).trace =
      ∑ k : Fin n → Fin N, ∑ l : Fin n → Fin N, ∑ a, ∑ b, (A b a * ∏ m, B m (k m) (l m)) *
        R (Fin.insertNth (α := fun _ => Fin N) i a l)
          (Fin.insertNth (α := fun _ => Fin N) i b k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [each_apply, leftOnce, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  rw [Finset.sum_comm]

/-- **Hearing again and again.** If no way of none is below nought, and if the last can be heard
with one and the same answer `A`, whatever the number of things, then `A` at each place is a rule.
-/
theorem answers_rule {K : (n : ℕ) → Set (Mat N n)} {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : ∀ R ∈ K 0, R.PosSemidef) (hA : ∀ n, ∀ R ∈ K (n + 1), leftOnce (Fin.last n) R A ∈ K n) :
    ∀ n, each (fun _ => A) ∈ rules (K n) := by
  intro n
  induction n with
  | zero =>
    intro R hR
    have e : (each (fun _ => A) : Mat N 0) = 1 := by
      rw [← each_one]; congr 1; funext i; exact i.elim0
    rw [e, Matrix.one_mul]
    exact (h0 R hR).trace_nonneg
  | succ n ih =>
    intro R hR
    have e : (fun _ : Fin (n + 1) => A) =
        Fin.insertNth (α := fun _ => Matrix (Fin N) (Fin N) ℂ) (Fin.last n) A fun _ => A := by
      funext i
      refine Fin.succAboveCases (Fin.last n) ?_ (fun j => ?_) i <;> simp
    rw [e, heard_trace]
    exact ih _ (hA n R hR)

end HalfATrade.AnyNumber.Algebra
