import TradingPlaces.Proof.JustQuantumWorld

/-!
# Just the quantum things: a map of pairs that keeps the zeros (part 2)

*What is proved.* `Keeps.one_or_other`: a linear map of the matrices of pairs is half the trade,
or half the trade undone, if done twice it is the trade, if it leaves alone what is the same for
both, and if it *keeps the zeros*: when a vector `η` is at right angles to `ψ`, then after the map
of what sets `ψ` and any `y` apart the chance of `η` for the one together with anything for the
other is nought.

`Levels.Half.one_or_other` in `HalfATradeLevels.lean` says the same of a map that takes no matrix of
pairs below nought. Here nothing is asked of matrices of pairs that are no products. This is needed
since the demands do not tell which ways of two there are.

*The way, in plain words.* Write `p` and `q` for the matrices of two vectors `ψ` and `φ`.

1. (`Keeps.one_line`) What the map makes of `p` here and `q` there less `q` here and `p` there is a
   multiple `c` of one matrix, the same that half the trade gives. For the zeros leave only two
   places for the one thing and two for the other, and what is odd has only one number there.
2. (`Keeps.mixed`) The number `c` is the same for `ψ` and `ψ + φ`. This is seen by comparing `ψ + φ`
   with `ψ - φ`.
3. (`Keeps.square`) Now compare `ψ + φ` with `ψ + i φ`: it follows that `c` times `c` is minus one.
4. So for each two vectors the map is half the trade or half the trade undone; and it is the same
   way round for all (`Levels.either_or`). -/

namespace HalfATrade
namespace JustWorld

open Matrix
open Levels
open scoped Kronecker ComplexOrder

section Dyads

variable {n : Type*}

/-- The matrix of two vectors, `a` times the turned `b`. -/
def dy (a b : n → ℂ) : Matrix n n ℂ := vecMulVec a (star b)

theorem dy_apply (a b : n → ℂ) (i j : n) : dy a b i j = a i * star (b j) := rfl

theorem dy_add_left (a a' b : n → ℂ) : dy (a + a') b = dy a b + dy a' b := by
  ext i j
  simp only [dy_apply, Matrix.add_apply, Pi.add_apply, add_mul]

theorem dy_add_right (a b b' : n → ℂ) : dy a (b + b') = dy a b + dy a b' := by
  ext i j
  simp only [dy_apply, Matrix.add_apply, Pi.add_apply, star_add, mul_add]

theorem dy_smul_left (c : ℂ) (a b : n → ℂ) : dy (c • a) b = c • dy a b := by
  ext i j
  simp only [dy_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem dy_smul_right (c : ℂ) (a b : n → ℂ) : dy a (c • b) = star c • dy a b := by
  ext i j
  simp only [dy_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  ring

theorem dy_conj (a b : n → ℂ) : (dy a b)ᴴ = dy b a := by
  ext i j
  simp only [dy_apply, Matrix.conjTranspose_apply, star_mul', star_star]
  ring

variable [Fintype n]

theorem trace_dy_mul (a b e f : n → ℂ) :
    (dy a b * dy e f).trace = (star b ⬝ᵥ e) * (star f ⬝ᵥ a) := by
  rw [dy, dy, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm a]

/-- The trace of a product of two such pairs. -/
theorem trace_dy_pair (a b c d e f g h : n → ℂ) :
    ((dy a b ⊗ₖ dy c d) * (dy e f ⊗ₖ dy g h)).trace =
      (star b ⬝ᵥ e) * (star f ⬝ᵥ a) * ((star d ⬝ᵥ g) * (star h ⬝ᵥ c)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_dy_mul, trace_dy_mul]

variable [DecidableEq n]

theorem dy_pair_swap (a b c d : n → ℂ) :
    (dy a b ⊗ₖ dy c d) * swap n = dy a d ⊗ₖ dy c b := by
  rw [mul_swap]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.submatrix_apply, Prod.swap_prod_mk, id, Matrix.kroneckerMap_apply, dy_apply]
  ring

/-- `x` here and `y` there, less `y` here and `x` there. -/
def odd (x y : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ := x ⊗ₖ y - y ⊗ₖ x

end Dyads

/-! ## The zeros leave one number -/

section Zeros

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem mul_dy_mul (K : Matrix n n ℂ) (a b : n → ℂ) :
    K * dy a b * Kᴴ = dy (K *ᵥ a) (K *ᵥ b) := by
  rw [dy, dy, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

omit [DecidableEq n] in
theorem dy_mul_mul_dy (A : Matrix n n ℂ) (a b c d : n → ℂ) :
    dy a b * A * dy c d = (star b ⬝ᵥ (A *ᵥ c)) • dy a d := by
  rw [dy, dy, dy, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    ← Matrix.dotProduct_mulVec]

/-- A vector with a right-angled part taken out. -/
theorem taken_out {φ φ' : n → ℂ} (h : star φ' ⬝ᵥ φ = 1) (v : n → ℂ) :
    star ((1 - dy φ' φ) *ᵥ v) ⬝ᵥ φ = 0 := by
  have h1 : (1 - dy φ' φ) *ᵥ v = v - (star φ ⬝ᵥ v) • φ' := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dy, Matrix.vecMulVec_mulVec]
    congr 1
    ext i
    simp [mul_comm]
  rw [h1, star_sub, sub_dotProduct, star_smul, smul_dotProduct, h, smul_eq_mul, mul_one,
    ← Matrix.star_dotProduct, sub_self]

/-- **Two places are left.** If a linear map gives nought for each vector with itself that is at
right angles to `ψ`, and for each that is at right angles to `φ`, then it hangs only on two
numbers. -/
theorem two_places {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Matrix n n ℂ →ₗ[ℂ] V)
    {ψ φ ψ' φ' : n → ℂ} (h1 : star ψ' ⬝ᵥ ψ = 1) (h2 : star ψ' ⬝ᵥ φ = 0) (h3 : star φ' ⬝ᵥ φ = 1)
    (hψ : ∀ η : n → ℂ, star η ⬝ᵥ ψ = 0 → f (dy η η) = 0)
    (hφ : ∀ η : n → ℂ, star η ⬝ᵥ φ = 0 → f (dy η η) = 0) (A : Matrix n n ℂ) :
    f A = (star ψ ⬝ᵥ (A *ᵥ φ)) • f (dy ψ' φ') + (star φ ⬝ᵥ (A *ᵥ ψ)) • f (dy φ' ψ') := by
  have gone : ∀ K : Matrix n n ℂ, (∀ v, f (dy (K *ᵥ v) (K *ᵥ v)) = 0) →
      ∀ A, f (K * A * Kᴴ) = 0 := by
    intro K hK A
    have h4 := eq_zero_of_vectors
      (f.comp ((LinearMap.mulRight ℂ Kᴴ).comp (LinearMap.mulLeft ℂ K))) (fun v => by
        change f (K * dy v v * Kᴴ) = 0
        rw [mul_dy_mul, hK])
    exact LinearMap.congr_fun h4 A
  have k1 := gone (1 - dy φ' φ) fun v => hφ _ (taken_out h3 v)
  have k2 := gone (1 - dy ψ' ψ) fun v => hψ _ (taken_out h1 v)
  have h5 : dy φ' φ * dy ψ' ψ = 0 := by
    have h6 : star φ ⬝ᵥ ψ' = 0 := by rw [Matrix.star_dotProduct, h2, star_zero]
    have h7 := dy_mul_mul_dy (1 : Matrix n n ℂ) φ' φ ψ' ψ
    rwa [Matrix.mul_one, Matrix.one_mulVec, h6, zero_smul] at h7
  have h6 : (1 - dy φ' φ) * (1 - dy ψ' ψ) = 1 - dy ψ' ψ - dy φ' φ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h5]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have k3 : f ((1 - dy ψ' ψ - dy φ' φ) * A * (1 - dy ψ' ψ - dy φ' φ)ᴴ) = 0 := by
    rw [← h6, Matrix.conjTranspose_mul]
    have h7 := k1 ((1 - dy ψ' ψ) * A * (1 - dy ψ' ψ)ᴴ)
    simpa only [Matrix.mul_assoc] using h7
  have h7 : A = dy ψ' ψ * A * dy φ φ' + dy φ' φ * A * dy ψ ψ' +
      (1 - dy φ' φ) * A * (1 - dy φ' φ)ᴴ + (1 - dy ψ' ψ) * A * (1 - dy ψ' ψ)ᴴ -
      (1 - dy ψ' ψ - dy φ' φ) * A * (1 - dy ψ' ψ - dy φ' φ)ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, dy_conj]
    noncomm_ring
  conv_lhs => rw [h7]
  rw [map_sub, map_add, map_add, map_add, k1, k2, k3, dy_mul_mul_dy, dy_mul_mul_dy, map_smul,
    map_smul]
  abel

/-- If two matrices of pairs give the same trace with each product, they are the same. -/
theorem same_of_products {B B' : Matrix (n × n) (n × n) ℂ}
    (h : ∀ A C : Matrix n n ℂ, (B * (A ⊗ₖ C)).trace = (B' * (A ⊗ₖ C)).trace) : B = B' := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h1 := h (Matrix.single k i 1) (Matrix.single l j 1)
  rw [Matrix.single_kronecker_single, Matrix.trace_mul_single, Matrix.trace_mul_single] at h1
  simpa using h1

theorem swap_odd (x y : Matrix n n ℂ) : swap n * odd x y * swap n = -odd x y := by
  rw [odd, Matrix.mul_sub, Matrix.sub_mul, swap_kronecker, swap_kronecker, neg_sub]

/-- Two vectors and two that are matched to them. -/
structure Matched (ψ φ ψ' φ' : n → ℂ) : Prop where
  a : star ψ' ⬝ᵥ ψ = 1
  b : star ψ' ⬝ᵥ φ = 0
  c : star φ' ⬝ᵥ φ = 1
  d : star φ' ⬝ᵥ ψ = 0

/-- **A map of pairs that keeps the zeros.** Done twice it is the trade; it leaves alone what is the
same for both; and if `η` is at right angles to `ψ`, then after the map of what sets `ψ` and any `y`
apart the chance of `η` for the one and anything for the other is nought. -/
structure Keeps (Φ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ) : Prop where
  twice : ∀ R, Φ (Φ R) = swap n * R * swap n
  alike : ∀ a b : Matrix n n ℂ, Φ (a ⊗ₖ b + b ⊗ₖ a) = a ⊗ₖ b + b ⊗ₖ a
  zero : ∀ ψ η : n → ℂ, star η ⬝ᵥ ψ = 0 → ∀ y f : Matrix n n ℂ,
    (Φ (odd (dy ψ ψ) y) * (dy η η ⊗ₖ f)).trace = 0

variable {Φ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ}

theorem Keeps.swap_after (h : Keeps Φ) (R : Matrix (n × n) (n × n) ℂ) :
    swap n * Φ R * swap n = Φ (swap n * R * swap n) := by
  rw [← h.twice, ← h.twice]

/-- **One number is left.** What such a map makes of what sets two vectors apart is a multiple of
what half the trade makes of it. -/
theorem Keeps.one_line (h : Keeps Φ) {ψ φ ψ' φ' : n → ℂ} (hd : Matched ψ φ ψ' φ') :
    ∃ c : ℂ, Φ (odd (dy ψ ψ) (dy φ φ)) = c • odd (dy ψ φ) (dy φ ψ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Φ (odd (dy ψ ψ) (dy φ φ)) := ⟨_, rfl⟩
  rw [← hB]
  have anti : ∀ A C : Matrix n n ℂ, (B * (A ⊗ₖ C)).trace = -(B * (C ⊗ₖ A)).trace := by
    intro A C
    have h1 : swap n * B * swap n = -B := by rw [hB, h.swap_after, swap_odd, map_neg]
    rw [← swap_kronecker A C, ← Matrix.trace_neg, ← Matrix.neg_mul, ← h1]
    have h2 : swap n * B * swap n * (swap n * (A ⊗ₖ C) * swap n) =
        swap n * (B * (A ⊗ₖ C) * swap n) := by
      have h3 : swap n * (swap n * ((A ⊗ₖ C) * swap n)) = (A ⊗ₖ C) * swap n := by
        rw [← Matrix.mul_assoc, swap_mul_swap, Matrix.one_mul]
      simp only [Matrix.mul_assoc, h3]
    rw [h2, Matrix.trace_mul_comm (swap n), Matrix.mul_assoc _ (swap n), swap_mul_swap,
      Matrix.mul_one]
  let β : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ :=
    (Matrix.kroneckerBilinear (R := ℂ)).compr₂
      ((Matrix.traceLinearMap (n × n) ℂ ℂ).comp (LinearMap.mulLeft ℂ B))
  have hβ : ∀ A C, β A C = (B * (A ⊗ₖ C)).trace := fun A C => rfl
  have e1 : ∀ η : n → ℂ, star η ⬝ᵥ ψ = 0 → β (dy η η) = 0 := by
    intro η hη
    refine LinearMap.ext fun C => ?_
    rw [hβ, hB]
    exact h.zero ψ η hη _ _
  have e2 : ∀ η : n → ℂ, star η ⬝ᵥ φ = 0 → β (dy η η) = 0 := by
    intro η hη
    refine LinearMap.ext fun C => ?_
    have h1 : odd (dy ψ ψ) (dy φ φ) = -odd (dy φ φ) (dy ψ ψ) := by rw [odd, odd, neg_sub]
    rw [hβ, hB, h1, map_neg, Matrix.neg_mul, Matrix.trace_neg, h.zero φ η hη, neg_zero]
    rfl
  have e3 := two_places β hd.a hd.b hd.c e1 e2
  have anti' : ∀ A C, β A C = -β C A := anti
  have uu : β (dy ψ' φ') (dy ψ' φ') = 0 := self_eq_neg.mp (anti' _ _)
  have vv : β (dy φ' ψ') (dy φ' ψ') = 0 := self_eq_neg.mp (anti' _ _)
  refine ⟨-β (dy ψ' φ') (dy φ' ψ'), same_of_products fun A C => ?_⟩
  have h1 : ∀ (x y : n → ℂ) (A : Matrix n n ℂ), (dy x y * A).trace = star y ⬝ᵥ (A *ᵥ x) := by
    intro x y A
    rw [Matrix.trace_mul_comm, dy, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have h2 : (odd (dy ψ φ) (dy φ ψ) * (A ⊗ₖ C)).trace =
      (star φ ⬝ᵥ (A *ᵥ ψ)) * (star ψ ⬝ᵥ (C *ᵥ φ)) -
        (star ψ ⬝ᵥ (A *ᵥ φ)) * (star φ ⬝ᵥ (C *ᵥ ψ)) := by
    rw [odd, Matrix.sub_mul, Matrix.trace_sub, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_kronecker, h1, h1, h1, h1]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, h2, ← hβ A C, e3 A]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [anti' (dy ψ' φ') C, anti' (dy φ' ψ') C, e3 C]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [uu, vv, anti' (dy φ' ψ') (dy ψ' φ')]
  ring

/-! ### The number is the same for all vectors made of the two -/

omit [DecidableEq n] in
theorem Matched.a' {ψ φ ψ' φ' : n → ℂ} (h : Matched ψ φ ψ' φ') : star ψ ⬝ᵥ ψ' = 1 := by
  rw [Matrix.star_dotProduct, h.a, star_one]

omit [DecidableEq n] in
theorem Matched.b' {ψ φ ψ' φ' : n → ℂ} (h : Matched ψ φ ψ' φ') : star φ ⬝ᵥ ψ' = 0 := by
  rw [Matrix.star_dotProduct, h.b, star_zero]

omit [DecidableEq n] in
theorem Matched.c' {ψ φ ψ' φ' : n → ℂ} (h : Matched ψ φ ψ' φ') : star φ ⬝ᵥ φ' = 1 := by
  rw [Matrix.star_dotProduct, h.c, star_one]

omit [DecidableEq n] in
theorem Matched.d' {ψ φ ψ' φ' : n → ℂ} (h : Matched ψ φ ψ' φ') : star ψ ⬝ᵥ φ' = 0 := by
  rw [Matrix.star_dotProduct, h.d, star_zero]

theorem odd_mul_swap (a b c d : n → ℂ) :
    odd (dy a b) (dy c d) * swap n = odd (dy a d) (dy c b) := by
  rw [odd, Matrix.sub_mul, dy_pair_swap, dy_pair_swap, odd]

/-- The same as `Keeps.one_line`, said with the trade. -/
theorem Keeps.one_line' (h : Keeps Φ) {ψ φ ψ' φ' : n → ℂ} (hd : Matched ψ φ ψ' φ') :
    ∃ c : ℂ, Φ (odd (dy ψ ψ) (dy φ φ)) = c • (odd (dy ψ ψ) (dy φ φ) * swap n) := by
  obtain ⟨c, hc⟩ := h.one_line hd
  exact ⟨c, by rw [hc, odd_mul_swap]⟩

/-- **The number stays the same** when one vector is mixed with the other. -/
theorem Keeps.mixed (h : Keeps Φ) {ψ φ ψ' φ' : n → ℂ} (hd : Matched ψ φ ψ' φ') {c : ℂ}
    (hc : Φ (odd (dy ψ ψ) (dy φ φ)) = c • (odd (dy ψ ψ) (dy φ φ) * swap n)) :
    Φ (odd (dy ψ ψ) (dy ψ φ + dy φ ψ)) = c • (odd (dy ψ ψ) (dy ψ φ + dy φ ψ) * swap n) := by
  obtain ⟨P, hP⟩ : ∃ P, P = odd (dy ψ ψ) (dy φ φ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = odd (dy ψ ψ) (dy ψ φ + dy φ ψ) := ⟨_, rfl⟩
  have e1 : odd (dy ψ ψ) (dy (ψ + φ) (ψ + φ)) = P + M := by
    rw [hP, hM]
    simp only [odd, dy_add_left, dy_add_right, Matrix.kronecker_add, Matrix.add_kronecker]
    abel
  have e2 : odd (dy ψ ψ) (dy (ψ + (-1 : ℂ) • φ) (ψ + (-1 : ℂ) • φ)) = P - M := by
    rw [hP, hM]
    simp only [odd, dy_add_left, dy_add_right, dy_smul_left, dy_smul_right, Matrix.kronecker_add,
      Matrix.add_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker, star_neg, star_one]
    module
  have d1 : Matched ψ (ψ + φ) (ψ' - φ') φ' := by
    constructor <;> simp [hd.a, hd.b, hd.c, hd.d]
  have d2 : Matched ψ (ψ + (-1 : ℂ) • φ) (ψ' + φ') ((-1 : ℂ) • φ') := by
    constructor <;> simp [hd.a, hd.b, hd.c, hd.d]
  obtain ⟨c1, h1⟩ := h.one_line' d1
  obtain ⟨c2, h2⟩ := h.one_line' d2
  rw [e1, map_add] at h1
  rw [e2, map_sub] at h2
  rw [← hP] at hc
  rw [← hM]
  rw [hc] at h1 h2
  -- both together
  have h3 : (2 * c - c1 - c2) • P - (c1 - c2) • M = 0 := by
    have h4 : (2 * c - c1 - c2) • (P * swap n) - (c1 - c2) • (M * swap n) = 0 := by
      rw [Matrix.add_mul] at h1
      rw [Matrix.sub_mul] at h2
      linear_combination (norm := module) h1 + h2
    have h5 := congrArg (· * swap n) h4
    simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, swap_mul_swap, Matrix.mul_one,
      Matrix.zero_mul] using h5
  have h4 : 2 * c - c1 - c2 = 0 := by
    have h5 := congrArg (fun R => (R * (dy ψ' ψ' ⊗ₖ dy φ' φ')).trace) h3
    rw [hP, hM] at h5
    simpa [odd, Matrix.sub_mul, Matrix.add_mul, Matrix.kronecker_add, Matrix.add_kronecker,
      trace_dy_pair, hd.a, hd.b, hd.c, hd.d, hd.a', hd.b', hd.c', hd.d'] using h5
  have h5 : c2 - c1 = 0 := by
    have h6 := congrArg (fun R => (R * (dy ψ' ψ' ⊗ₖ dy ψ' φ')).trace) h3
    rw [hP, hM] at h6
    simpa [odd, Matrix.sub_mul, Matrix.add_mul, Matrix.kronecker_add, Matrix.add_kronecker,
      trace_dy_pair, hd.a, hd.b, hd.c, hd.d, hd.a', hd.b', hd.c', hd.d'] using h6
  have h6 : c1 = c := by linear_combination (-h5 - h4) / 2
  rw [h6, Matrix.add_mul, smul_add] at h1
  exact add_left_cancel h1

omit [DecidableEq n] in
theorem Matched.trade {ψ φ ψ' φ' : n → ℂ} (h : Matched ψ φ ψ' φ') : Matched φ ψ φ' ψ' :=
  ⟨h.c, h.d, h.a, h.b⟩

omit [DecidableEq n] in
theorem Matched.turned {ψ φ ψ' φ' : n → ℂ} (h : Matched ψ φ ψ' φ') :
    Matched ψ (Complex.I • φ) ψ' (Complex.I • φ') := by
  constructor <;> simp [h.a, h.b, h.c, h.d]

/-- The number for two vectors is the same if the second is multiplied by `i`. -/
theorem Keeps.mixed_turned (h : Keeps Φ) {ψ φ ψ' φ' : n → ℂ} (hd : Matched ψ φ ψ' φ') {c : ℂ}
    (hc : Φ (odd (dy ψ ψ) (dy φ φ)) = c • (odd (dy ψ ψ) (dy φ φ) * swap n)) :
    Φ (odd (dy ψ ψ) (Complex.I • (dy φ ψ - dy ψ φ))) =
      c • (odd (dy ψ ψ) (Complex.I • (dy φ ψ - dy ψ φ)) * swap n) := by
  have e1 : dy (Complex.I • φ) (Complex.I • φ) = dy φ φ := by
    rw [dy_smul_left, dy_smul_right, smul_smul]
    simp
  have e2 : dy ψ (Complex.I • φ) + dy (Complex.I • φ) ψ = Complex.I • (dy φ ψ - dy ψ φ) := by
    rw [dy_smul_left, dy_smul_right, Complex.star_def, Complex.conj_I]
    module
  have h1 := h.mixed hd.turned (c := c) (by rw [e1, hc])
  rwa [e2] at h1

omit [Fintype n] [DecidableEq n] in
theorem odd_add_left (x x' y : Matrix n n ℂ) : odd (x + x') y = odd x y + odd x' y := by
  rw [odd, odd, odd, Matrix.add_kronecker, Matrix.kronecker_add]
  abel

omit [Fintype n] [DecidableEq n] in
theorem odd_add_right (x y y' : Matrix n n ℂ) : odd x (y + y') = odd x y + odd x y' := by
  rw [odd, odd, odd, Matrix.add_kronecker, Matrix.kronecker_add]
  abel

omit [Fintype n] [DecidableEq n] in
theorem odd_smul_right (c : ℂ) (x y : Matrix n n ℂ) : odd x (c • y) = c • odd x y := by
  rw [odd, odd, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_sub]

omit [Fintype n] [DecidableEq n] in
theorem odd_sub_right (x y y' : Matrix n n ℂ) : odd x (y - y') = odd x y - odd x y' := by
  have h : y - y' = y + (-1 : ℂ) • y' := by module
  rw [h, odd_add_right, odd_smul_right]
  module

omit [Fintype n] [DecidableEq n] in
theorem odd_self (x : Matrix n n ℂ) : odd x x = 0 := sub_self _

/-- **Times itself the number is minus one.** -/
theorem Keeps.square (h : Keeps Φ) {ψ φ ψ' φ' : n → ℂ} (hd : Matched ψ φ ψ' φ') {c : ℂ}
    (hc : Φ (odd (dy ψ ψ) (dy φ φ)) = c • (odd (dy ψ ψ) (dy φ φ) * swap n)) : c * c = -1 := by
  have hflip : ∀ x y : Matrix n n ℂ, odd x y = -odd y x := fun x y => by rw [odd, odd, neg_sub]
  have hc' : Φ (odd (dy φ φ) (dy ψ ψ)) = c • (odd (dy φ φ) (dy ψ ψ) * swap n) := by
    rw [hflip, map_neg, hc, Matrix.neg_mul, smul_neg]
  have m1 := h.mixed hd hc
  have m2 := h.mixed_turned hd hc
  have m3 := h.mixed hd.trade hc'
  have m4 := h.mixed_turned hd.trade hc'
  obtain ⟨D, hD⟩ : ∃ D, D = odd (dy ψ ψ) (Complex.I • (dy φ ψ - dy ψ φ)) -
      odd (dy φ φ) (Complex.I • (dy ψ φ - dy φ ψ)) - odd (dy ψ ψ) (dy ψ φ + dy φ ψ) -
      odd (dy φ φ) (dy φ ψ + dy ψ φ) := ⟨_, rfl⟩
  have hΦD : Φ D = c • (D * swap n) := by
    rw [hD, map_sub, map_sub, map_sub, m1, m2, m3, m4]
    simp only [Matrix.sub_mul]
    module
  obtain ⟨P, hP⟩ : ∃ P, P = odd (dy ψ ψ) (dy φ φ) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = odd (dy ψ φ) (dy φ ψ) := ⟨_, rfl⟩
  have hPV : P * swap n = V := by rw [hP, hV, odd_mul_swap]
  have hVP : V * swap n = P := by rw [← hPV, Matrix.mul_assoc, swap_mul_swap, Matrix.mul_one]
  rw [← hP, hPV] at hc
  have hΦV : c • Φ V = -P := by
    rw [← map_smul, ← hc, h.twice, hP, swap_odd]
  -- two more vectors, made of the two
  have e1 : odd (dy (ψ + φ) (ψ + φ)) (dy (ψ + Complex.I • φ) (ψ + Complex.I • φ)) =
      D + (2 * Complex.I) • V := by
    have h1 : dy (ψ + φ) (ψ + φ) = dy ψ ψ + dy φ φ + (dy ψ φ + dy φ ψ) := by
      rw [dy_add_left, dy_add_right, dy_add_right]
      abel
    have h2 : dy (ψ + Complex.I • φ) (ψ + Complex.I • φ) =
        dy ψ ψ + dy φ φ + Complex.I • (dy φ ψ - dy ψ φ) := by
      rw [dy_add_left, dy_add_right, dy_add_right, dy_smul_left, dy_smul_right, dy_smul_left,
        dy_smul_right, smul_smul, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I]
      module
    rw [h1, h2, hD, hV]
    simp only [odd_add_left, odd_add_right, odd_smul_right, odd_sub_right, odd_self]
    rw [hflip (dy φ φ) (dy ψ ψ), hflip (dy ψ φ) (dy ψ ψ), hflip (dy φ ψ) (dy ψ ψ),
      hflip (dy ψ φ) (dy φ φ), hflip (dy φ ψ) (dy φ φ), hflip (dy φ ψ) (dy ψ φ)]
    module
  have d : Matched (ψ + φ) (ψ + Complex.I • φ)
      (((1 + Complex.I) / 2) • ψ' + ((1 - Complex.I) / 2) • φ')
      (((1 - Complex.I) / 2) • (ψ' - φ')) := by
    constructor <;> simp [hd.a, hd.b, hd.c, hd.d]
    · ring
    · linear_combination Complex.I_mul_I / 2
    · linear_combination -Complex.I_mul_I / 2
  obtain ⟨c2, h2⟩ := h.one_line' d
  rw [e1, map_add, map_smul, hΦD, Matrix.add_mul, Matrix.smul_mul, hVP] at h2
  have h3 : (c * c - c * c2) • D - (2 * Complex.I * (1 + c * c2)) • V = 0 := by
    have h4 : (c * c - c * c2) • (D * swap n) - (2 * Complex.I * (1 + c * c2)) • P = 0 := by
      linear_combination (norm := module) c • h2 - (2 * Complex.I) • hΦV
    have h5 := congrArg (· * swap n) h4
    simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, swap_mul_swap, Matrix.mul_one,
      Matrix.zero_mul, hPV] using h5
  have h4 : 1 + c * c2 = 0 := by
    have h5 := congrArg (fun R => (R * (dy φ' ψ' ⊗ₖ dy ψ' φ')).trace) h3
    rw [hD, hV] at h5
    simp only [odd_sub_right, odd_add_right, odd_smul_right] at h5
    simpa [odd, Matrix.sub_mul, Matrix.add_mul, trace_dy_pair, hd.a, hd.b, hd.c, hd.d, hd.a',
      hd.b', hd.c', hd.d'] using h5
  have h5 : c * c - c * c2 = 0 := by
    have h6 := congrArg (fun R => (R * (dy ψ' ψ' ⊗ₖ dy φ' ψ')).trace) h3
    rw [hD, hV] at h6
    simp only [odd_sub_right, odd_add_right, odd_smul_right] at h6
    simp [odd, Matrix.sub_mul, Matrix.add_mul, trace_dy_pair, hd.a, hd.b, hd.a', hd.b', hd.c',
      hd.d'] at h6
    refine h6.resolve_right fun h7 => ?_
    have h8 := congrArg Complex.re h7
    simp at h8
  linear_combination h5 + h4

end Zeros

/-! ## The same way round for all -/

section All

variable {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ}

/-- To two vectors that do not point the same way there are two that are matched to them. -/
theorem exists_matched {ψ φ : n → ℂ} {i j : n} (h : ψ i * φ j ≠ φ i * ψ j) :
    ∃ ψ' φ', Matched ψ φ ψ' φ' := by
  have hd : ψ i * φ j - φ i * ψ j ≠ 0 := sub_ne_zero.mpr h
  refine ⟨star ((ψ i * φ j - φ i * ψ j)⁻¹ • (φ j • Pi.single i 1 - φ i • Pi.single j 1)),
    star ((ψ i * φ j - φ i * ψ j)⁻¹ • (ψ i • Pi.single j 1 - ψ j • Pi.single i 1)), ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [star_star, smul_dotProduct, sub_dotProduct, single_one_dotProduct, smul_eq_mul]
  · field_simp
  · ring
  · field_simp
  · ring

/-- What such a map makes of what sets two vectors apart. -/
theorem Keeps.each (h : Keeps Φ) (ψ φ : n → ℂ) : ∃ c : ℂ, c * c = -1 ∧
    Φ (odd (dy ψ ψ) (dy φ φ)) = c • (odd (dy ψ ψ) (dy φ φ) * swap n) := by
  by_cases hd : ∀ i j, ψ i * φ j = φ i * ψ j
  · refine ⟨Complex.I, Complex.I_mul_I, ?_⟩
    have h1 : odd (dy ψ ψ) (dy φ φ) = 0 := by
      ext ⟨i, j⟩ ⟨k, l⟩
      have h2 := congrArg star (hd k l)
      rw [star_mul', star_mul'] at h2
      simp only [odd, Matrix.sub_apply, Matrix.kroneckerMap_apply, dy_apply, Matrix.zero_apply]
      linear_combination (star (ψ k) * star (φ l)) * hd i j + (φ i * ψ j) * h2
    rw [h1, map_zero, Matrix.zero_mul, smul_zero]
  · push Not at hd
    obtain ⟨i, j, hij⟩ := hd
    obtain ⟨ψ', φ', hm⟩ := exists_matched hij
    obtain ⟨c, hc⟩ := h.one_line' hm
    exact ⟨c, h.square hm hc, hc⟩

/-- For each two vectors such a map does what half the trade does, or half the trade undone. -/
theorem Keeps.each_pair (h : Keeps Φ) (ψ φ : n → ℂ) :
    Φ (dy ψ ψ ⊗ₖ dy φ φ) = halfSwap n * (dy ψ ψ ⊗ₖ dy φ φ) * (halfSwap n)ᴴ ∨
      Φ (dy ψ ψ ⊗ₖ dy φ φ) = (halfSwap n)ᴴ * (dy ψ ψ ⊗ₖ dy φ φ) * halfSwap n := by
  obtain ⟨c, hcc, hc⟩ := h.each ψ φ
  have h1 : Φ (dy ψ ψ ⊗ₖ dy φ φ) = (1 / 2 : ℂ) • (dy ψ ψ ⊗ₖ dy φ φ + dy φ φ ⊗ₖ dy ψ ψ) +
      (1 / 2 : ℂ) • (c • (odd (dy ψ ψ) (dy φ φ) * swap n)) := by
    rw [← hc, ← h.alike (dy ψ ψ) (dy φ φ), ← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [odd]
    module
  have h2 : (dy ψ ψ ⊗ₖ dy φ φ) * swap n - swap n * (dy ψ ψ ⊗ₖ dy φ φ) =
      odd (dy ψ ψ) (dy φ φ) * swap n := by
    have h3 : swap n * (dy ψ ψ ⊗ₖ dy φ φ) = (dy φ φ ⊗ₖ dy ψ ψ) * swap n := by
      rw [← swap_kronecker (dy ψ ψ) (dy φ φ), Matrix.mul_assoc _ (swap n), swap_mul_swap,
        Matrix.mul_one]
    rw [h3, odd, Matrix.sub_mul]
  rw [halfSwap_turn, halfSwap_turn_back, swap_kronecker, h2, h1]
  have h3 : (c - Complex.I) * (c + Complex.I) = 0 := by
    linear_combination hcc - Complex.I_mul_I
  rcases mul_eq_zero.mp h3 with h4 | h4
  · left
    rw [sub_eq_zero.mp h4]
    module
  · right
    rw [eq_neg_of_add_eq_zero_left h4]
    module

/-- **Half the trade, or half the trade undone.** Let a linear map of the matrices of pairs, done
twice, be the trade, let it leave alone what is the same for both, and let it keep the zeros. Then
it is half the trade for all matrices of pairs, or it is half the trade undone for all of them. -/
theorem Keeps.one_or_other (h : Keeps Φ) :
    (∀ R, Φ R = halfSwap n * R * (halfSwap n)ᴴ) ∨
      ∀ R, Φ R = (halfSwap n)ᴴ * R * halfSwap n := by
  let K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    Matrix.kroneckerBilinear (R := ℂ)
  let A : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    (LinearMap.mulRight ℂ (halfSwap n)ᴴ).comp (LinearMap.mulLeft ℂ (halfSwap n))
  let B : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    (LinearMap.mulRight ℂ (halfSwap n)).comp (LinearMap.mulLeft ℂ (halfSwap n)ᴴ)
  have ext' : ∀ Ψ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ,
      K.compr₂ (Φ - Ψ) = 0 → ∀ R, Φ R = Ψ R := by
    intro Ψ h0 R
    rw [← sub_eq_zero, ← LinearMap.sub_apply, Matrix.matrix_eq_sum_single R, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    have e : Matrix.single p q (R p q) =
        Matrix.single p.1 q.1 (R p q) ⊗ₖ Matrix.single p.2 q.2 1 := by
      rw [Matrix.single_kronecker_single, mul_one]
    rw [e]
    exact LinearMap.congr_fun (LinearMap.congr_fun h0 _) _
  have h1 : K.compr₂ (Φ - A) = 0 ∨ K.compr₂ (Φ - B) = 0 := by
    refine either_or _ _ fun ψ => ?_
    refine either_or _ _ fun φ => ?_
    rcases h.each_pair ψ φ with h2 | h2
    · exact .inl (sub_eq_zero.mpr h2)
    · exact .inr (sub_eq_zero.mpr h2)
  rcases h1 with h1 | h1
  · exact .inl fun R => ext' A h1 R
  · exact .inr fun R => ext' B h1 R

end All

end JustWorld
end HalfATrade
