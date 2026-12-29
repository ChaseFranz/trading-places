import TradingPlaces.Proof.AnyNumberJoint
import TradingPlaces.Proof.AnyNumberListTurns

/-!
# Small turns of any three things (part 4, the list alone, file 3 of 6)

What is proved: `Needed` says what is used of the cones and of the answers; it is less than
`Cones` and `EnoughAnswers` say together (`needed`). From half trades alone each turn of any three
of the things by any angle comes up, however small the angle is, and it leads from ways to ways
(`keeps_turn`).

The way in plain words: half a trade done three times is half a trade backwards. So half the trade
of `a` and `b` after half the trade of `a` and `c` backwards leads from ways to ways. That is a
turn by an angle that is no fraction of a full turn. Its powers come as near as one likes to a
turn by any angle, and the cones are closed.
-/

namespace HalfATrade.AnyNumber.FromList

open Matrix Complex Topology
open scoped ComplexOrder

variable {N n : ℕ}

/-! ### Trades and what is done at one place, entry by entry -/

/-- A trade from the left trades the places of the first index. -/
theorem swap_mul_entry (i j : Fin n) (Y : Mat N n) (k l : Fin n → Fin N) :
    (swapAt (N := N) i j * Y) k l = Y (fun m => k (Equiv.swap i j m)) l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun m => k (Equiv.swap i j m))]
  · simp [swapAt]
  · intro m _ hm
    have : k ≠ fun x => m (Equiv.swap i j x) := by
      rintro rfl; exact hm (by simp)
    simp [swapAt, this]
  · simp

theorem swap_entry (i j : Fin n) (k l : Fin n → Fin N) :
    (swapAt i j : Mat N n) k l = if (fun m => k (Equiv.swap i j m)) = l then 1 else 0 := by
  have : (k = fun m => l (Equiv.swap i j m)) ↔ (fun m => k (Equiv.swap i j m)) = l := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [swapAt, Matrix.of_apply, this]

theorem swap_conj (i j : Fin n) : (swapAt i j : Mat N n)ᴴ = swapAt i j := by
  ext k l
  rw [conjTranspose_apply, swap_entry]
  simp only [swapAt, Matrix.of_apply, eq_comm]
  split <;> simp

theorem swap_mul_swap (i j : Fin n) : (swapAt i j * swapAt i j : Mat N n) = 1 := by
  ext k l
  rw [swap_mul_entry, swap_entry]
  simp [Matrix.one_apply]

theorem swap_braid {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (swapAt a b * swapAt a c * swapAt a b : Mat N n) = swapAt a c * swapAt a b * swapAt a c := by
  ext k l
  have : ∀ m, Equiv.swap a b (Equiv.swap a c (Equiv.swap a b m)) =
      Equiv.swap a c (Equiv.swap a b (Equiv.swap a c m)) := by
    intro m
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  simp only [Matrix.mul_assoc, swap_mul_entry, swap_entry, this]

/-- Two trades with one place in common. -/
theorem trades {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Trades (swapAt a b : Mat N n) (swapAt a c) :=
  ⟨swap_mul_swap a b, swap_mul_swap a c, swap_braid hab hac hbc⟩

/-- What is done at one place from the left, entry by entry. -/
theorem atPlace_mul_entry (i : Fin n) (A : Matrix (Fin N) (Fin N) ℂ) (R : Mat N n)
    (k l : Fin n → Fin N) :
    (atPlace i A * R) k l = ∑ x, A (k i) x * R (Function.update k i x) l := by
  rw [Matrix.mul_apply]
  symm
  refine Finset.sum_of_injOn (fun x => Function.update k i x) ?_ (by simp) ?_ ?_
  · exact (Function.update_injective k i).injOn
  · intro m _ hm
    have : ¬ ∀ j, j ≠ i → k j = m j := by
      intro h
      refine hm ⟨m i, by simp, ?_⟩
      ext1 j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, h j hj]
    simp [atPlace, this]
  · intro x _
    have : ∀ j, j ≠ i → k j = Function.update k i x j := by
      intro j hj; simp [hj]
    rw [atPlace, Matrix.of_apply, ite_eq_left this]; simp

/-! ### What is used, and what leads from ways to ways -/

/-- **What is used** of the cones `K` and of the list of answers `F`, and nothing else, with never
more than `m` things at a time. For each number `n` of things up to `m`: `K n` is closed, sums and
sizes from nought on stay in it, and half the trade of any two leads from ways to ways. For each
number `n` below `m`: one more can come on its own, if it is sharply in one of the levels, and
each answer of `F` can be heard from any one of `n + 1` things. There is an answer, each has a
Hermitian matrix, with each the opposite one is there, and all matrices are made of them. -/
structure Needed (m : ℕ) (F : Set (Matrix (Fin N) (Fin N) ℂ)) (K : (n : ℕ) → Set (Mat N n)) :
    Prop where
  closed : ∀ n ≤ m, IsClosed (K n)
  add : ∀ n ≤ m, ∀ R ∈ K n, ∀ S ∈ K n, R + S ∈ K n
  size : ∀ n ≤ m, ∀ R ∈ K n, ∀ t : ℝ, 0 ≤ t → t • R ∈ K n
  alone : ∀ n < m, ∀ R ∈ K n, ∀ a : Fin N, withOneMore R (Matrix.single a a 1) ∈ K (n + 1)
  heard : ∀ n < m, ∀ R ∈ K (n + 1), ∀ i, ∀ A ∈ F, leftOnce i R A ∈ K n
  step : ∀ n ≤ m, ∀ R ∈ K n, ∀ i j, i ≠ j → halfAt i j * R * (halfAt i j)ᴴ ∈ K n
  some_answer : F.Nonempty
  hermitian : ∀ A ∈ F, A.IsHermitian
  opposite : ∀ A ∈ F, 1 - A ∈ F
  enough : ⊤ ≤ Submodule.span ℂ F

/-- The matrix of a single level is not below nought. -/
theorem level_not_below (a : Fin N) : (Matrix.single a a (1 : ℂ)).PosSemidef := by
  have := posSemidef_vecMulVec_self_star (Pi.single a (1 : ℂ))
  convert this using 1
  ext p q
  simp [Matrix.single_apply, vecMulVec_apply, Pi.single_apply]
  grind

/-- `W` leads from ways to ways. -/
def Keeps (K : (n : ℕ) → Set (Mat N n)) (W : Mat N n) : Prop := ∀ R ∈ K n, W * R * Wᴴ ∈ K n

variable {F : Set (Matrix (Fin N) (Fin N) ℂ)} {K : (n : ℕ) → Set (Mat N n)}

/-- `Cones` and `EnoughAnswers` say all that is used, for each `m`. (They say more: that the ways
are Hermitian, and what the ways of none and of one thing are, is not used.) -/
theorem needed (h : Cones F K) (e : EnoughAnswers F) (m : ℕ) : Needed m F K where
  closed n _ := h.closed n
  add n _ := h.add n
  size n _ := h.size n
  alone n _ R hR a := h.alone n R hR _ (level_not_below a)
  heard n _ := h.heard n
  step n _ := h.step n
  some_answer := e.some_answer
  hermitian A hA := (e.not_below A hA).isHermitian
  opposite := e.opposite
  enough := e.enough

theorem Keeps.mul {V W : Mat N n} (hV : Keeps K V) (hW : Keeps K W) : Keeps K (V * W) := by
  intro R hR
  have := hV _ (hW R hR)
  simpa [conjTranspose_mul, Matrix.mul_assoc] using this

theorem keeps_one : Keeps K (1 : Mat N n) := by
  intro R hR; simpa using hR

theorem Keeps.pow {W : Mat N n} (hW : Keeps K W) (k : ℕ) : Keeps K (W ^ k) := by
  induction k with
  | zero => simpa using keeps_one
  | succ k ih => rw [pow_succ]; exact ih.mul hW

theorem half_conj (i j : Fin n) :
    (halfAt i j : Mat N n)ᴴ = ((1 - I) / 2) • (1 : Mat N n) + ((1 + I) / 2) • swapAt i j := by
  have h1 : star ((1 + I) / 2 : ℂ) = (1 - I) / 2 := by
    simp [Complex.ext_iff]
  have h2 : star ((1 - I) / 2 : ℂ) = (1 + I) / 2 := by
    simp
  rw [halfAt, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, swap_conj,
    conjTranspose_one, h1, h2]

/-- Three times half the trade is half the trade backwards. -/
theorem half_three (i j : Fin n) :
    (halfAt i j * halfAt i j * halfAt i j : Mat N n) = (halfAt i j)ᴴ := by
  rw [half_conj]
  have h := swap_mul_swap (N := N) i j
  simp only [halfAt, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, h]
  match_scalars <;> ring_nf <;> simp [I_pow_three] <;> ring

variable {m : ℕ}

theorem keeps_half (h : Needed m F K) (hn : n ≤ m) {i j : Fin n} (hij : i ≠ j) :
    Keeps K (halfAt i j : Mat N n) :=
  fun R hR => h.step n hn R hR i j hij

theorem keeps_half_back (h : Needed m F K) (hn : n ≤ m) {i j : Fin n} (hij : i ≠ j) :
    Keeps K (halfAt i j : Mat N n)ᴴ := by
  rw [← half_three]
  exact ((keeps_half h hn hij).mul (keeps_half h hn hij)).mul (keeps_half h hn hij)

/-- The turn of the things at `a`, `b` and `c` by the angle `θ`. -/
noncomputable def turnBy (a b c : Fin n) (θ : ℝ) : Mat N n :=
  turn (swapAt a b) (swapAt a c) (Real.cos θ : ℂ) ((Real.sin θ * (2 / √15) : ℝ) : ℂ)

theorem turnBy_add {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (θ φ : ℝ) :
    (turnBy a b c (θ + φ) : Mat N n) = turnBy a b c θ * turnBy a b c φ := by
  rw [turnBy, turnBy, turnBy, (trades hab hac hbc).turn_mul_turn]
  have h15 : (√15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h0 : (√15 : ℝ) ≠ 0 := by positivity
  congr 1
  · rw [Real.cos_add]
    have : Real.sin θ * Real.sin φ =
        15 / 4 * (Real.sin θ * (2 / √15) * (Real.sin φ * (2 / √15))) := by
      field_simp; rw [h15]; ring
    rw [this]; push_cast; ring
  · rw [Real.sin_add]; push_cast; ring

theorem turnBy_zero (a b c : Fin n) : (turnBy a b c 0 : Mat N n) = 1 := by
  simp [turnBy, turn_none]

theorem turnBy_full (a b c : Fin n) (θ : ℝ) (h : Real.cos θ = 1) (h' : Real.sin θ = 0) :
    (turnBy a b c θ : Mat N n) = 1 := by
  simp [turnBy, h, h', turn_none]

theorem sin_angle : Real.sin angle * (2 / √15) = 1 / 2 := by
  have h15 : (√15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h0 : (√15 : ℝ) ≠ 0 := by positivity
  have h1 : Real.sin angle = √15 / 4 := by
    rw [angle, Real.sin_arccos]
    have : (1 : ℝ) - (1 / 4) ^ 2 = 15 / 4 ^ 2 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h1]; field_simp; norm_num

theorem turnBy_angle (a b c : Fin n) :
    (turnBy a b c angle : Mat N n) = halfAt a b * (halfAt a c)ᴴ := by
  rw [half_conj, halfAt, half_and_back, turnBy, cos_angle, sin_angle]
  push_cast; rfl

theorem turnBy_back (a b c : Fin n) (θ : ℝ) :
    (turnBy a b c (-θ) : Mat N n) = turnBy a c b θ := by
  simp only [turnBy, turn, part, way, Real.cos_neg, Real.sin_neg]
  push_cast
  module

theorem continuous_turnBy (a b c : Fin n) :
    Continuous fun θ : ℝ => (turnBy a b c θ : Mat N n) := by
  unfold turnBy turn
  fun_prop

/-- **Small turns.** Let the cones and the answers be as in `Needed` for up to `m` things, and
take up to `m` things. Then the turn of any three different ones of them by any real angle leads
from ways to ways, however small the angle is. -/
theorem keeps_turn (h : Needed m F K) (hn : n ≤ m) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (θ : ℝ) : Keeps K (turnBy a b c θ : Mat N n) := by
  have hsub : ∀ θ ∈ AddSubgroup.closure {angle, 2 * Real.pi},
      Keeps K (turnBy a b c θ : Mat N n) ∧ Keeps K (turnBy a b c (-θ) : Mat N n) := by
    intro θ hθ
    induction hθ using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · rw [turnBy_back, turnBy_angle, turnBy_angle]
        exact ⟨(keeps_half h hn hab).mul (keeps_half_back h hn hac),
          (keeps_half h hn hac).mul (keeps_half_back h hn hab)⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [turnBy_full a b c _ (by simp) (by simp), turnBy_full a b c _ (by simp) (by simp)]
        exact ⟨keeps_one, keeps_one⟩
    | zero => simp only [neg_zero, turnBy_zero]; exact ⟨keeps_one, keeps_one⟩
    | add x y _ _ hx hy =>
      rw [neg_add, turnBy_add hab hac hbc, turnBy_add hab hac hbc]
      exact ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩
    | neg x _ hx => rw [neg_neg]; exact ⟨hx.2, hx.1⟩
  have hclosed : IsClosed {θ : ℝ | Keeps K (turnBy a b c θ : Mat N n)} := by
    have : {θ : ℝ | Keeps K (turnBy a b c θ : Mat N n)} =
        ⋂ R ∈ K n, {θ : ℝ | turnBy a b c θ * R * (turnBy a b c θ)ᴴ ∈ K n} := by
      ext θ; simp [Keeps]
    rw [this]
    refine isClosed_biInter fun R _ => (h.closed n hn).preimage ?_
    have := continuous_turnBy (N := N) a b c
    fun_prop
  have hdense := dense_addSubgroupClosure_pair_iff.mpr irrational_angle
  have : closure (AddSubgroup.closure {angle, 2 * Real.pi} : Set ℝ) ⊆
      {θ : ℝ | Keeps K (turnBy a b c θ : Mat N n)} :=
    hclosed.closure_subset_iff.mpr fun θ hθ => (hsub θ hθ).1
  rw [hdense.closure_eq] at this
  exact this (Set.mem_univ θ)

end HalfATrade.AnyNumber.FromList
