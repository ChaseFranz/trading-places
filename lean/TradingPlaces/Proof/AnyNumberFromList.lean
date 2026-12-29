import TradingPlaces.Proof.AnyNumberListSmall

/-!
# One hand by itself, from the list alone (part 4, second joint, file 6 of 6)

What is proved: `HalfATrade.AnyNumber.hand_from_the_list : HandFromTheList`, word for word as in
`AnyNumberJoint.lean`. That is: if the ways of any number of things are cones as in `Cones`, heard
with the answers of a list as in `EnoughAnswers` and with no other answers, then adding a multiple
of one row to another at any one place leads from ways to ways. Beside it: less is enough, and for
`n` things there need never be more than `n + 2` at a time (`one_hand_from_less`).

The way in plain words: the answers of the list may be noisy, but each matrix near to one is made
of them (`heard_near_one`). Let the first helper be sharply in the level `a`, and let `A` be one
plus a little of the matrix that mixes the levels `a` and `b`. By file 5 the phases on `E_aa A`
and on `E_aa` lead from ways to ways. Half a round of each, one after the other, is one plus a
small number times `E_ab`, and nothing else: no noise is left (`keeps_small_row`). Many of these
make any multiple of `E_ab` (`keeps_row`).

Files in the order of reading: `AnyNumberListFlow`, `AnyNumberListTurns`, `AnyNumberListPlaces`,
`AnyNumberListHelpers`, `AnyNumberListSmall`, and this one.
-/

namespace HalfATrade.AnyNumber.FromList

open Matrix Complex Topology
open scoped ComplexOrder

variable {N n m : ℕ} {F : Set (Matrix (Fin N) (Fin N) ℂ)} {K : (n : ℕ) → Set (Mat N n)}

/-- If the cones and the answers are as in `Needed`, then each Hermitian matrix is made of answers
with real numbers in front. -/
theorem real_span (h : Needed m F K) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    H ∈ Submodule.span ℝ F := by
  have key : ∀ X ∈ Submodule.span ℂ F, ∀ c : ℂ, c • X + (c • X)ᴴ ∈ Submodule.span ℝ F := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      intro c
      have h1 : c • X + (c • X)ᴴ = (2 * c.re : ℝ) • X := by
        rw [conjTranspose_smul, (h.hermitian X hX).eq, ← add_smul, ← Complex.coe_smul]
        congr 1
        rw [Complex.star_def, Complex.add_conj]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hX)
    | zero => intro c; simp
    | add X Y _ _ hX hY =>
      intro c
      have h1 : c • (X + Y) + (c • (X + Y))ᴴ = (c • X + (c • X)ᴴ) + (c • Y + (c • Y)ᴴ) := by
        rw [smul_add, conjTranspose_add]; abel
      rw [h1]
      exact Submodule.add_mem _ (hX c) (hY c)
    | smul a X _ hX =>
      intro c
      rw [smul_smul]; exact hX (c * a)
  have h1 := key H (h.enough trivial) (1 / 2)
  have h2 : (1 / 2 : ℂ) • H + ((1 / 2 : ℂ) • H)ᴴ = H := by
    rw [conjTranspose_smul, hH.eq, ← add_smul]
    have : (1 / 2 + star (1 / 2) : ℂ) = 1 := by simp; norm_num
    rw [this, one_smul]
  rwa [h2] at h1

/-- **What is near to one can be heard.** If the cones and the answers are as in `Needed`, then
for each Hermitian matrix `H` there is a size above nought such that `1 + t H` can be heard for
each real number `t` that is no larger, the sign left aside. -/
theorem heard_near_one (h : Needed m F K) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → Heard m K (1 + t • H) := by
  have h1 := heard_one h
  have hmem := real_span h hH
  clear hH
  induction hmem using Submodule.span_induction with
  | mem X hX =>
    refine ⟨1, one_pos, fun t ht => ?_⟩
    rcases le_total 0 t with h0 | h0
    · exact h1.add h ((heard_of_mem h hX).size h h0)
    · rw [abs_of_nonpos h0] at ht
      have h2 : (1 + t • X : Matrix (Fin N) (Fin N) ℂ) = (1 + t) • 1 + (-t) • (1 - X) := by module
      rw [h2]
      exact (h1.size h (by linarith)).add h
        ((heard_of_mem h (h.opposite X hX)).size h (by linarith))
  | zero => exact ⟨1, one_pos, fun t _ => by simpa using h1⟩
  | add X Y _ _ hX hY =>
    obtain ⟨ε, hε, hX⟩ := hX
    obtain ⟨δ, hδ, hY⟩ := hY
    refine ⟨min ε δ / 2, by positivity, fun t ht => ?_⟩
    have h2 : (1 + t • (X + Y) : Matrix (Fin N) (Fin N) ℂ) =
        (1 / 2 : ℝ) • (1 + (2 * t) • X) + (1 / 2 : ℝ) • (1 + (2 * t) • Y) := by module
    have h3 : |2 * t| ≤ min ε δ := by rw [abs_mul, abs_two]; linarith
    rw [h2]
    exact ((hX _ (h3.trans (min_le_left _ _))).size h (by norm_num)).add h
      ((hY _ (h3.trans (min_le_right _ _))).size h (by norm_num))
  | smul a X _ hX =>
    obtain ⟨ε, hε, hX⟩ := hX
    refine ⟨ε / (|a| + 1), by positivity, fun t ht => ?_⟩
    rw [smul_smul]
    refine hX _ ?_
    rw [abs_mul]
    have : |t| * (|a| + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp ht
    nlinarith [abs_nonneg t]

/-! ### Exact doings of one hand -/

theorem atPlace_one (i : Fin n) : atPlace i (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext k l
  have h : k = l ↔ (∀ j, j ≠ i → k j = l j) ∧ k i = l i := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      funext j
      by_cases hj : j = i
      · rw [hj, h2]
      · exact h1 j hj
  simp only [atPlace, Matrix.of_apply, Matrix.one_apply, h]
  split <;> simp_all

theorem atPlace_add (i : Fin n) (A B : Matrix (Fin N) (Fin N) ℂ) :
    atPlace i (A + B) = atPlace i A + atPlace i B := by
  ext k l
  simp only [atPlace, Matrix.of_apply, Matrix.add_apply]
  split <;> simp

theorem atPlace_size (i : Fin n) (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    atPlace i (c • A) = c • atPlace i A := by
  ext k l
  simp only [atPlace, Matrix.of_apply, Matrix.smul_apply]
  split <;> simp

/-- Half a round of the phase on `M` is `1 - 2 M`. -/
theorem phase_half (i : Fin n) (M : Matrix (Fin N) (Fin N) ℂ) :
    phaseOn (atPlace i M) Real.pi = atPlace i (1 + (-2 : ℂ) • M) := by
  have h : cexp (-(Real.pi : ℂ) * I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [phaseOn, h, atPlace_add, atPlace_size, atPlace_one]
  norm_num

/-- **A small row operation of one hand,** built from two half rounds. The cones and the answers
are as in `Needed` for up to `m` things, there are `n` things with `n + 2` at most `m`, `a` and
`b` are two different levels, and `1 + H` can be heard, where `H` has the number `y` in the row
`a` and the column `b`, the conjugate number in the row `b` and the column `a`, and nought
elsewhere. Then adding `-2 y` times the row `b` to the row `a` at the place `i` leads from ways to
ways. -/
theorem keeps_small_row (h : Needed m F K) (hN : N ≠ 0) (hn : n + 2 ≤ m) {a b : Fin N}
    (hab : a ≠ b) {y : ℂ}
    (hy : Heard m K (1 + (Matrix.single a b y + Matrix.single b a (star y)))) (i : Fin n) :
    Keeps K (atPlace i (transvection a b (-2 * y))) := by
  set A : Matrix (Fin N) (Fin N) ℂ := 1 + (Matrix.single a b y + Matrix.single b a (star y)) with hA
  have hr : Alone m K (Matrix.single a a (1 : ℂ)) := fun n hn R hR => h.alone n hn R hR a
  have hrh := (level_not_below a).isHermitian
  have hAh : A.IsHermitian := by
    rw [hA, IsHermitian, conjTranspose_add, conjTranspose_add, conjTranspose_one,
      conjTranspose_single, conjTranspose_single, star_star, add_comm (Matrix.single b a _)]
  have h1 : Matrix.single a a (1 : ℂ) * A = Matrix.single a a 1 + Matrix.single a b y := by
    rw [hA, mul_add, mul_add, mul_one, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hab,
      one_mul, add_zero]
  have h2 : (Matrix.single a a (1 : ℂ) * A).trace = 1 := by
    rw [h1, trace_add, trace_single_eq_same, trace_single_eq_of_ne _ _ _ hab, add_zero]
  have h3 : Matrix.single a a (1 : ℂ) * A * (Matrix.single a a 1 * A) =
      Matrix.single a a 1 * A := by
    rw [h1]
    simp [add_mul, mul_add, single_mul_single_of_ne, hab.symm]
  have k1 := keeps_phase h hN hn hy hAh hr hrh h2 h3 i Real.pi
  have k2 := keeps_phase h hN hn (heard_one h) isHermitian_one hr hrh (by simp) (by simp) i Real.pi
  have k3 := k1.mul k2
  rw [phase_half, phase_half, atPlace_mul, h1] at k3
  convert k3 using 2
  have h4 : Matrix.single a b y * Matrix.single a a (1 : ℂ) = 0 :=
    single_mul_single_of_ne _ _ _ _ hab.symm _
  have h5 : Matrix.single a b (-2 * y) = (-2 : ℂ) • Matrix.single a b y := by
    rw [smul_single, smul_eq_mul]
  simp only [mul_one, mul_add, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
    single_mul_single_same, transvection, h4, h5]
  module

theorem row_pow (i : Fin n) {a b : Fin N} (hab : a ≠ b) (s : ℂ) (k : ℕ) :
    atPlace i (transvection a b s) ^ k = atPlace i (transvection a b (k * s)) := by
  induction k with
  | zero => simp [atPlace_one]
  | succ k ih =>
    rw [pow_succ, ih, atPlace_mul, transvection_mul_transvection_same _ _ hab]
    congr 2; push_cast; ring

/-- **Any row operation of one hand:** many small ones after each other. The cones and the answers
are as in `Needed` for up to `m` things, there are `n` things with `n + 2` at most `m`, `a` and
`b` are two different levels, `s` is any complex number. Then adding `s` times the row `b` to the
row `a` at the place `i` leads from ways to ways. -/
theorem keeps_row (h : Needed m F K) (hN : N ≠ 0) (hn : n + 2 ≤ m) {a b : Fin N} (hab : a ≠ b)
    (s : ℂ) (i : Fin n) : Keeps K (atPlace i (transvection a b s)) := by
  have hH : (Matrix.single a b (-s / 2) + Matrix.single b a (star (-s / 2))).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_single, conjTranspose_single, star_star,
      add_comm]
  obtain ⟨ε, hε, hnear⟩ := heard_near_one h hH
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; simp at hk0
    exact Nat.cast_ne_zero.mpr this
  have h1 := hnear (1 / k) (by
    rw [abs_of_pos (by positivity)]
    exact ((one_div_lt hε hk0).mp hk).le)
  have h2 : (1 / k : ℝ) • (Matrix.single a b (-s / 2) + Matrix.single b a (star (-s / 2))) =
      Matrix.single a b (-s / 2 / k) + Matrix.single b a (star (-s / 2 / k)) := by
    rw [smul_add, smul_single, smul_single, Complex.real_smul, Complex.real_smul]
    congr 2
    · push_cast; ring
    · rw [star_div₀ (-s / 2 : ℂ) (k : ℂ), star_natCast]; push_cast; ring
  rw [h2] at h1
  have h3 := (keeps_small_row h hN hn hab h1 i).pow k
  rw [row_pow i hab] at h3
  have h4 : (k : ℂ) * (-2 * (-s / 2 / k)) = s := by field_simp
  rwa [h4] at h3

/-- **Less is enough, and two further things at a time.** Let the cones and the answers be as in
`Needed` for up to `m` things. It is not asked that the ways are Hermitian, nor what the ways of
none and of one thing are, nor that the answers are not below nought (only that they are
Hermitian), nor that there are two levels. Then for each number `n` of things with `n + 2` at most
`m`: what is done to any one of the `n` things alone by a matrix that adds a multiple of one row
to another row leads from ways to ways. -/
theorem one_hand_from_less (h : Needed m F K) (hn : n + 2 ≤ m) (i : Fin n) (a b : Fin N)
    (hab : a ≠ b) (s : ℂ) : Keeps K (atPlace i (transvection a b s)) :=
  keeps_row h (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt a.2)) hn hab s i

end HalfATrade.AnyNumber.FromList

namespace HalfATrade.AnyNumber

/-- **Joint 2, word for word.** Let there be things with `N` levels, `N` two at least, and for
each number of things a closed cone as in `Cones`, heard with the answers of a list `F` only. Let
the list be as in `EnoughAnswers`: there is an answer, none is below nought, with each answer the
opposite one is there, and all matrices are made of them. Then what is done to any one of the
things alone by a matrix that adds a multiple of one row to another row leads from ways to ways,
whatever else there is. -/
theorem hand_from_the_list : HandFromTheList := fun _ _ _ _ h e n R hR i a b hab s =>
  FromList.one_hand_from_less (FromList.needed h e (n + 2)) le_rfl i a b hab s R hR

/-- Joint 1 comes out, too: if in addition whatever one could think of can be heard, the same
holds. The additional condition is not used. -/
theorem FromList.whatever_asked_too : HandWhateverAsked := fun N hN F K h e _ =>
  hand_from_the_list N hN F K h e

end HalfATrade.AnyNumber
