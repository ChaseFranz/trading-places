import Mathlib

/-!
# Turns made of two trades, and their angle (part 4, the list alone, file 2 of 6)

What is proved: let `S` and `T` be two trades with one place in common, that is `S S = 1`, `T T =
1` and `S T S = T S T`. Half the one and then half the other backwards is a turn whose cosine is
`1 / 4` (`half_and_back`), and turns after each other are again a turn (`Trades.turn_mul_turn`).
The angle with the cosine `1 / 4` is no fraction of a full turn (`irrational_angle`).

The way in plain words: the first part is reckoning with the three rules for `S` and `T`. In the
words of the argument by hand (a note that is not here), with `B = (S T - T S) / 2 - i (S - T)`: `way S T` is `B`, `part S
T` is `-(4 / 15) B B`, and `turn S T c s` is `1 + (c - 1) part + s B`. For the angle: `2 ^ k * 2
cos (k angle)` is an odd whole number for each `k` from one on, and so `cos (k angle)` is never
one.
-/

namespace HalfATrade.AnyNumber.FromList

open Complex

section algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The part of three things on which a turn does something. `S` and `T` stand for two trades. -/
noncomputable def part (S T : A) : A := (1 / 3 : ℂ) • ((2 : ℂ) • 1 - S * T - T * S)

/-- Which way it turns, but for the size. This is `B` in the argument by hand (a note that is not here). -/
noncomputable def way (S T : A) : A := (1 / 2 : ℂ) • (S * T - T * S) - I • (S - T)

/-- The turn: `c` is the cosine, and `s` is the sine over the size `√15 / 2`. -/
noncomputable def turn (S T : A) (c s : ℂ) : A := 1 + (c - 1) • part S T + s • way S T

omit [Algebra ℂ A] in
/-- What holds of two trades that have one place in common. -/
structure Trades (S T : A) : Prop where
  first : S * S = 1
  second : T * T = 1
  both : S * T * S = T * S * T

variable {S T : A}

omit [Algebra ℂ A] in
theorem Trades.rules (h : Trades S T) (X : A) :
    S * (S * X) = X ∧ T * (T * X) = X ∧ T * (S * (T * X)) = S * (T * (S * X)) := by
  refine ⟨by rw [← mul_assoc, h.first, one_mul], by rw [← mul_assoc, h.second, one_mul], ?_⟩
  have := congrArg (· * X) h.both
  simpa [mul_assoc] using this.symm

theorem Trades.part_mul_part (h : Trades S T) : part S T * part S T = part S T := by
  have h1 := h.first
  have h2 := h.second
  have h3 : T * (S * T) = S * (T * S) := by rw [← mul_assoc, ← mul_assoc, h.both]
  have r := h.rules
  simp only [part, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, (r _).1, (r _).2.1,
    (r _).2.2, h1, h2, h3, mul_one, one_mul]
  module

theorem Trades.part_mul_way (h : Trades S T) : part S T * way S T = way S T := by
  have h1 := h.first
  have h2 := h.second
  have h3 : T * (S * T) = S * (T * S) := by rw [← mul_assoc, ← mul_assoc, h.both]
  have r := h.rules
  simp only [part, way, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, (r _).1,
    (r _).2.1, (r _).2.2, h1, h2, h3, mul_one, one_mul]
  module

theorem Trades.way_mul_part (h : Trades S T) : way S T * part S T = way S T := by
  have h1 := h.first
  have h2 := h.second
  have h3 : T * (S * T) = S * (T * S) := by rw [← mul_assoc, ← mul_assoc, h.both]
  have r := h.rules
  simp only [part, way, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, (r _).1,
    (r _).2.1, (r _).2.2, h1, h2, h3, mul_one]
  module

theorem Trades.way_mul_way (h : Trades S T) : way S T * way S T = -(15 / 4 : ℂ) • part S T := by
  have h1 := h.first
  have h2 := h.second
  have h3 : T * (S * T) = S * (T * S) := by rw [← mul_assoc, ← mul_assoc, h.both]
  have r := h.rules
  simp only [part, way, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, (r _).1,
    (r _).2.1, (r _).2.2, h1, h2, h3, mul_one]
  match_scalars <;> first
    | ring1
    | linear_combination (1 : ℂ) * I_sq
    | linear_combination (-1 : ℂ) * I_sq
    | linear_combination (2 : ℂ) * I_sq

/-- Two turns after each other are one turn: cosines and sines go as they do for sums of angles.
-/
theorem Trades.turn_mul_turn (h : Trades S T) (c s d t : ℂ) :
    turn S T c s * turn S T d t = turn S T (c * d - 15 / 4 * (s * t)) (c * t + s * d) := by
  simp only [turn, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    h.part_mul_part, h.part_mul_way, h.way_mul_part, h.way_mul_way]
  module

theorem turn_none : turn S T 1 0 = 1 := by simp [turn]

/-- Half the trade `S` after half the trade `T` backwards is the turn with the cosine `1 / 4`. -/
theorem half_and_back (S T : A) :
    (((1 + I) / 2) • (1 : A) + ((1 - I) / 2) • S) * (((1 - I) / 2) • (1 : A) + ((1 + I) / 2) • T) =
      turn S T (1 / 4) (1 / 2) := by
  simp only [turn, part, way, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring

end algebra

/-! ### No power of the turn but the trivial one is nothing -/

section angle

/-- The angle of the turn: its cosine is `1 / 4`. -/
noncomputable def angle : ℝ := Real.arccos (1 / 4)

theorem cos_angle : Real.cos angle = 1 / 4 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- The numbers `2 ^ k * 2 cos (k angle)` are odd whole numbers for each `k` from one on. (Here
for `k + 1` and `k + 2` at once, as each comes from the two before it.) -/
theorem odd_cosines (k : ℕ) : ∃ a b : ℤ,
    (2 : ℝ) ^ (k + 1) * (2 * Real.cos ((k + 1 : ℕ) * angle)) = a ∧
    (2 : ℝ) ^ (k + 2) * (2 * Real.cos ((k + 2 : ℕ) * angle)) = b ∧ Odd a ∧ Odd b := by
  induction k with
  | zero =>
    refine ⟨1, -7, ?_, ?_, by decide, by decide⟩
    · simp [cos_angle]; norm_num
    · have h : ((0 + 2 : ℕ) : ℝ) * angle = 2 * angle := by norm_num
      rw [h, Real.cos_two_mul, cos_angle]; norm_num
  | succ k ih =>
    obtain ⟨a, b, ha, hb, oa, ob⟩ := ih
    refine ⟨b, b - 4 * a, ?_, ?_, ob, ob.sub_even ⟨2 * a, by ring⟩⟩
    · rw [← hb]
    · have h : Real.cos ((k + 1 + 2 : ℕ) * angle) =
          2 * Real.cos ((k + 2 : ℕ) * angle) * Real.cos angle -
            Real.cos ((k + 1 : ℕ) * angle) := by
        have h1 := Real.cos_add ((k + 2 : ℕ) * angle) angle
        have h2 := Real.cos_sub ((k + 2 : ℕ) * angle) angle
        have h3 : ((k + 1 + 2 : ℕ) : ℝ) * angle = (k + 2 : ℕ) * angle + angle := by
          push_cast; ring
        have h4 : ((k + 1 : ℕ) : ℝ) * angle = (k + 2 : ℕ) * angle - angle := by push_cast; ring
        rw [h3, h4, h1, h2]; ring
      rw [h, cos_angle]; push_cast; rw [← ha, ← hb]; push_cast; ring

/-- **The angle is no fraction of a full turn:** the angle whose cosine is `1 / 4`, over the full
turn, is an irrational number. -/
theorem irrational_angle : Irrational (angle / (2 * Real.pi)) := by
  rintro ⟨q, hq⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have h1 : (q.den : ℝ) * angle = q.num * (2 * Real.pi) := by
    have h2 : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [h2] at hq
    field_simp at hq
    linarith
  have h3 : Real.cos (q.den * angle) = 1 := by rw [h1]; exact Real.cos_int_mul_two_pi _
  obtain ⟨k, hk⟩ : ∃ k, q.den = k + 1 := ⟨q.den - 1, (Nat.succ_pred_eq_of_pos q.den_pos).symm⟩
  obtain ⟨a, _, ha, _, oa, _⟩ := odd_cosines k
  rw [← hk, h3] at ha
  have h4 : ((2 : ℤ) ^ q.den * 2 : ℤ) = a := by
    have : (((2 : ℤ) ^ q.den * 2 : ℤ) : ℝ) = (a : ℝ) := by rw [← ha]; push_cast; ring
    exact_mod_cast this
  rw [← h4] at oa
  exact (Int.not_even_iff_odd.mpr oa) ⟨2 ^ q.den, by ring⟩

end angle

end HalfATrade.AnyNumber.FromList
