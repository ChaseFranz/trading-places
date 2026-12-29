import TradingPlaces.Proof.ThreeDemandsGroupsKept

/-!
# Three demands: no mean of rows of half trades halves the trade of two pairs (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This file is on matrices only. Four things make two pairs: the first two, and the last two.

What is proved here, in plain words:

* `no_kept_turn`: no matrix of the kind that steps of single things keep is a half of the trade of
  the two pairs, in none of the two ways in which this trade can be halved.
* `no_mean_is_half`: and no rule that is a mean of turns by such matrices is one: if it did the
  trade when done twice, and left alone what the trade leaves alone, it would be a single turn.
-/

namespace HalfATrade

open Matrix Complex AnyNumber Pairs

namespace Three

variable {N : ℕ}

/-- The trade of the two pairs does nothing to who is with whom. -/
theorem trade_whoWithWhom (hN : 2 ≤ N) :
    tradeOfPairs N * columns hN whoWithWhom = columns hN whoWithWhom := by
  ext k x
  rw [trade_mul_any]
  exact columns_move hN (P := whoWithWhom) (σ := pairsPlaces) (π := id) pairsPlaces_twice
    (by decide) (by decide) k x

/-- And it takes the one of the four with the mark to the thing with which it trades. -/
theorem trade_oneOfFour (hN : 2 ≤ N) (k : Fin 4 → Fin N) (x : Fin 4) :
    (tradeOfPairs N * columns hN oneOfFour) k x = columns hN oneOfFour k (pairsPlaces x) := by
  rw [trade_mul_any]
  exact columns_move hN (P := oneOfFour) (σ := pairsPlaces) (π := pairsPlaces) pairsPlaces_twice
    (by decide) (by decide) k x

/-- **No matrix that keeps what steps of single things keep is a half of the trade of two pairs.**
Conditions: there are two levels or more; `A` is of the kind `keptBySteps`; `A` done twice is the
trade of the two pairs; and what the trade leaves alone, a turn by `A` leaves alone, too. This
cannot be. -/
theorem no_kept_turn (hN : 2 ≤ N) {A : Mat N 4} (hA : A ∈ keptBySteps hN)
    (h2 : A * A = tradeOfPairs N)
    (h3 : ∀ X, tradeOfPairs N * X * tradeOfPairs N = X → A * X * Aᴴ = X) : False := by
  obtain ⟨-, hz, hd⟩ := hA
  obtain ⟨w, hw, hAw⟩ := half_of_pairs_trade hN h2 hz h3
  -- on who is with whom it does nothing
  have h4 : A * columns hN whoWithWhom =
      columns hN whoWithWhom * (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [hAw, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trade_whoWithWhom, Matrix.one_mul,
      Matrix.mul_one, ← add_smul, show (1 + w) / 2 + (1 - w) / 2 = 1 by ring, one_smul]
  -- on the rows with one of the four it has the determinant minus one
  let M : Matrix (Fin 4) (Fin 4) ℂ := !![(1 + w) / 2, 0, (1 - w) / 2, 0; 0, (1 + w) / 2, 0,
    (1 - w) / 2; (1 - w) / 2, 0, (1 + w) / 2, 0; 0, (1 - w) / 2, 0, (1 + w) / 2]
  have h5 : A * columns hN oneOfFour = columns hN oneOfFour * M := by
    ext k x
    rw [hAw, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, trade_oneOfFour, Matrix.mul_apply, Fin.sum_univ_four,
      smul_eq_mul, smul_eq_mul]
    fin_cases x
    · change _ + _ * columns hN oneOfFour k 2 = _
      simp [M]
      ring
    · change _ + _ * columns hN oneOfFour k 3 = _
      simp [M]
      ring
    · change _ + _ * columns hN oneOfFour k 0 = _
      simp [M]
      ring
    · change _ + _ * columns hN oneOfFour k 1 = _
      simp [M]
      ring
  have h6 : M.det = -1 := by
    have h7 : M.det = w * w := by
      simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [h7, hw]
  rw [onFew_of hN oneMark_own h5, onFew_of hN pairMark_own h4, h6, Matrix.det_one] at hd
  norm_num at hd

/-- **No mean of turns by such matrices halves the trade of two pairs.** Conditions: there are two
levels or more, and the rule `t` is a mean of turns by matrices of the kind `keptBySteps`. Then it
is not so that `t` done twice is the trade of the two pairs while `t` leaves alone whatever this
trade leaves alone. -/
theorem no_mean_is_half (hN : 2 ≤ N) {t : LinearRule (Fin 4 → Fin N)}
    (ht : t ∈ convexHull ℝ (turnRule '' keptBySteps hN))
    (h1 : ∀ X, ruled t (ruled t X) = tradeOfPairs N * X * tradeOfPairs N)
    (h2 : ∀ X, tradeOfPairs N * X * tradeOfPairs N = X → ruled t X = X) : False := by
  obtain ⟨A, hA, h3, h4⟩ := single_turn (K := keptBySteps hN) (z := allFirst hN)
    (fun U hU => ⟨hU.1, hU.2.1⟩) (trade_unitary N)
    (by rw [trade_first, Matrix.one_apply_eq]) ht (by rw [trade_conj]; exact h1)
  exact no_kept_turn hN hA h4 fun X hX => by rw [← h3, h2 X hX]

end Three

end HalfATrade
