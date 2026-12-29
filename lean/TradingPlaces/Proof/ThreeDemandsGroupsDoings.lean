import TradingPlaces.Proof.ThreeDemandsJustBack
import TradingPlaces.Proof.ThreeDemandsGroupsNoMean
import TradingPlaces.Proof.ThreeDemandsGroupsOwnWords

/-!
# Three demands: what four things do among themselves, in matrices (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

What is proved here, in plain words:

* `among_rule`: let a step be half the trade of quantum things. Whatever four things do among
  themselves, by steps of any two of them and by tosses, does to the matrix that they are in what a
  mean of turns by rows of half trades does (`Pairs.inRow`).

The way: a step after such a mean is the mean of the turns with one half trade more, and a toss
between two means is a mean.
-/

namespace HalfATrade

open Matrix Levels AnyNumber Pairs
open scoped ComplexOrder

namespace Three

/-! ## A rule, and then a turn -/

section Then

variable {I : Type*} [Fintype I]

theorem ruled_eq (t : LinearRule I) (X : Matrix I I ℂ) :
    ruled t X = ∑ k, ∑ l, X k l • (Matrix.of (t k l) : Matrix I I ℂ) := by
  ext p q
  simp only [ruled, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **First the rule, then a turn by `U`.** This goes along with sums and multiples of the rule. -/
def thenTurn (U : Matrix I I ℂ) : LinearRule I →ₗ[ℝ] LinearRule I where
  toFun t := fun k l p q => (U * (Matrix.of (t k l) : Matrix I I ℂ) * Uᴴ) p q
  map_add' t s := by
    funext k l p q
    have h : (Matrix.of ((t + s) k l) : Matrix I I ℂ) = Matrix.of (t k l) + Matrix.of (s k l) := rfl
    rw [h, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c t := by
    funext k l p q
    have h : (Matrix.of ((c • t) k l) : Matrix I I ℂ) = c • Matrix.of (t k l) := rfl
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem of_thenTurn (U : Matrix I I ℂ) (t : LinearRule I) (k l : I) :
    (Matrix.of (thenTurn U t k l) : Matrix I I ℂ) = U * Matrix.of (t k l) * Uᴴ := rfl

theorem ruled_thenTurn (U : Matrix I I ℂ) (t : LinearRule I) (X : Matrix I I ℂ) :
    ruled (thenTurn U t) X = U * ruled t X * Uᴴ := by
  rw [ruled_eq, ruled_eq]
  simp only [of_thenTurn, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem of_turnRule [DecidableEq I] (V : Matrix I I ℂ) (k l : I) :
    (Matrix.of (turnRule V k l) : Matrix I I ℂ) = V * Matrix.single k l 1 * Vᴴ := by
  rw [EverySize.turn_single]
  rfl

theorem thenTurn_turnRule [DecidableEq I] (U V : Matrix I I ℂ) :
    thenTurn U (turnRule V) = turnRule (U * V) := by
  funext k l
  apply (Matrix.of (m := I) (n := I) (α := ℂ)).injective
  rw [of_thenTurn, of_turnRule, of_turnRule, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Then

/-! ## What four things do among themselves -/

section Among

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}

/-- The products of half trades of any two of the four things. -/
def rowsOfHalves (N : ℕ) : Set (Mat N 4) :=
  {U | ∃ l : List (Fin 4 × Fin 4), (∀ p ∈ l, p.1 ≠ p.2) ∧ inRow N l = U}

/-- **What four things do among themselves is a mean of turns by rows of half trades.** Conditions:
no matrix of an answer is below nought, and a step is half the trade. Then for each doing of the
four among themselves there is a mean of such turns that tells what it does to the matrix the four
are in. -/
theorem among_rule (hE : NotBelow E) (hT : StepIsHalfTheTrade E W.step) {f : Row Q 4 → Row Q 4}
    (hf : AmongThemselves W 4 f) : ∃ t ∈ convexHull ℝ (turnRule '' rowsOfHalves N),
      ∀ R : Mat N 4, R.IsHermitian →
        (ruled t R).IsHermitian ∧ f (tableOfRow E R) = tableOfRow E (ruled t R) := by
  induction hf with
  | nothing =>
    refine ⟨turnRule 1, subset_convexHull ℝ _ ⟨1, ⟨[], by simp, rfl⟩, rfl⟩, fun R hR => ?_⟩
    rw [ruled_turnRule, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨hR, rfl⟩
  | @step f i j hij _ ih =>
    obtain ⟨t, ht, h1⟩ := ih
    refine ⟨thenTurn (halfAt i j) t, ?_, fun R hR => ?_⟩
    · have h2 : thenTurn (halfAt i j) t ∈
          thenTurn (halfAt i j) '' convexHull ℝ (turnRule '' rowsOfHalves N) := ⟨t, ht, rfl⟩
      rw [LinearMap.image_convexHull] at h2
      refine convexHull_mono ?_ h2
      rintro _ ⟨_, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
      refine ⟨inRow N ((i, j) :: l), ⟨(i, j) :: l, fun p hp => ?_, rfl⟩, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hij
        · exact hl p hp
      · rw [thenTurn_turnRule, inRow, inRow, List.map_cons, List.prod_cons]
    · obtain ⟨h2, h3⟩ := h1 R hR
      rw [ruled_thenTurn]
      refine ⟨isHermitian_mul_mul_conjTranspose _ h2, ?_⟩
      change stepAmong W.step i j (f (tableOfRow E R)) = _
      rw [h3]
      exact Gather.stepAmong_table E _ hij W.step fun y a =>
        hT _ (pairOnce_hermitian hE h2 i j y a)
  | @toss f g c h0 h1 _ _ ihf ihg =>
    obtain ⟨t, ht, h2⟩ := ihf
    obtain ⟨s, hs, h3⟩ := ihg
    refine ⟨c • t + (1 - c) • s, convex_convexHull ℝ _ ht hs h0 (by linarith) (by ring),
      fun R hR => ?_⟩
    obtain ⟨a1, a2⟩ := h2 R hR
    obtain ⟨b1, b2⟩ := h3 R hR
    have h4 : ruled (c • t + (1 - c) • s) R = c • ruled t R + (1 - c) • ruled s R := by
      rw [← ruledBy_apply, map_add, map_smul, map_smul]
      rfl
    rw [h4]
    refine ⟨(a1.smul (IsSelfAdjoint.all c)).add (b1.smul (IsSelfAdjoint.all (1 - c))), ?_⟩
    change tossRow c (f (tableOfRow E R)) (g (tableOfRow E R)) = _
    rw [a2, b2, tableOfRow_toss]

/-- Each row of half trades of two of the four is of the kind that steps of single things keep. -/
theorem rowsOfHalves_kept (hN : 2 ≤ N) : rowsOfHalves N ⊆ keptBySteps hN := by
  rintro _ ⟨l, hl, rfl⟩
  exact inRow_kept hN l hl

end Among

end Three

end HalfATrade
