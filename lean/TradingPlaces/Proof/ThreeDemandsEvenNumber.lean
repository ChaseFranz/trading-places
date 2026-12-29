import TradingPlaces.Proof.ThreeDemandsLess

/-!
# Any even number of equal steps (part 5)

If an even number of equal steps is the trade, `k + k` of them, and a step leaves alone what a toss
has settled, then `k` steps are half the trade, and the things are quantum things, for any number of
them. (With an odd number the trade itself, done so many times, would do, and coins could do it.)

Written by a hostile reader (AI) of the three demands, and built again here.
-/

set_option linter.deprecated false

namespace HalfATrade.Weak

open AnyNumber Gather Levels Three

variable {Q : Type*}

/-- `k` steps of two among others are `k` times a step of two among others. -/
theorem stepAmong_mul (S T : Both Q →ₗ[ℝ] Both Q) {n : ℕ} {i j : Fin n} (hij : i ≠ j) (w : Row Q n) :
    stepAmong (S * T) i j w = stepAmong S i j (stepAmong T i j w) := by
  funext y a
  have h : theTwoAt (stepAmong T i j w) i j y a = T (theTwoAt w i j y a) := by
    funext p b q d
    have h1 : theTwoAt w i j (Function.update (Function.update y i p) j q) (Function.update (Function.update a i b) j d)
        = theTwoAt w i j y a := by
      rw [theTwoAt_question_other w hij, theTwoAt_answer_other w hij, theTwoAt_question_one, theTwoAt_answer_one]
    show T (theTwoAt w i j (Function.update (Function.update y i p) j q) (Function.update (Function.update a i b) j d)) _ _ _ _ = _
    rw [h1, Function.update_of_ne hij, Function.update_of_ne hij, Function.update_self, Function.update_self,
      Function.update_self, Function.update_self]
  simp only [stepAmong, h]
  rfl

/-- The same things, with `k` steps taken as one, and with all that can come about there from the beginning. -/
def many (W : Beginning Q) (k : ℕ) : Beginning Q := ⟨fun n => {w | CanComeAbout W n w}, W.step ^ k⟩

theorem step_many (W : Beginning Q) (k : ℕ) {n : ℕ} {i j : Fin n} (hij : i ≠ j) {w : Row Q n} (h : CanComeAbout W n w) :
    CanComeAbout W n (stepAmong (W.step ^ k) i j w) := by
  induction k with
  | zero =>
    have e : stepAmong (W.step ^ 0) i j w = w := by
      funext y a
      simp only [stepAmong, pow_zero, Module.End.one_apply, theTwoAt, Function.update_eq_self]
    rw [e]; exact h
  | succ k ih =>
    rw [pow_succ', stepAmong_mul _ _ hij]
    exact .step i j hij ih

/-- With `k` steps taken as one the same can come about. -/
theorem comes_many (W : Beginning Q) (k : ℕ) {n : ℕ} {w : Row Q n} : CanComeAbout (many W k) n w ↔ CanComeAbout W n w := by
  constructor
  · intro h
    induction h with
    | there h => exact h
    | beside _ _ h1 h2 => exact .beside h1 h2
    | step i j hij _ h => exact step_many W k hij h
    | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
    | heard i q b m hm _ hs h => exact .heard i q b m hm h hs
  · exact fun h => .there h

/-- **Any even number of equal steps.** The first demand as before; `k + k` steps are the trade of any two that are each on their own; and
where a toss has settled which is in which way a step changes nothing. Then for any number of things they are quantum things, and `k`
steps are half the trade. -/
theorem even_number_is_enough (Q : Type) [Fintype Q] (W : Beginning Q) (k : ℕ) (d0 : AsksOfAny W 0)
    (d1 : ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      (W.step ^ (k + k)) (onTheirOwn (byItself v) (byItself w)) = onTheirOwn (byItself w) (byItself v))
    (d2 : AsksOfAny W 2) (hm : MoreThanOneWay W) :
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E (W.step ^ k) ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumRows E n := by
  have h : ∀ i, AsksOfAny (many W k) i := by
    intro i
    fin_cases i
    · exact fun n w hw => d0 n w ((comes_many W k).1 hw)
    · intro v w hv hw
      have := d1 v w ((comes_many W k).1 hv) ((comes_many W k).1 hw)
      rw [pow_add, Module.End.mul_apply] at this
      exact this
    · intro v w hv hw
      have h1 := d2 v w ((comes_many W k).1 hv) ((comes_many W k).1 hw)
      have h2 : ∀ m : ℕ, (W.step ^ m) (eitherWay (byItself v) (byItself w)) = eitherWay (byItself v) (byItself w) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Module.End.mul_apply, ih]; exact h1
      exact h2 k
  obtain ⟨v, w, hv, hw, hvw⟩ := hm
  obtain ⟨N, hN, E, h1, h2, h3⟩ := three_demands_are_enough Q (many W k) h
    ⟨v, w, (comes_many W k).2 hv, (comes_many W k).2 hw, hvw⟩
  refine ⟨N, hN, E, h1, h2, fun n => ?_⟩
  rw [← h3 n]
  congr 1
  ext w
  exact (comes_many W k).symm

end HalfATrade.Weak
