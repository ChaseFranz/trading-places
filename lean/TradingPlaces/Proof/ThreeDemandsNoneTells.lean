import TradingPlaces.Proof.ThreeDemandsNoneRows
import TradingPlaces.Proof.FourDemandsWorldsSure

/-!
# Three demands: lists that tell all, and dice (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

**What is proved here.**

* `fullList_of_tellsAll`: a finite list of questions for quantum things that tells all is a full
  list if it has one question at least and if for each question there are two ways of a quantum
  thing that differ in this question alone. (In a list that tells all some questions may be told by
  the others. In a full list none is.)
* `faces_not_told`: let a die show any of its faces for sure. Whatever list of questions for quantum
  things tells all, with whatever number of levels, not all of these ways are ways of a quantum
  thing that is asked this list. (The die has two faces or more and is asked for each face but the
  last whether it is this one.)

**The way, in plain words.** Let a sum of multiples of the matrix one and of the matrices of the
list be nought. Then the same sum of the number one and of the chances of yes is nought in each way
of a quantum thing. Take it for two ways that differ in one question alone: the factor of this
question has to be nought. So all factors are nought, and the list is full. And a quantum thing that
is asked a full list is never sure of all its answers.
-/

namespace HalfATrade
namespace Three.LeftOut

open Matrix Levels AnyNumber Gather
open scoped ComplexOrder

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- A quantum thing answers by chance, also if some of the questions are told by the others. -/
theorem told_by_chance (hE : TellsAll E) {r : Matrix (Fin N) (Fin N) ℂ} (hr : Density r) :
    ChancesOfOne (chances E r) where
  not_below q a := (Complex.nonneg_iff.mp (trace_mul_nonneg hr.not_below (hE.not_below q a))).1
  add_up q := by
    simp only [chances]
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, answer_sum, Matrix.mul_one,
      hr.trace_one, Complex.one_re]

/-- **When a list that tells all is full.** Take a finite list of questions, one at least, for
quantum things with `N` levels. If it tells all, and if for each question there are two ways of such
a thing that differ in this question alone, then the list is full: no question is told by the
others. -/
theorem fullList_of_tellsAll [Finite Q] [Nonempty Q] (hE : TellsAll E)
    (h : ∀ q, ∃ x ∈ quantumWays E, ∃ y ∈ quantumWays E, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p) :
    FullList E where
  not_below := hE.not_below
  enough := hE.enough
  apart := by
    classical
    have := Fintype.ofFinite Q
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- the same sum of the chances of yes is nought
    have key : ∀ r, Density r → c none + ∑ q, c (some q) * (chances E r q true : ℂ) = 0 := by
      intro r hr
      have h1 := congrArg (fun X => (r * X).trace) hc
      simp only [Fintype.sum_option, withOne, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, hr.trace_one,
        smul_eq_mul, mul_one, Matrix.mul_zero, Matrix.trace_zero] at h1
      rw [← h1]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      exact ofReal_trace_mul hr.not_below.isHermitian (hE.not_below q true).isHermitian
    have hsome : ∀ q, c (some q) = 0 := by
      intro q
      obtain ⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, hne, hsame⟩ := h q
      have h1 : ∑ p, c (some p) * ((chances E r p true : ℂ) - chances E s p true) = 0 := by
        have a1 := key r hr
        have a2 := key s hs
        simp only [mul_sub, Finset.sum_sub_distrib]
        linear_combination a1 - a2
      rw [Finset.sum_eq_single q (fun p _ hp => by rw [hsame p hp, sub_self, mul_zero])
        (fun hq => absurd (Finset.mem_univ q) hq)] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · refine absurd (funext fun a => ?_) hne
        have h3 : chances E r q true = chances E s q true := by exact_mod_cast sub_eq_zero.mp h2
        have h4 := (told_by_chance hE hr).add_up q
        have h5 := (told_by_chance hE hs).add_up q
        cases a
        · linarith
        · exact h3
    obtain ⟨q⟩ := ‹Nonempty Q›
    obtain ⟨_, ⟨r, hr, rfl⟩, -⟩ := h q
    have h1 := key r hr
    simp only [hsome, zero_mul, Finset.sum_const_zero, add_zero] at h1
    intro o
    cases o with
    | none => exact h1
    | some q => exact hsome q

/-! ## Dice -/

section Dice

variable {d : ℕ}

/-- If a die can show any of its faces for sure, a single thing can be in more than one way. -/
theorem faces_more_than_one {W : Beginning (Fin (d + 1))}
    (h : ∀ k, CanComeAbout W 1 (rowOfOne (faceUp k))) : MoreThanOneWay W := by
  refine ⟨_, _, h (0 : Fin (d + 1)).castSucc, h (Fin.last (d + 1)), fun e => ?_⟩
  exact (faces_differ (0 : Fin (d + 1))).1 (congrFun (congrArg byItself e) 0)

/-- **Dice are not told by quantum things.** Let each sure face of a die with `d + 2` faces be a way
in which a single thing can come about. Then there are no number of levels and no list of questions
for quantum things that tells all such that each way in which a single thing can come about is a way
of a quantum thing that is asked this list. (The die is asked for each face but the last whether it
is this one.) -/
theorem faces_not_told {W : Beginning (Fin (d + 1))}
    (h : ∀ k, CanComeAbout W 1 (rowOfOne (faceUp k))) :
    ¬∃ (N : ℕ) (E : Fin (d + 1) → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧
      ∀ w, CanComeAbout W 1 w → byItself w ∈ quantumWays E := by
  rintro ⟨N, E, hE, hW⟩
  have h1 : ∀ k, faceUp k ∈ quantumWays E := fun k => hW _ (h k)
  have h2 : FullList E := fullList_of_tellsAll hE fun q =>
    ⟨_, h1 q.castSucc, _, h1 (Fin.last (d + 1)), (faces_differ q).1, (faces_differ q).2⟩
  refine sure_not_quantum h2 (fun q => ?_) (h1 0)
  rw [faceUp_yes]
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

end Dice

end Three.LeftOut
end HalfATrade
