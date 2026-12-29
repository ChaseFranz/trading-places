import TradingPlaces.Proof.FourDemandsWorldsDice
import TradingPlaces.Proof.JustQuantumWords
import TradingPlaces.Proof.ThingsNeverTheSame

/-!
# Four demands: a quantum thing is never sure of all its answers (part 5)

**What is proved here.**

* `not_all_sure`: take a quantum thing that is asked a full list of questions, one at least. In no
  density matrix is each answer sure: there is always a question of the list whose yes has a
  chance that is neither nought nor one.
* `sure_not_quantum`: so a way in which each answer is sure is no way of a quantum thing asked a
  full list of questions, with any number of levels.
* `faces_not_quantum`: so no kind of thing that can show a face of a die for sure has only ways of
  quantum things.

**The way, in plain words.** Let `r` be a density matrix in which each answer is sure. If the yes
to `q` has the chance nought, then `r` times the matrix of `q` is nought. If the chance is one,
then `r` times this matrix is `r`. All matrices are made of the matrix one and the matrices of the
list. So `r` times any matrix is a multiple of `r`. With two levels or more this cannot be, since
one can move a column of `r` to another place. With one level there is no question in a full list.
-/

namespace HalfATrade

open Matrix Levels
open scoped ComplexOrder

variable {Q : Type*} [Nonempty Q]

/-- **Never sure of all.** Take a quantum thing with finitely many levels that is asked a full
list of questions, one at least. In each density matrix there is a question of the list to which
the chance of yes is neither nought nor one. -/
theorem not_all_sure {m : Type*} [Fintype m] [DecidableEq m] {E : Q → Matrix m m ℂ}
    (hE : FullList E) {r : Matrix m m ℂ} (hr : Density r) :
    ∃ q, chances E r q true ≠ 0 ∧ chances E r q true ≠ 1 := by
  by_contra h
  push Not at h
  -- an answer with the chance nought is nought together with `r`
  have key : ∀ q a, chances E r q a = 0 → r * answer E q a = 0 := by
    intro q a h0
    refine PairsCanBe.mul_eq_zero_of_trace hr.not_below (hE.not_below q a) ?_
    rw [← ofReal_trace_mul hr.not_below.isHermitian (hE.not_below q a).isHermitian]
    exact Complex.ofReal_eq_zero.mpr h0
  have h1 : ∀ q, ∃ c : ℂ, r * E q = c • r := by
    intro q
    by_cases h0 : chances E r q true = 0
    · exact ⟨0, by rw [zero_smul]; exact key q true h0⟩
    · have h2 : chances E r q false = 0 := by
        have h3 := (chances_of_one hE hr).add_up q
        rw [h q h0] at h3
        linarith
      have h3 := key q false h2
      rw [answer, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h3
      exact ⟨1, by rw [one_smul, ← h3]⟩
  -- so `r` times any matrix is a multiple of `r`
  have h4 : ∀ X : Matrix m m ℂ, ∃ c : ℂ, r * X = c • r := by
    intro X
    have hX : X ∈ Submodule.span ℂ (Set.range (withOne E)) := hE.enough trivial
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨o, rfl⟩ := hx
      cases o with
      | none => exact ⟨1, by rw [withOne, Matrix.mul_one, one_smul]⟩
      | some q => exact h1 q
    | zero => exact ⟨0, by rw [Matrix.mul_zero, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨e, he⟩ := hy
      exact ⟨c + e, by rw [Matrix.mul_add, hc, he, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨a * c, by rw [Matrix.mul_smul, hc, smul_smul]⟩
  -- so there is one level only
  obtain ⟨i, j, hij⟩ : ∃ i j, r i j ≠ 0 := by
    by_contra h5
    push Not at h5
    have h6 := hr.trace_one
    rw [show r = 0 from Matrix.ext h5, Matrix.trace_zero] at h6
    exact zero_ne_one h6
  have h5 : ∀ k, k = j := by
    intro k
    by_contra hk
    obtain ⟨c, hc⟩ := h4 (Matrix.single j k 1)
    have a1 := congrFun (congrFun hc i) j
    have a2 := congrFun (congrFun hc i) k
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hk), Matrix.smul_apply, smul_eq_mul] at a1
    rw [Matrix.mul_single_apply_same, mul_one, Matrix.smul_apply, smul_eq_mul] at a2
    rcases mul_eq_zero.mp a1.symm with h6 | h6
    · rw [h6, zero_mul] at a2
      exact hij a2
    · exact hij h6
  -- and so no question
  have hf : Finite (Option Q) := Module.Finite.finite_basis (Module.Basis.mk hE.apart hE.enough)
  have hf' : Finite Q := Finite.of_injective some (Option.some_injective Q)
  have := Fintype.ofFinite Q
  have h6 := hE.card_add_one
  rw [Fintype.card_eq_one_iff.mpr ⟨j, h5⟩] at h6
  have h7 : 0 < Fintype.card Q := Fintype.card_pos
  omega

/-- **Where each answer is sure, there is no quantum thing.** If each yes has the chance nought or
one, for a list of questions, one at least, then this is no way of a quantum thing that is asked a
full list of questions, with any number of levels. -/
theorem sure_not_quantum {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) {x : Way Q}
    (hx : ∀ q, x q true = 0 ∨ x q true = 1) : x ∉ quantumWays E := by
  rintro ⟨r, hr, rfl⟩
  obtain ⟨q, h0, h1⟩ := not_all_sure hE hr
  exact (hx q).elim h0 h1

/-- **No die is a quantum thing.** If a kind of thing can be in the way of a die that shows one of
its faces for sure, then its ways are not among those of a quantum thing that is asked a full list
of questions, with any number of levels. (The die has two faces or more and is asked for each face
but the last.) -/
theorem faces_not_quantum {d : ℕ} {K : KindOfThing (Fin (d + 1))} {k : Fin (d + 2)}
    (h : faceUp k ∈ K.ways) :
    ¬∃ (N : ℕ) (E : Fin (d + 1) → Matrix (Fin N) (Fin N) ℂ),
      FullList E ∧ K.ways ⊆ quantumWays E := by
  rintro ⟨N, E, hE, hK⟩
  refine sure_not_quantum hE (fun q => ?_) (hK h)
  rw [faceUp_yes]
  by_cases h1 : k = q.castSucc
  · exact .inr (ite_eq_left h1)
  · exact .inl (ite_eq_right h1)

end HalfATrade
