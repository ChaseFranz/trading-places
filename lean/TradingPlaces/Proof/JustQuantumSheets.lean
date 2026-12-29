import TradingPlaces.Proof.HalfATradeJoint
import TradingPlaces.Proof.JustQuantumJoint
import TradingPlaces.Proof.JustQuantumWords

/-!
# Just the quantum things: one more joint of the proof (part 2)

This file holds no proof. `CoreOfSheets` lies between `CoreOfLists` (the claim for cones and pairs, in the
terms of the field) and the words of chance (`JustQuantumWords.lean`). It speaks of a body `S` of leanings
and of a linear map `T` of sheets, as `HalfATradeJoint.lean` does, but `S` need not hold `-X` with `X`.
-/

namespace HalfATrade

open Matrix
open Levels
open scoped Kronecker

/-- The matrix that belongs to *not asked* (the matrix one) and to a question (yes less no). -/
def yesLessNo {Q : Type*} {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    Option Q → Matrix (Fin N) (Fin N) ℂ
  | none => 1
  | some q => (2 : ℂ) • E q - 1

/-- The sheet that a matrix of pairs gives. -/
def sheetOf {Q : Type*} {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Option Q → Option Q → ℝ :=
  fun i j => (R * (yesLessNo E i ⊗ₖ yesLessNo E j)).trace.re

/-- **The third joint.** `S` is a body of leanings: convex, compact, with inner points, and no leaning is
above one. `T` is a linear map of all sheets. Done twice it is the trade; it leaves two that are alike as
they are; and after it the one is still a thing when the other has answered: no rule that is not below
nought on `S` goes below nought. Then there are quantum things with `N` levels, `N` from two on, and a full
list of questions for them, such that `S` is what density matrices give, the rim counted in, and `T` turns
the matrix of pairs by half the trade. -/
def CoreOfSheets : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (S : Set (Q → ℝ))
    (T : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)),
    Convex ℝ S → IsCompact S → (interior S).Nonempty → (∀ X ∈ S, ∀ q, |X q| ≤ 1) →
    (∀ F i j, T (T F) i j = F j i) →
    (∀ X ∈ S, T (fun i j => row X i * row X j) = fun i j => row X i * row X j) →
    (∀ X ∈ S, ∀ Y ∈ S, ∀ e : Option Q → ℝ, (∀ Z ∈ S, 0 ≤ ofRow e (row Z)) → ∀ q, ∀ b : ℝ,
      b = 1 ∨ b = -1 → 0 ≤ ofSheet (T (fun i j => row X i * row Y j)) e (twiceTheChance q b)) →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      S = {X | ∃ r, Density r ∧ ∀ q, X q = (r * yesLessNo E (some q)).trace.re} ∧
      ∀ F : Option Q → Option Q → ℝ, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
        R.IsHermitian ∧ sheetOf E R = F ∧
        sheetOf E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = T F

end HalfATrade
