import TradingPlaces.Proof.AnyNumberWords

/-!
# Any number of things: the joints between the parts of the proof (part 4)

This file holds no proof. It fixes what one part of the proof hands to the next, in terms of matrices, so
that the parts can be worked on side by side. It was saved together with the words.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex
open scoped ComplexOrder

variable {N n : ℕ}

/-- The matrices of `n` things with `N` levels each. -/
abbrev Mat (N n : ℕ) := Matrix (Fin n → Fin N) (Fin n → Fin N) ℂ

/-- `A` is done to the thing at `i`, and nothing to the others. -/
def atPlace (i : Fin n) (A : Matrix (Fin N) (Fin N) ℂ) : Mat N n :=
  Matrix.of fun k l => if ∀ j, j ≠ i → k j = l j then A (k i) (l i) else 0

/-- The matrix that trades the things at `i` and `j`. -/
def swapAt (i j : Fin n) : Mat N n :=
  Matrix.of fun k l => if k = fun m => l (Equiv.swap i j m) then 1 else 0

/-- **Half the trade** of the things at `i` and `j`. -/
noncomputable def halfAt (i j : Fin n) : Mat N n :=
  ((1 + I) / 2) • (1 : Mat N n) + ((1 - I) / 2) • swapAt i j

/-- One more, on its own, at the end. -/
def withOneMore (R : Mat N n) (r : Matrix (Fin N) (Fin N) ℂ) : Mat N (n + 1) :=
  Matrix.of fun k l =>
    R (fun i => k i.castSucc) (fun i => l i.castSucc) * r (k (Fin.last n)) (l (Fin.last n))

/-- What is left for the others once the one at `i` has given the answer with the matrix `A`. -/
def leftOnce (i : Fin (n + 1)) (R : Mat N (n + 1)) (A : Matrix (Fin N) (Fin N) ℂ) : Mat N n :=
  Matrix.of fun k l => ∑ a, ∑ b, R (Fin.insertNth (α := fun _ => Fin N) i a k)
    (Fin.insertNth (α := fun _ => Fin N) i b l) * A b a

/-- **Cones for any number of things.** `K n` is meant to hold the ways in which `n` things can be
together, sizes and the rim counted in. `F` holds the matrices of the answers that can be heard. -/
structure Cones (F : Set (Matrix (Fin N) (Fin N) ℂ)) (K : (n : ℕ) → Set (Mat N n)) : Prop where
  hermitian : ∀ n, ∀ R ∈ K n, R.IsHermitian
  closed : ∀ n, IsClosed (K n)
  add : ∀ n, ∀ R ∈ K n, ∀ S ∈ K n, R + S ∈ K n
  size : ∀ n, ∀ R ∈ K n, ∀ t : ℝ, 0 ≤ t → t • R ∈ K n
  none_there : ∀ R, R ∈ K 0 ↔ R.PosSemidef
  one_there : ∀ R, R ∈ K 1 ↔ R.PosSemidef
  alone : ∀ n, ∀ R ∈ K n, ∀ r : Matrix (Fin N) (Fin N) ℂ, r.PosSemidef →
    withOneMore R r ∈ K (n + 1)
  heard : ∀ n, ∀ R ∈ K (n + 1), ∀ i, ∀ A ∈ F, leftOnce i R A ∈ K n
  step : ∀ n, ∀ R ∈ K n, ∀ i j, i ≠ j → halfAt i j * R * (halfAt i j)ᴴ ∈ K n

/-- **Enough answers.** There is an answer that can be heard. None is below nought. With each answer
the opposite one can be heard. And all matrices are made of them. -/
structure EnoughAnswers (F : Set (Matrix (Fin N) (Fin N) ℂ)) : Prop where
  some_answer : F.Nonempty
  not_below : ∀ A ∈ F, A.PosSemidef
  opposite : ∀ A ∈ F, 1 - A ∈ F
  enough : ⊤ ≤ Submodule.span ℂ F

/-- **One hand by itself.** What is done to one thing alone, by a matrix that adds a multiple of one row to
another, leads from ways to ways, whatever else there is. -/
def OneHand (K : (n : ℕ) → Set (Mat N n)) : Prop :=
  ∀ n, ∀ R ∈ K n, ∀ (i : Fin n) (a b : Fin N), a ≠ b → ∀ s : ℂ,
    atPlace i (transvection a b s) * R * (atPlace i (transvection a b s))ᴴ ∈ K n

/-- **Joint 1.** If one may ask whatever one could think of, one hand can do by itself all that `OneHand`
says. -/
def HandWhateverAsked : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (F : Set (Matrix (Fin N) (Fin N) ℂ)) (K : (n : ℕ) → Set (Mat N n)),
    Cones F K → EnoughAnswers F → (∀ A, A.PosSemidef → (1 - A).PosSemidef → A ∈ F) → OneHand K

/-- **Joint 2.** The same from the list alone, because there can be as many further things as one likes. -/
def HandFromTheList : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (F : Set (Matrix (Fin N) (Fin N) ℂ)) (K : (n : ℕ) → Set (Mat N n)),
    Cones F K → EnoughAnswers F → OneHand K

/-- **Joint 3.** One hand by itself and half the trade of any two reach everything: then the ways are all
matrices that are not below nought, and no others. -/
def AllReached : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (F : Set (Matrix (Fin N) (Fin N) ℂ)) (K : (n : ℕ) → Set (Mat N n)),
    Cones F K → EnoughAnswers F → OneHand K → ∀ n R, R ∈ K n ↔ R.PosSemidef

/-- The matrices of the answers to the questions of a list. -/
def listed {Q : Type} (E : Q → Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {A | ∃ q b, Levels.answer E q b = A}

/-- **Joint 4. From the demands to the cones.** If the eight demands are met for any number of things, there
are a number of levels, a full list of questions and cones as above, heard with the answers of the list,
such that the ways of `n` things are tables of Hermitian matrices, those in the cone with the trace one
giving just these ways if the rim is counted in, and such that a step of two is half the trade. If the
others are still such things whatever is asked, then whatever one could think of can be heard. -/
def FromTheDemands : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (M : Many Q), (∀ i, Asked M i) →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, Levels.FullList E ∧
      ∃ K : (n : ℕ) → Set (Mat N n), Cones (listed E) K ∧
        (∀ n, closure (M.rows n) = {w | ∃ R ∈ K n, R.trace = 1 ∧ tableOfRow E R = w}) ∧
        (∀ s ∈ M.two, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian ∧
          Levels.table E R = s ∧
            Levels.table E (Levels.halfSwap (Fin N) * R * (Levels.halfSwap (Fin N))ᴴ) = M.step s) ∧
        (StillWhateverAsked M → Cones {A | A.PosSemidef ∧ (1 - A).PosSemidef} K)

end HalfATrade.AnyNumber
