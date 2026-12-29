import Mathlib.Analysis.Convex.Topology
import TradingPlaces.Proof.HalfATradeWords

/-!
# Two things can trade places in two equal steps: the joint of the proof (part 1)

The proof of claim B is done in two halves. This file holds the sentence at which they meet, and no
proof. The first half shows that a world that meets the nine demands gives a body `S` and a map `J` as
below. The second half shows `Core`: for each such `S` and `J` there are three questions, `S` is a ball
in fitting coordinates, and `J` crosses the differences over.
-/

namespace HalfATrade

variable {Q : Type*}

/-- A one, and then the leanings `X`. -/
def row (X : Q → ℝ) : Option Q → ℝ
  | none => 1
  | some q => X q

/-- What sets two rows apart, as a sheet: `x` here and `y` there, less `y` here and `x` there. -/
def apart (x y : Option Q → ℝ) : Option Q → Option Q → ℝ := fun i j => x i * y j - y i * x j

/-- A sheet is odd if it changes its signs when the two things are traded. -/
def Odd (F : Option Q → Option Q → ℝ) : Prop := ∀ i j, F i j = -F j i

/-- The rule *one less the sum of the `n q` times the leanings*. -/
def lessThan (n : Q → ℝ) : Option Q → ℝ
  | none => 1
  | some q => -n q

/-- The rule that gives twice the chance of the answer `b` to the question `q` (`b = 1` for yes and
`b = -1` for no). -/
def twiceTheChance [DecidableEq Q] (q : Q) (b : ℝ) : Option Q → ℝ
  | none => 1
  | some p => if p = q then b else 0

/-- What a rule gives for a row. -/
def ofRow [Fintype Q] (e x : Option Q → ℝ) : ℝ := ∑ i, e i * x i

/-- What two rules, one for each thing, give for a sheet. -/
def ofSheet [Fintype Q] (F : Option Q → Option Q → ℝ) (e f : Option Q → ℝ) : ℝ :=
  ∑ i, ∑ j, e i * f j * F i j

/-- **The joint.** `S` is a body of leanings: convex, compact, with inner points, and with `X` it holds
`-X`. `J` is a linear map of sheets that takes odd ones to odd ones, and done twice it gives the
opposite of each odd one. No rule that is not below nought on `S` goes below nought for the one, when the
other has given an answer. Then there are three questions, `S` is a ball in fitting coordinates, and in
these `J` crosses the differences over, one way round or the other. -/
def Core : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (S : Set (Q → ℝ))
    (J : (Option Q → Option Q → ℝ) →ₗ[ℝ] (Option Q → Option Q → ℝ)),
    Convex ℝ S → IsCompact S → (interior S).Nonempty → (∀ X ∈ S, -X ∈ S) →
    (∀ F, Odd F → Odd (J F)) → (∀ F, Odd F → J (J F) = -F) →
    (∀ X ∈ S, ∀ Y ∈ S, ∀ n : Q → ℝ, (∀ Z ∈ S, ∑ q, n q * Z q ≤ 1) → ∀ q, ∀ b : ℝ, b = 1 ∨ b = -1 →
      0 ≤ ofRow (lessThan n) (row X) * ofRow (twiceTheChance q b) (row Y) +
        ofRow (lessThan n) (row Y) * ofRow (twiceTheChance q b) (row X) +
        ofSheet (J (apart (row X) (row Y))) (lessThan n) (twiceTheChance q b)) →
    Fintype.card Q = 3 ∧ ∃ g : (Q → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      S = {X | ∑ i, g X i ^ 2 ≤ 1} ∧
      ∃ way : ℝ, (way = 1 ∨ way = -1) ∧ ∀ F, Odd F →
        inCoordinates g.toLinearMap (J F) =
          fun i j => way * crossed (inCoordinates g.toLinearMap F) i j / 2

end HalfATrade
