import TradingPlaces.Proof.HalfATradeLevels

/-!
# Any two things can trade places in two equal steps, whatever else there is: the words
(part 4)

This file holds no proof. It says what is claimed. It was saved before any proof of it was begun.

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

*What the words mean.* They are the first eight demands of part 1, read for any number of
things in the place of one and two. Nothing else is added. A step is still a step of two things, and
what it does is still told by the way in which the two are. Only this is said beside it: any two of
the things there are can take the step, and the others do not matter.

*What is claimed.* Then there is a number `N`, two at least, such that any number of the things can be
together in just the ways of so many quantum things with `N` levels, the rim counted in. And quantum
things meet all of it.

The words for quantum things (density matrix, full list of questions, half the trade) are those of
`HalfATradeLevels.lean`.
-/

namespace HalfATrade

open Matrix
open Levels

variable {Q : Type*}

/-! ## Any number of things together -/

/-- **A way in which `n` things can be together:** each is asked a question, and this is how likely each
row of answers is. -/
abbrev Row (Q : Type*) (n : ℕ) := (Fin n → Q) → (Fin n → Bool) → ℝ

/-- **Chances of `n` things:** not below nought; for each row of questions they add up to one; and how
likely the answers of the others are does not hang on what the one at `i` is asked. -/
structure ChancesOfRow {n : ℕ} (w : Row Q n) : Prop where
  not_below : ∀ x a, 0 ≤ w x a
  add_up : ∀ x, ∑ a, w x a = 1
  others_by_themselves : ∀ i x a q, ∑ b, w (Function.update x i q) (Function.update a i b) =
    ∑ b, w x (Function.update a i b)

/-- A coin toss decides between two ways: `w` with the chance `c`, else `v`. -/
def tossRow {n : ℕ} (c : ℝ) (w v : Row Q n) : Row Q n := fun x a => c * w x a + (1 - c) * v x a

/-- **One more, on its own.** The first `n` are in the way `w`, the last is in the way `c`, and neither
tells anything of the other. -/
def oneMoreAlone {n : ℕ} (w : Row Q n) (c : Way Q) : Row Q (n + 1) := fun x a =>
  w (fun i => x i.castSucc) (fun i => a i.castSucc) * c (x (Fin.last n)) (a (Fin.last n))

/-- How likely it is that the one at `i`, asked `q`, says `b`, and that the others, asked `x`, say `a`. -/
def andTheOneAt {n : ℕ} (i : Fin (n + 1)) (w : Row Q (n + 1)) (q : Q) (b : Bool) : Row Q n :=
  fun x a => w (Fin.insertNth (α := fun _ => Q) i q x) (Fin.insertNth (α := fun _ => Bool) i b a)

/-- The two at `i` and `j` are asked `p` and `q` and say `b` and `d`, and the others are asked and
answer as in `x` and `a`. This is how likely that is. -/
def theTwoAt {n : ℕ} (w : Row Q n) (i j : Fin n) (x : Fin n → Q) (a : Fin n → Bool) : Both Q :=
  fun p b q d => w (Function.update (Function.update x i p) j q)
    (Function.update (Function.update a i b) j d)

/-- How likely it is that the others, asked as in `x`, answer as in `a`, whatever the two at `i` and `j`
say. -/
def othersAnswer {n : ℕ} (w : Row Q n) (i j : Fin n) (x : Fin n → Q) (a : Fin n → Bool) : ℝ :=
  ∑ b, ∑ d, theTwoAt w i j x a (x i) b (x j) d

/-- **A step of two of them, whatever else there is.** Whatever the others are asked and answer: the two
at `i` and `j` are then together in some way, and they do what two things do that are in this way. The
others do nothing. (If the others cannot answer so, the chance is nought.) -/
noncomputable def stepOfTwo {n : ℕ} (step : Both Q → Both Q) (i j : Fin n) (w : Row Q n) : Row Q n :=
  fun x a => othersAnswer w i j x a *
    step (fun p b q d => theTwoAt w i j x a p b q d / othersAnswer w i j x a) (x i) (a i) (x j) (a j)

/-! ## The demands -/

/-- **A kind of thing, any number of them, and a step of two.** `rows n` holds the ways in which `n`
things can be together, and `step` says what a step makes of two. -/
structure Many (Q : Type*) where
  rows : (n : ℕ) → Set (Row Q n)
  step : Both Q → Both Q

/-- The ways in which one thing can be. -/
def Many.one (M : Many Q) : Set (Way Q) := {x | (fun y a => x (y 0) (a 0)) ∈ M.rows 1}

/-- The ways in which two things can be together. -/
def Many.two (M : Many Q) : Set (Both Q) := {s | (fun y a => s (y 0) (a 0) (y 1) (a 1)) ∈ M.rows 2}

/-- **What is asked,** the first eight demands of part 1, for any number of things.

0. *By chance.* All answers come by chance.
1. *Tosses.* If a coin toss decides between two ways, that is a way, too. A step of two goes along with
   the toss.
2. *Questions.* Each question asks for something of its own: two ways differ in this question alone.
3. *Each whatever the others.* Any way of some things can go with any way of one more, each on its own.
4. *Still things.* When one of them has answered, the others are in one of the ways in which so many
   things can be together.
5. *A step of any two* leads from a way in which they all can be to a way in which they all can be,
   whatever else there is.
6. *Two steps are the trade.*
7. *Nothing to trade, nothing happens.* Two that are alike, each on its own, are left as they are. -/
def Asked (M : Many Q) : Fin 8 → Prop
  | 0 => ∀ n, ∀ w ∈ M.rows n, ChancesOfRow w
  | 1 => (∀ n, ∀ w ∈ M.rows n, ∀ v ∈ M.rows n, ∀ c, 0 ≤ c → c ≤ 1 → tossRow c w v ∈ M.rows n) ∧
      ∀ s ∈ M.two, ∀ t ∈ M.two, ∀ c, 0 ≤ c → c ≤ 1 →
        M.step (toss c s t) = toss c (M.step s) (M.step t)
  | 2 => ∀ q, ∃ x ∈ M.one, ∃ y ∈ M.one, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p
  | 3 => ∀ n, ∀ w ∈ M.rows n, ∀ c ∈ M.one, oneMoreAlone w c ∈ M.rows (n + 1)
  | 4 => ∀ n, ∀ w ∈ M.rows (n + 1), ∀ i q b m, m ≠ 0 → (∀ x, ∑ a, andTheOneAt i w q b x a = m) →
      (fun x a => andTheOneAt i w q b x a / m) ∈ M.rows n
  | 5 => ∀ n, ∀ w ∈ M.rows n, ∀ i j, i ≠ j → stepOfTwo M.step i j w ∈ M.rows n
  | 6 => ∀ s ∈ M.two, M.step (M.step s) = trade s
  | 7 => ∀ x ∈ M.one, M.step (onTheirOwn x x) = onTheirOwn x x

/-- **A question one could think of:** how likely its yes is, is told by the chances of the list: `f none`,
and for each question `q` of the list `f (some q)` times the chance of its yes. -/
def thinkable [Fintype Q] (f : Option Q → ℝ) (x : Way Q) : ℝ := f none + ∑ q, f (some q) * x q true

/-- How likely it is that the one at `i` says yes to the question `f` one could think of, and that the
others, asked `x`, say `a`. (`q` is any question of the list. It is needed only to write down how likely
the answers of the others are, whatever the one at `i` says.) -/
def andYesAt {n : ℕ} [Fintype Q] (i : Fin (n + 1)) (w : Row Q (n + 1)) (f : Option Q → ℝ) (q : Q) :
    Row Q n := fun x a =>
  f none * (andTheOneAt i w q true x a + andTheOneAt i w q false x a) +
    ∑ r, f (some r) * andTheOneAt i w r true x a

/-- **Still things, whatever was asked.** This is more than the demand number 4: the one that answers may
be asked any question one could think of, and not only those of the list. Such a question has a chance of
yes from nought to one in each way in which a thing can be. -/
def StillWhateverAsked [Fintype Q] (M : Many Q) : Prop :=
  ∀ f : Option Q → ℝ, (∀ x ∈ M.one, 0 ≤ thinkable f x ∧ thinkable f x ≤ 1) →
    ∀ n, ∀ w ∈ M.rows (n + 1), ∀ i q m, m ≠ 0 → (∀ x, ∑ a, andYesAt i w f q x a = m) →
      (fun x a => andYesAt i w f q x a / m) ∈ M.rows n

/-! ## Any number of quantum things -/

/-- The matrix of a row of answers: those of the single answers side by side. -/
def answerOfRow {N n : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) (a : Fin n → Bool) :
    Matrix (Fin n → Fin N) (Fin n → Fin N) ℂ :=
  Matrix.of fun k l => ∏ i, answer E (x i) (a i) (k i) (l i)

/-- How likely each row of answers of `n` things is that are in the density matrix `R`. -/
def tableOfRow {N n : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin n → Fin N) (Fin n → Fin N) ℂ) : Row Q n :=
  fun x a => (R * answerOfRow E x a).trace.re

/-- **The ways of `n` quantum things** with `N` levels that are asked the questions `E`. -/
def quantumRows {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) : Set (Row Q n) :=
  {w | ∃ R, Density R ∧ tableOfRow E R = w}

/-- **Any number of quantum things** with half the trade as the step of two. -/
noncomputable def quantumMany {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) : Many Q where
  rows := quantumRows E
  step := (quantum E).step

/-! ## The claims -/

/-- What the claims say of a kind of thing: there is a number `N`, two at least, and a full list of
questions for quantum things with `N` levels, such that for each `n` just the ways of `n` such things are
the ways in which `n` can be together, the rim counted in, and a step is half the trade. -/
def AsQuantumThings (M : Many Q) : Prop :=
  ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
    (∀ n, closure (M.rows n) = quantumRows E n) ∧ ∀ s ∈ M.two, M.step s = (quantum E).step s

/-- **N. Whatever else there is, whatever is asked.** If the eight demands are met for any number of
things, and if the others are still such things whatever the one was asked, then the things are quantum
things, any number of them. -/
def WhateverElse : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (M : Many Q), (∀ i, Asked M i) → StillWhateverAsked M →
    AsQuantumThings M

/-- **O. Whatever else there is.** The eight demands alone are enough, with the questions of the list
only. -/
def TheListIsEnough : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (M : Many Q), (∀ i, Asked M i) → AsQuantumThings M

/-- **P. It can be.** Any number of quantum things with any number of levels from two on, asked any full
list of questions, meet all of it, the demand on whatever is asked, too. -/
def QuantumThingsMeetIt : Prop :=
  ∀ N, 2 ≤ N → ∀ (Q : Type) [Fintype Q] (E : Q → Matrix (Fin N) (Fin N) ℂ), FullList E →
    (∀ i, Asked (quantumMany E) i) ∧ StillWhateverAsked (quantumMany E)

/-- **R. Just these.** Take any row of closed sets of ways, one set for each number of things. There is a
step of two with which all eight demands are met if and only if they are the ways of any number of quantum
things with some number of levels from two on, asked some full list of questions. (From O and P.) -/
def JustTheseRows : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (X : (n : ℕ) → Set (Row Q n)), (∀ n, IsClosed (X n)) →
    ((∃ step, ∀ i, Asked ⟨X, step⟩ i) ↔
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ ∀ n, X n = quantumRows E n)

end HalfATrade
