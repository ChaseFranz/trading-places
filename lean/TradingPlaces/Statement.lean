import Mathlib

/-!
# Trading places in two equal steps: what is claimed

> **Any two things can trade places in two equal steps, whatever else there is, and in each step what
> the one gains the other loses.**

This file holds every definition that one needs to read the theorems, and the exact claims. It rests on
Mathlib only, and it holds no proof. The proofs are joined in `Main.lean`. Whoever trusts Lean and
Mathlib has to read this file and no other.

*In the words of the field.* Systems of one type have finitely many fiducial two-outcome measurements. A
joint state is a table of joint outcome probabilities. `step` is a linear map on the tables of two
systems. From any given states one reaches others by parallel composition, by `step` on any two systems,
by mixing, and by conditioning on an outcome of a fiducial measurement of one system, which is then
discarded. If all tables that are reached are non-signalling tables of probabilities, if `step ∘ step` acts
as the swap on the two marginals of each product of reached states, if `step` keeps the sum of these two
marginals, and if more than one state of one system is reached, then the closure of the reached states of
`n` systems is, for each `n`, the set of all density operators on the `n`-fold tensor product of an
`N`-dimensional complex Hilbert space, and on the tables of Hermitian operators `step` is conjugation by
`(1 - i S) / √2`, where `S` is the swap.
-/

namespace TradingPlaces

open Matrix
open scoped Kronecker ComplexOrder

variable {Q : Type*}

/-! ## Things and their ways -/

/-- **A way of one thing** (a state): how likely it gives each answer to each question of the list `Q`.
`true` stands for yes and `false` for no. -/
abbrev Way (Q : Type*) := Q → Bool → ℝ

/-- **A way of two things:** how likely it is that the first, asked `p`, says `a`, and the second, asked
`q`, says `b`. -/
abbrev Both (Q : Type*) := Q → Bool → Q → Bool → ℝ

/-- **A way of `n` things:** each is asked one question, and this is how likely each row of answers is. -/
abbrev Row (Q : Type*) (n : ℕ) := (Fin n → Q) → (Fin n → Bool) → ℝ

/-- **All answers come by chance.** No row of answers has a chance below nought; the chances of all rows
of answers to a row of questions add up to one; and how likely the answers of the others are does not hang
on what the one at `i` is asked. -/
structure ByChance {n : ℕ} (w : Row Q n) : Prop where
  not_below : ∀ x a, 0 ≤ w x a
  add_up : ∀ x, ∑ a, w x a = 1
  whatever_one_is_asked : ∀ i x a q,
    ∑ b, w (Function.update x i q) (Function.update a i b) = ∑ b, w x (Function.update a i b)

/-- **Two things, each on its own** (a product state): what the one answers tells nothing of the other. -/
def onTheirOwn (x y : Way Q) : Both Q := fun p a q b => x p a * y q b

/-- What the first of two things shows by itself: how likely it says `b` if it is asked `q`. (The other
is asked the same, and nobody listens to it.) -/
def firstAlone (s : Both Q) : Way Q := fun q b => s q b q true + s q b q false

/-- What the second of two things shows by itself. -/
def secondAlone (s : Both Q) : Way Q := fun q b => s q true q b + s q false q b

/-- The way of a single thing, read off from a group of one. -/
def byItself (w : Row Q 1) : Way Q := fun q b => w (fun _ => q) (fun _ => b)

/-! ## What can come about -/

/-- **What is given:** `groups n` holds the ways in which `n` things can be there together at the
beginning, whichever they are, as many or as few as one likes. `step` says what a step makes of two
things: how likely each pair of answers is afterwards, from how likely each pair was before, by sums with
fixed numbers. -/
structure Beginning (Q : Type*) where
  groups : (n : ℕ) → Set (Row Q n)
  step : Both Q →ₗ[ℝ] Both Q

/-- **Two groups side by side:** what the one answers tells nothing of the other. -/
def sideBySide {n m : ℕ} (w : Row Q n) (v : Row Q m) : Row Q (n + m) := fun x a =>
  w (fun i => x (Fin.castAdd m i)) (fun i => a (Fin.castAdd m i)) *
    v (fun j => x (Fin.natAdd n j)) (fun j => a (Fin.natAdd n j))

/-- The two at `i` and `j` are asked `p` and `q` and say `b` and `d`; the others are asked and answer as
in `x` and `a`. This is how likely that is. -/
def theTwoAt {n : ℕ} (w : Row Q n) (i j : Fin n) (x : Fin n → Q) (a : Fin n → Bool) : Both Q :=
  fun p b q d => w (Function.update (Function.update x i p) j q)
    (Function.update (Function.update a i b) j d)

/-- **A step of two among others.** Whatever the others are asked and answer, the two at `i` and `j` do
what the step does, by the same sums. The others do nothing. -/
def stepAmong {n : ℕ} (step : Both Q →ₗ[ℝ] Both Q) (i j : Fin n) (w : Row Q n) : Row Q n :=
  fun x a => step (theTwoAt w i j x a) (x i) (a i) (x j) (a j)

/-- **A toss** decides between two ways: `w` with the chance `c`, else `v`. -/
def toss {n : ℕ} (c : ℝ) (w v : Row Q n) : Row Q n := fun x a => c * w x a + (1 - c) * v x a

/-- How likely it is that the one at `i`, asked `q`, says `b`, and that the others, asked `x`, say `a`. -/
def andTheOneAt {n : ℕ} (i : Fin (n + 1)) (w : Row Q (n + 1)) (q : Q) (b : Bool) : Row Q n :=
  fun x a => w (Fin.insertNth (α := fun _ => Q) i q x) (Fin.insertNth (α := fun _ => Bool) i b a)

/-- **What can come about** (the reached states). A group is there from the beginning; two groups are put
side by side; any two of the things take a step, whatever else there is; a toss decides between two ways
that can come about; one of the things is asked `q` and says `b`, which has the chance `m`, not nought,
and the others are left as this answer tells. All this in any order and as often as one likes. -/
inductive CanComeAbout (W : Beginning Q) : (n : ℕ) → Row Q n → Prop
  | there {n : ℕ} {w : Row Q n} (h : w ∈ W.groups n) : CanComeAbout W n w
  | beside {n m : ℕ} {w : Row Q n} {v : Row Q m} (hw : CanComeAbout W n w) (hv : CanComeAbout W m v) :
      CanComeAbout W (n + m) (sideBySide w v)
  | step {n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : CanComeAbout W n w) :
      CanComeAbout W n (stepAmong W.step i j w)
  | toss {n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : CanComeAbout W n w)
      (hv : CanComeAbout W n v) : CanComeAbout W n (toss c w v)
  | asked {n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : CanComeAbout W (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      CanComeAbout W n fun x a => andTheOneAt i w q b x a / m

/-! ## The sentence, in three parts -/

/-- ***Can*, and *whatever else there is*:** whatever comes about, all answers come by chance. -/
def Can (W : Beginning Q) : Prop :=
  ∀ (n : ℕ) (w : Row Q n), CanComeAbout W n w → ByChance w

/-- ***Trade places in two equal steps*:** take two things that are each on their own. After two steps
each of them, looked at by itself, shows what the other showed before. -/
def TradeInTwoSteps (W : Beginning Q) : Prop :=
  ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
    firstAlone (W.step (W.step (onTheirOwn (byItself v) (byItself w)))) = byItself w ∧
      secondAlone (W.step (W.step (onTheirOwn (byItself v) (byItself w)))) = byItself v

/-- ***In each step what the one gains the other loses*:** take two things that are each on their own. For
each question, how likely the one is to give an answer and how likely the other is to give it add up to as
much after a step as before. -/
def GainIsLoss (W : Beginning Q) : Prop :=
  ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w → ∀ q b,
    firstAlone (W.step (onTheirOwn (byItself v) (byItself w))) q b +
        secondAlone (W.step (onTheirOwn (byItself v) (byItself w))) q b =
      byItself v q b + byItself w q b

/-- **The sentence.** -/
def TheSentence (W : Beginning Q) : Prop := Can W ∧ TradeInTwoSteps W ∧ GainIsLoss W

/-- **There is something to tell:** a thing can be in more than one way. -/
def MoreThanOneWay (W : Beginning Q) : Prop :=
  ∃ v w, CanComeAbout W 1 v ∧ CanComeAbout W 1 w ∧ v ≠ w

/-! ## Quantum things -/

/-- **A density matrix:** not below nought, and with trace one. -/
structure Density {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) : Prop where
  not_below : R.PosSemidef
  trace_one : R.trace = 1

/-- The matrix of an answer: that of the question for yes, and what is missing to one for no. -/
def answer {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (q : Q) : Bool → Matrix (Fin N) (Fin N) ℂ
  | true => E q
  | false => 1 - E q

/-- **A list of questions to a quantum thing with `N` levels that tells all** (an informationally complete
list of two-outcome measurements). Neither the matrix of a yes nor that of a no is below nought, and every
matrix is a sum of the matrix one and the matrices of the questions, each times a number. -/
structure TellsAll {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) : Prop where
  not_below : ∀ q a, (answer E q a).PosSemidef
  enough : ⊤ ≤ Submodule.span ℂ (Set.range fun o : Option Q => o.elim 1 E)

/-- The matrix of a row of answers: the tensor product of those of the single answers. -/
def answers {N n : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) (a : Fin n → Bool) :
    Matrix (Fin n → Fin N) (Fin n → Fin N) ℂ :=
  Matrix.of fun k l => ∏ i, answer E (x i) (a i) (k i) (l i)

/-- **The ways of `n` quantum things** with `N` levels that are asked the questions `E`: how likely each
row of answers is, for each density matrix. -/
def quantumWays {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) : Set (Row Q n) :=
  {w | ∃ R, Density R ∧ (fun x a => (R * answers E x a).trace.re) = w}

/-- The matrix that trades two things with `N` levels (the swap). -/
def swap (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun k l => if k.1 = l.2 ∧ k.2 = l.1 then 1 else 0

/-- **Half the trade:** the square root `(1 - i S) / √2` of the swap `S`, but for a number of size one. Done
twice, it is the swap. -/
noncomputable def halfSwap (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • swap N

/-- What two quantum things answer that are in the matrix `R`. -/
def table {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Both Q :=
  fun p a q b => (R * (answer E p a ⊗ₖ answer E q b)).trace.re

/-- **A step is half the trade:** it does to the tables of all Hermitian matrices what conjugation by
`halfSwap` does to these matrices. (Nothing is said of tables that no Hermitian matrix has. By Theorem 1
no such table comes about.) -/
def StepIsHalfTheTrade {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (T : Both Q →ₗ[ℝ] Both Q) : Prop :=
  ∀ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian →
    T (table E R) = table E (halfSwap N * R * (halfSwap N)ᴴ)

/-! ## The claims -/

/-! ### The sentence is enough, and no part of it can go -/

/-- **Theorem 1 (just the quantum things).** Let the list of questions be finite, let the sentence hold,
and let a thing be in more than one way. Then there are a number `N`, two or more, and a list of questions
to quantum things with `N` levels, one for each question to the things, that tells all, such that for these
a step is half the trade, and for each `n` this holds: what can come about for `n` of the things comes as
near as one likes to each way in which `n` such quantum things can be together, and to no other. -/
def JustTheQuantumThings : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), TheSentence W → MoreThanOneWay W →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumWays E n

/-- **Theorem 2 (each of them).** The other way round: take a number `N` from two on, a list of questions
to quantum things with `N` levels that tells all, any groups of such things at the beginning, in any ways
in which so many of them can be together, and half the trade as the step. If a thing can be in more than
one way, the sentence holds. And for each `N` from two on there is a beginning with a list of `N * N - 1`
questions that tells all, for which the sentence holds, a thing can be in more than one way, a step is half
the trade, and just the ways of `n` such quantum things can come about for `n` things. -/
def EachOfThem : Prop :=
  (∀ (Q : Type) [Fintype Q] (W : Beginning Q) (N : ℕ) (E : Q → Matrix (Fin N) (Fin N) ℂ), 2 ≤ N →
    TellsAll E → StepIsHalfTheTrade E W.step → (∀ n, W.groups n ⊆ quantumWays E n) → MoreThanOneWay W →
      TheSentence W) ∧
  ∀ N, 2 ≤ N → ∃ E : Fin (N * N - 1) → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧
    ∃ W : Beginning (Fin (N * N - 1)), TheSentence W ∧ MoreThanOneWay W ∧
      StepIsHalfTheTrade E W.step ∧ ∀ n, {w | CanComeAbout W n w} = quantumWays E n

/-- **Quantum things, each by itself:** there are a number of levels and a list of questions which tells all
such that each way in which a single thing is there at the beginning is a way of such a quantum thing. -/
def QuantumOneByOne (W : Beginning Q) : Prop :=
  ∃ (N : ℕ) (E : Q → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧ W.groups 1 ⊆ quantumWays E 1

/-- **Theorem 3 (none can go).** Whichever of the three parts is left out, there are things with three
questions, as many as a quantum bit needs, that answer by chance at the beginning, meet the two others, can
be in more than one way, and are no quantum things: whatever number of levels and whatever list that tells
all one tries, some way in which a single thing is there at the beginning is no way of the quantum thing.
(Where the first part holds, all answers come by chance at the beginning as well. So this is said only where
it is left out.) -/
def NoneCanGo : Prop :=
  (∃ W : Beginning (Fin 3), (∀ (n : ℕ) (w : Row (Fin 3) n), w ∈ W.groups n → ByChance w) ∧
    TradeInTwoSteps W ∧ GainIsLoss W ∧ MoreThanOneWay W ∧ ¬QuantumOneByOne W) ∧
  (∃ W : Beginning (Fin 3), Can W ∧ GainIsLoss W ∧ MoreThanOneWay W ∧ ¬QuantumOneByOne W) ∧
  ∃ W : Beginning (Fin 3), Can W ∧ TradeInTwoSteps W ∧ MoreThanOneWay W ∧ ¬QuantumOneByOne W

/-! ### How the sentence can be read -/

/-- The two at `i` and `j` trade places: what could be told of the one can be told of the other. -/
def tradeAmong {n : ℕ} (i j : Fin n) (w : Row Q n) : Row Q n :=
  fun x a => w (x ∘ Equiv.swap i j) (a ∘ Equiv.swap i j)

/-- **Theorem 4 (at its word).** Let the list of questions be finite and let a thing be in
more than one way. Then the sentence says the same as this: whatever comes about, all answers come by
chance; and in whatever group comes about, for any two of the things in it, however they hang together with
each other and with the others: two steps are the trade of the two; in a step what the one gains the other
loses, whatever the others are asked and answer; and if the trade leaves the whole as it is, so does a
step. -/
def AtItsWord : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), MoreThanOneWay W →
    (TheSentence W ↔ Can W ∧ ∀ (n : ℕ) (w : Row Q n) (i j : Fin n), i ≠ j → CanComeAbout W n w →
      stepAmong W.step i j (stepAmong W.step i j w) = tradeAmong i j w ∧
        (∀ x a q b, firstAlone (theTwoAt (stepAmong W.step i j w) i j x a) q b +
            secondAlone (theTwoAt (stepAmong W.step i j w) i j x a) q b =
          firstAlone (theTwoAt w i j x a) q b + secondAlone (theTwoAt w i j x a) q b) ∧
        (tradeAmong i j w = w → stepAmong W.step i j w = w))

/-- **How many of a group say yes, on average,** if all of them are asked the same question. -/
noncomputable def yesOnAverage {n : ℕ} (w : Row Q n) (q : Q) : ℝ :=
  ∑ a : Fin n → Bool, (∑ i, if a i = true then 1 else 0) * w (fun _ => q) a

/-- **What each step keeps.** Let the sentence hold, for a finite list of questions. Take any group that comes
about, however its things hang together, and ask all of them the same question. How many say yes, on average,
is the same after a step of any two of them as before. -/
def KeptOnAverage : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), TheSentence W →
    ∀ (n : ℕ) (w : Row Q n) (i j : Fin n), i ≠ j → CanComeAbout W n w →
      ∀ q, yesOnAverage (stepAmong W.step i j w) q = yesOnAverage w q

/-- ***A step leaves two that are alike as they are*:** take two things in the same way, each on its own. After
a step each of them, looked at by itself, shows what it showed before. -/
def AlikeStay (W : Beginning Q) : Prop :=
  ∀ v, CanComeAbout W 1 v →
    firstAlone (W.step (onTheirOwn (byItself v) (byItself v))) = byItself v ∧
      secondAlone (W.step (onTheirOwn (byItself v) (byItself v))) = byItself v

/-- **Theorem 5 (nothing to trade, nothing happens).** Let the first two parts hold, for a finite list of
questions. Then *in each step what the one gains the other loses* says the same as *a step leaves two that
are alike as they are*. -/
def InOtherWords : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), Can W → TradeInTwoSteps W → (GainIsLoss W ↔ AlikeStay W)

/-! ### How much of *whatever else there is* it takes -/

/-- **What can come about if no more than `k` things are used in all.** As `CanComeAbout`, but the things
are counted, those that have been asked and are gone as well. For a toss only one of the two ways has to be
made. -/
inductive WithNoMoreThan (W : Beginning Q) : (k n : ℕ) → Row Q n → Prop
  | there {k n : ℕ} {w : Row Q n} (h : w ∈ W.groups n) (hk : n ≤ k) : WithNoMoreThan W k n w
  | beside {k l n m : ℕ} {w : Row Q n} {v : Row Q m} (hw : WithNoMoreThan W k n w)
      (hv : WithNoMoreThan W l m v) : WithNoMoreThan W (k + l) (n + m) (sideBySide w v)
  | step {k n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : WithNoMoreThan W k n w) :
      WithNoMoreThan W k n (stepAmong W.step i j w)
  | toss {k n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : WithNoMoreThan W k n w)
      (hv : WithNoMoreThan W k n v) : WithNoMoreThan W k n (toss c w v)
  | asked {k n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : WithNoMoreThan W k (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      WithNoMoreThan W k n fun x a => andTheOneAt i w q b x a / m

/-- **Theorem 6 (no fixed number is enough).** For each number `m` there are things with four questions,
only single ones at the beginning, that meet the second part and the third, can be in more than one way, and
answer by chance as long as no more than `m` of them are used in all. They are no quantum things. -/
def NoFixedNumberIsEnough : Prop :=
  ∀ m : ℕ, ∃ W : Beginning (Fin 4), (∀ n, n ≠ 1 → W.groups n = ∅) ∧
    TradeInTwoSteps W ∧ GainIsLoss W ∧ MoreThanOneWay W ∧
      (∀ (n : ℕ) (w : Row (Fin 4) n), WithNoMoreThan W m n w → ByChance w) ∧ ¬QuantumOneByOne W

/-- **What can come about in groups of at most two.** We count neither how many things are used in all
nor how many other groups wait while one is made ready. -/
inductive TwoAtATime (W : Beginning Q) : (n : ℕ) → Row Q n → Prop
  | there {n : ℕ} {w : Row Q n} (h : w ∈ W.groups n) (hk : n ≤ 2) : TwoAtATime W n w
  | beside {n m : ℕ} {w : Row Q n} {v : Row Q m} (hw : TwoAtATime W n w) (hv : TwoAtATime W m v)
      (hk : n + m ≤ 2) : TwoAtATime W (n + m) (sideBySide w v)
  | step {n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : TwoAtATime W n w) :
      TwoAtATime W n (stepAmong W.step i j w)
  | toss {n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : TwoAtATime W n w)
      (hv : TwoAtATime W n v) : TwoAtATime W n (toss c w v)
  | asked {n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : TwoAtATime W (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      TwoAtATime W n fun x a => andTheOneAt i w q b x a / m

/-- **Theorem 7 (groups of two are enough).** Let there be single things only at the beginning, with a finite
list of questions, one at least, and let no question be told by the others: for each question let there be two
ways of one thing that come about in groups of at most two and differ in this question alone. Let all answers
come by chance in such groups, and let the second part and the third hold for the single things that come about
so. Then the sentence holds, for groups of any size, and a thing can be in more than one way. -/
def TwoAtATimeIsEnough : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ n, n ≠ 1 → W.groups n = ∅) →
    (∀ q, ∃ v w, TwoAtATime W 1 v ∧ TwoAtATime W 1 w ∧ byItself v q ≠ byItself w q ∧
      ∀ p, p ≠ q → byItself v p = byItself w p) →
    (∀ (n : ℕ) (w : Row Q n), TwoAtATime W n w → ByChance w) →
    (∀ v w, TwoAtATime W 1 v → TwoAtATime W 1 w →
      firstAlone (W.step (W.step (onTheirOwn (byItself v) (byItself w)))) = byItself w ∧
        secondAlone (W.step (W.step (onTheirOwn (byItself v) (byItself w)))) = byItself v) →
    (∀ v w, TwoAtATime W 1 v → TwoAtATime W 1 w → ∀ q b,
      firstAlone (W.step (onTheirOwn (byItself v) (byItself w))) q b +
          secondAlone (W.step (onTheirOwn (byItself v) (byItself w))) q b =
        byItself v q b + byItself w q b) →
    TheSentence W ∧ MoreThanOneWay W

/-! ### More steps, larger things, and names -/

/-- **Theorem 8 (any even number of steps).** Let whatever comes about come by chance, for a finite list of
questions. Take two things that are each on their own, and let each of them show after `2 * k` steps what the
other showed before. Let in each step what the one gains be what the other loses, and let a thing be in more
than one way. Then the outcome is that of Theorem 1, and `k` steps are half the trade. -/
def AnyEvenNumber : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q) (k : ℕ), Can W →
    (∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
      firstAlone ((W.step ^ (2 * k)) (onTheirOwn (byItself v) (byItself w))) = byItself w ∧
        secondAlone ((W.step ^ (2 * k)) (onTheirOwn (byItself v) (byItself w))) = byItself v) →
    GainIsLoss W → MoreThanOneWay W →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E (W.step ^ k) ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumWays E n

/-- **What a group of `n` things can be asked if it is taken as one thing:** a question each for some of
them, one at least. *Yes* stands for: each one who is asked says yes. -/
def OfGroup (Q : Type*) (n : ℕ) := {o : Fin n → Option Q // ∃ i, o i ≠ none}

/-- **`m` groups of `n` things, each group taken as one thing:** how likely each row of answers of the
groups is, if `w` says how likely each row of answers of the `m * n` single things is. The group at `j` is
asked `o j`. It says yes if each one of it who is asked says yes, and no if not. (Those who are not asked
are written down as if they were asked some question or other, and nobody listens to them.) -/
noncomputable def groupsAsOne [Nonempty Q] (m n : ℕ) (w : Row Q (m * n)) : Row (OfGroup Q n) m :=
  fun o a => ∑ c : Fin (m * n) → Bool,
    if ∀ j, (a j = true ↔ ∀ i, ((o j).1 i).isSome → c (finProdFinEquiv (j, i)) = true) then
      w (fun t => ((o (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2).getD
        (Classical.arbitrary Q)) c else 0

/-- **Theorem 9 (things of things are things).** Let the sentence hold, for a finite list of questions, one
at least, and let a thing be in more than one way. Take groups of `n` of the things, `n` one or more, and
each group as one thing. At the beginning let `m` such groups be there, for each `m`, in all ways in which
their `m * n` things can come about, the groups tied to each other or not. Then there is a step of two such
groups with which the sentence holds for the groups, and a group can be in more than one way. (So by
Theorem 1 the groups are quantum things, too, and this step is half the trade of whole groups.) -/
def ThingsOfThings : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), TheSentence W → MoreThanOneWay W →
    ∀ n, 1 ≤ n → ∃ V : Beginning (OfGroup Q n),
      (∀ m, V.groups m = groupsAsOne m n '' {w | CanComeAbout W (m * n) w}) ∧
        TheSentence V ∧ MoreThanOneWay V

/-- **What `n` things can do among themselves:** nothing at all; or something, and then any two of them take
a step; or a toss decides between two such doings. No further thing takes part, and nobody is asked. -/
inductive AmongThemselves (W : Beginning Q) (n : ℕ) : (Row Q n → Row Q n) → Prop
  | nothing : AmongThemselves W n fun w => w
  | step {f : Row Q n → Row Q n} (i j : Fin n) (hij : i ≠ j) (h : AmongThemselves W n f) :
      AmongThemselves W n fun w => stepAmong W.step i j (f w)
  | toss {f g : Row Q n → Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hf : AmongThemselves W n f)
      (hg : AmongThemselves W n g) : AmongThemselves W n fun w => toss c (f w) (g w)

/-- **The step of pairs is their own** (goes with Theorem 9). Take pairs of the things as one, as in
Theorem 9. Then the step of two pairs, with which the sentence holds for them, cannot be made out of steps
of the single things, not even nearly. That is: there is a number above nought such that, whatever the four
things of two pairs do among themselves, by steps of any two of them and by tosses, there are a way of the
four that can come about, and questions to the two pairs and answers, for which the chance after this doing
differs by this number or more from the chance after a step of the two pairs. (Nothing is said of what can
be done with the help of further things.) -/
def StepOfPairs : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), TheSentence W → MoreThanOneWay W →
    ∃ V : Beginning (OfGroup Q 2),
      (∀ m, V.groups m = groupsAsOne m 2 '' {w | CanComeAbout W (m * 2) w}) ∧
        TheSentence V ∧ MoreThanOneWay V ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ f, AmongThemselves W 4 f → ∃ w, CanComeAbout W 4 w ∧ ∃ o a,
            ε ≤ |groupsAsOne 2 2 (f w) o a - stepAmong V.step 0 1 (groupsAsOne 2 2 w) o a|

/-- **Theorem 10 (yes and no are only names).** Let the sentence hold, let a thing be in more than one way,
and let the following hold as well: whatever can come about for one thing, the same with yes and no changed
over can come about, too, or something as near to it as one likes. Then the things are quantum bits. -/
def OnlyNames : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), TheSentence W → MoreThanOneWay W →
    (∀ w : Row Q 1, CanComeAbout W 1 w →
      (fun x a => w x fun i => !a i) ∈ closure {v : Row Q 1 | CanComeAbout W 1 v}) →
    ∃ E : Q → Matrix (Fin 2) (Fin 2) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumWays E n

end TradingPlaces
