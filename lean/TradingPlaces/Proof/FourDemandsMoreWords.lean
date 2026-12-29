import TradingPlaces.Proof.FourDemandsWords

/-!
# Two more claims on the four demands (part 5)

This file holds no proof. It says what is claimed. It was saved before any proof of it was begun.

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

**X** says that *whatever else there is* cannot be cut down to a fixed number of things: for each number there
is a kind of thing with four questions that does it as long as there are not more things than that, and it is
no quantum thing. **Y** says what is left if yes and no are only names.
-/

namespace HalfATrade

open Matrix
open Levels

variable {Q : Type*}

/-- **X. No fixed number of things is enough.** For each number `m` there is a kind of thing with four
questions that meets the demands 1 to 3, and whose answers come by chance after any steps as long as there
are `m` things at most. Its ways are not those of a quantum thing asked a full list of questions, with no
number of levels, not even some of them. -/
def NoNumberIsEnough : Prop :=
  ∀ m : ℕ, ∃ K : KindOfThing (Fin 4), (∀ j, j ≠ 0 → Asks K j) ∧
    (∀ n, n ≤ m → ∀ w : Row (Fin 4) n, ComesOfSteps K w → ChancesOfRow w) ∧
    ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ), FullList E ∧ K.ways ⊆ quantumWays E

/-- **Yes and no are only names.** Whatever can come about for one thing, the same with yes and no changed
over in all answers can come about as well, or something as near to it as one likes. -/
def OnlyNames (K : KindOfThing Q) : Prop :=
  ∀ w : Row Q 1, ComesAbout K 1 w →
    (fun x a => w x fun i => !a i) ∈ closure {v : Row Q 1 | ComesAbout K 1 v}

/-- **Y. If yes and no are only names, the quantum bit is left.** If a kind of thing meets the four demands,
for a finite list of questions, one at least, and yes and no are only names, there are three questions. And
there is such a kind of thing. -/
def NamesLeaveTheBit : Prop :=
  (∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) → OnlyNames K →
    Fintype.card Q = 3) ∧
  ∃ K : KindOfThing (Fin 3), (∀ i, Asks K i) ∧ OnlyNames K

end HalfATrade
