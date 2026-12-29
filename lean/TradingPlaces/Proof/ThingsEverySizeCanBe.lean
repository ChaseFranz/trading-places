import TradingPlaces.Proof.ThingsListOfTwo

/-!
# Things of things are things: it can be for every size (part 3)

**What is proved.**

* `PairsCanBe.fullList_listFor`: if the questions to one quantum thing are a full list, then so are
  the questions to two, four, eight and so on of them, taken as one.
* `HalfATrade.every_size_can_be`: so there is a row of worlds as claim M (`ThingsOfEverySize`)
  takes it, for each number of levels from two on and each full list of questions: each of these
  worlds meets all demands but the last, and the things of each later one are the pairs of things
  of the one before, taken as one.

**The way in plain words.** `PairsCanBe.fullList_listOfTwo`, over and over.
-/

namespace HalfATrade
namespace PairsCanBe

open Matrix Levels
open scoped Kronecker ComplexOrder

/-- **Full lists for every size.** If the matrices `E` are a full list of questions to one thing
with `N` levels, then for each `k` the matrices made from them for the questions to so many things
as come from taking two as one `k` times are a full list, too. -/
theorem fullList_listFor {Q : Type} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) :
    ∀ k, FullList (listFor E k)
  | 0 => hE
  | k + 1 => fullList_listOfTwo (fullList_listFor hE k)

end PairsCanBe

open Levels PairsCanBe

/-- **It can be for every size.** Take quantum things with any number of levels from two on, asked
any full list of questions, and for each `k` the quantum world for the questions to so many of them
as come from taking two as one `k` times. Each of these worlds meets all demands but the last, and
the things of each later world are the pairs of things of the one before, taken as one. -/
theorem every_size_can_be (N : ℕ) (_ : 2 ≤ N) (Q : Type) (E : Q → Matrix (Fin N) (Fin N) ℂ)
    (hE : FullList E) :
    (∀ k i, i ≠ 8 → Demand (quantum (listFor E k)) i) ∧
      ∀ k, (quantum (listFor E (k + 1))).one = asOne '' (quantum (listFor E k)).two :=
  ⟨fun k => quantum_meets (fullList_listFor hE k), fun k => by
    ext x
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact ⟨_, ⟨R, hR, rfl⟩, (chances_listOfTwo (listFor E k) hR).symm⟩
    · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
      exact ⟨R, hR, chances_listOfTwo (listFor E k) hR⟩⟩

end HalfATrade

/-! ## The axioms used: see the end of `Main.lean` -/
