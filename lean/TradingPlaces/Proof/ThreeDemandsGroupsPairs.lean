import TradingPlaces.Proof.FourDemandsSeveralRead
import TradingPlaces.Proof.ThreeDemandsJustBack
import TradingPlaces.Proof.ThreeDemandsGroupsKept

/-!
# Three demands: four things as two pairs (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

What is proved here, in plain words:

* `onesBeside`, `pairsBeside`: the matrix of two single things side by side, and that of two pairs
  side by side. Both come about if the parts do (`ones_come`, `pairs_come`).
* `asPairs`: the matrix of four things, read as the matrix of two pairs, each pair taken as one.
* `asPairs_beside`: two pairs side by side have the product of the matrices of the two.
* `trade_beside`: the trade of the two pairs makes the first pair the last one.
* `read_asPairs`: what four quantum things tell of the two pairs is the table of the two pairs.
-/
namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped Kronecker ComplexOrder

namespace Three

/-! ## Four things as two pairs -/

section AsPairs

variable {N : ℕ}

/-- The matrix of four things as the matrix of two pairs, each pair taken as one. -/
noncomputable def asPairs (R : Mat N 4) : PairMat (N ^ 2) :=
  toTwo (R.submatrix (wholesRows N 2 2).symm (wholesRows N 2 2).symm)

/-- The matrix of two things as the matrix of one pair. -/
noncomputable def asOnePair (X : Mat N 2) : Matrix (Fin (N ^ 2)) (Fin (N ^ 2)) ℂ :=
  X.submatrix (rowsOf N 2) (rowsOf N 2)

theorem asPairs_injective : Function.Injective (asPairs (N := N)) := by
  intro R S h
  have h1 := congrArg ofTwo h
  rw [asPairs, asPairs, ofTwo_toTwo, ofTwo_toTwo] at h1
  have h2 := congrArg (fun X : Matrix _ _ ℂ => X.submatrix (wholesRows N 2 2) (wholesRows N 2 2)) h1
  simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using h2

theorem asPairs_hermitian {R : Mat N 4} (hR : R.IsHermitian) : (asPairs R).IsHermitian :=
  toTwo_isHermitian.mpr (hR.submatrix _)

theorem density_asOnePair {X : Mat N 2} (hX : Density X) : Density (asOnePair X) :=
  density_submatrix _ hX

theorem first_places : ∀ i : Fin 2, finProdFinEquiv ((0 : Fin 2), i) = Fin.castAdd 2 i := by decide

theorem last_places : ∀ i : Fin 2, finProdFinEquiv ((1 : Fin 2), i) = Fin.natAdd 2 i := by decide

/-- **Two single things side by side,** in matrices. -/
def onesBeside (r s : Matrix (Fin N) (Fin N) ℂ) : Mat N 2 := besideMat (ofOne r) (ofOne s)

/-- **Two pairs side by side,** in matrices. -/
def pairsBeside (X Y : Mat N 2) : Mat N 4 := besideMat X Y

theorem density_onesBeside {r s : Matrix (Fin N) (Fin N) ℂ} (hr : Density r) (hs : Density s) :
    Density (onesBeside r s) :=
  density_besideMat (ofOne_density.mpr hr) (ofOne_density.mpr hs)

theorem density_pairsBeside {X Y : Mat N 2} (hX : Density X) (hY : Density Y) :
    Density (pairsBeside X Y) :=
  density_besideMat hX hY

/-- Four things side by side, each on its own, are two pairs side by side. -/
theorem product_of_four (r : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    pairsBeside (onesBeside (r 0) (r 1)) (onesBeside (r 2) (r 3)) = product r := by
  ext k l
  rw [product_apply, Fin.prod_univ_four]
  change r 0 (k 0) (l 0) * r 1 (k 1) (l 1) * (r 2 (k 2) (l 2) * r 3 (k 3) (l 3)) = _
  ring

/-- Two pairs side by side have the product of the matrices of the two. -/
theorem asPairs_beside (X Y : Mat N 2) :
    asPairs (pairsBeside X Y) = asOnePair X ⊗ₖ asOnePair Y := by
  have h1 : ∀ u : Fin 2 → Fin (N ^ 2), (fun i => (wholesRows N 2 2).symm u (Fin.castAdd 2 i)) =
      rowsOf N 2 (u 0) := by
    intro u
    have h := wholesRows_apply ((wholesRows N 2 2).symm u) 0
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact funext fun i => congrArg _ (first_places i).symm
  have h2 : ∀ u : Fin 2 → Fin (N ^ 2), (fun i => (wholesRows N 2 2).symm u (Fin.natAdd 2 i)) =
      rowsOf N 2 (u 1) := by
    intro u
    have h := wholesRows_apply ((wholesRows N 2 2).symm u) 1
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact funext fun i => congrArg _ (last_places i).symm
  ext ⟨a, b⟩ ⟨c, d⟩
  change X (fun i => (wholesRows N 2 2).symm ![a, b] (Fin.castAdd 2 i))
      (fun i => (wholesRows N 2 2).symm ![c, d] (Fin.castAdd 2 i)) *
    Y (fun i => (wholesRows N 2 2).symm ![a, b] (Fin.natAdd 2 i))
      (fun i => (wholesRows N 2 2).symm ![c, d] (Fin.natAdd 2 i)) = _
  rw [h1, h1, h2, h2]
  rfl

theorem mul_trade_any (Z : Mat N 4) (k l : Fin 4 → Fin N) :
    (Z * tradeOfPairs N) k l = Z k (fun m => l (pairsPlaces m)) := by
  have h : ∀ m : Fin 4, Equiv.swap 1 3 (Equiv.swap 0 2 m) = pairsPlaces m := by decide
  rw [tradeOfPairs, ← Matrix.mul_assoc, mul_swapAt, mul_swapAt]
  simp only [h]

/-- **The trade of the two pairs** makes the first pair the last one. -/
theorem trade_beside (X Y : Mat N 2) :
    tradeOfPairs N * pairsBeside X Y * tradeOfPairs N = pairsBeside Y X := by
  have h1 : ∀ i : Fin 2, pairsPlaces (Fin.castAdd 2 i) = Fin.natAdd 2 i := by decide
  have h2 : ∀ i : Fin 2, pairsPlaces (Fin.natAdd 2 i) = Fin.castAdd 2 i := by decide
  ext k l
  rw [mul_trade_any, trade_mul_any]
  change X (fun i => k (pairsPlaces (Fin.castAdd 2 i)))
      (fun i => l (pairsPlaces (Fin.castAdd 2 i))) *
    Y (fun i => k (pairsPlaces (Fin.natAdd 2 i))) (fun i => l (pairsPlaces (Fin.natAdd 2 i))) = _
  simp only [h1, h2]
  exact mul_comm _ _

/-- What four quantum things tell of the two pairs is the table of the two pairs. -/
theorem read_asPairs {Q : Type} [Nonempty Q] (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N 4) :
    readWholes 2 2 (tableOfRow E R) = rowOfTwo (table (severalList E 2) (asPairs R)) := by
  rw [asPairs, table_toTwo]
  exact readWholes_table (m := 2) (n := 2) E R

end AsPairs

section Come

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}

/-- Two single ways that come about, side by side, come about. -/
theorem ones_come (hE : NotBelow E) {r s : Matrix (Fin N) (Fin N) ℂ} (hr : r.IsHermitian)
    (hs : s.IsHermitian) (hwr : CanComeAbout W 1 (rowOfOne (chances E r)))
    (hws : CanComeAbout W 1 (rowOfOne (chances E s))) :
    CanComeAbout W 2 (tableOfRow E (onesBeside r s)) := by
  have h1 : tableOfRow E (besideMat (ofOne r) (ofOne s)) =
      sideBySideRows (rowOfOne (chances E r)) (rowOfOne (chances E s)) := by
    rw [table_besideMat hE (ofOne_isHermitian.mpr hr) (ofOne_isHermitian.mpr hs), table_ofOne,
      table_ofOne]
  change CanComeAbout W (1 + 1) (tableOfRow E (besideMat (ofOne r) (ofOne s)))
  rw [h1]
  exact .beside hwr hws

/-- Two ways of a pair that come about, side by side, come about. -/
theorem pairs_come (hE : NotBelow E) {X Y : Mat N 2} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hwX : CanComeAbout W 2 (tableOfRow E X)) (hwY : CanComeAbout W 2 (tableOfRow E Y)) :
    CanComeAbout W 4 (tableOfRow E (pairsBeside X Y)) := by
  have h1 := table_besideMat hE hX hY
  change CanComeAbout W (2 + 2) (tableOfRow E (besideMat X Y))
  rw [h1]
  exact .beside hwX hwY

end Come

end Three

end HalfATrade
