import TradingPlaces.Proof.ThreeDemandsGroups
import TradingPlaces.Proof.ThreeDemandsGroupsNoMean
import TradingPlaces.Proof.ThreeDemandsGroupsPairs
import TradingPlaces.Proof.ThreeDemandsGroupsSpan

/-!
# Three demands: no mean of rows of steps does just what a step of pairs does (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

What is proved here, in plain words:

* `no_rule_does_it`: let pairs of the things have a step with which two steps are the trade and with
  which nothing happens where there is nothing to trade. Then no mean of turns that keep what steps
  of single things keep does just what this step does to two pairs of four single things that are
  each on their own.

The way: four things that are each on their own make up all matrices of four things. So such a mean,
done twice, would be the trade of the two pairs, and it would leave alone what this trade leaves
alone. But there is no such mean (`no_mean_is_half`).
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped Kronecker ComplexOrder

namespace Three

section Hermitian

variable {I : Type*} [Fintype I]

/-- A mean of turns makes a Hermitian matrix of a Hermitian matrix. -/
theorem ruled_hermitian {K : Set (Matrix I I ℂ)} {t : LinearRule I}
    (ht : t ∈ convexHull ℝ (turnRule '' K)) {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    (ruled t X).IsHermitian := by
  refine convexHull_min (t := {t : LinearRule I | (ruled t X).IsHermitian}) ?_ ?_ ht
  · rintro _ ⟨U, -, rfl⟩
    change (ruled (turnRule U) X).IsHermitian
    rw [ruled_turnRule]
    exact isHermitian_mul_mul_conjTranspose _ hX
  · intro t ht s hs a b _ _ _
    have h : ruled (a • t + b • s) X = a • ruled t X + b • ruled s X := by
      rw [← ruledBy_apply, map_add, map_smul, map_smul]
      rfl
    change (ruled (a • t + b • s) X).IsHermitian
    rw [h]
    exact (IsHermitian.smul ht (IsSelfAdjoint.all a)).add
      (IsHermitian.smul hs (IsSelfAdjoint.all b))

end Hermitian

/-! ## What the demands on the step of the pairs say in matrices -/

section Demands

variable {Q : Type} [Nonempty Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}
  {V : Beginning (OfSeveral Q 2)}

/-- A pair in a way that comes about for two of the things: its matrix is a density matrix, and its
table comes about. -/
structure PairComes (W : Beginning Q) (E : Q → Matrix (Fin N) (Fin N) ℂ) (X : Mat N 2) : Prop where
  density : Density X
  comes : CanComeAbout W 2 (tableOfRow E X)

/-- A way of two things that comes about is a way of a pair at the beginning. -/
theorem pair_there (hV : V.groups 1 = {v | ∃ w, CanComeAbout W 2 w ∧ byItself v = severalAsOne w})
    {X : Mat N 2} (hX : PairComes W E X) :
    CanComeAbout V 1 (rowOfOne (chances (severalList E 2) (asOnePair X))) := by
  refine .there ?_
  rw [hV]
  exact ⟨_, hX.comes, (several_of_table_list E hX.density.trace_one).symm⟩

/-- Two steps of the pairs are the trade, in matrices. -/
theorem twice_is_trade (hF : NotBelow (severalList E 2))
    (hV : V.groups 1 = {v | ∃ w, CanComeAbout W 2 w ∧ byItself v = severalAsOne w})
    (d1 : AsksOfAny V 1) {X Y : Mat N 2} (hX : PairComes W E X) (hY : PairComes W E Y) :
    V.step (V.step (table (severalList E 2) (asPairs (pairsBeside X Y)))) =
      table (severalList E 2) (asPairs (pairsBeside Y X)) := by
  have h1 := (density_asOnePair hX.density).not_below.isHermitian
  have h2 := (density_asOnePair hY.density).not_below.isHermitian
  rw [asPairs_beside, asPairs_beside, ← own_table hF h1 h2, ← own_table hF h2 h1]
  exact d1 _ _ (pair_there hV hX) (pair_there hV hY)

/-- The matrix of the two pairs if a toss has settled which of them is in the way of `X` and which
in that of `Y`. -/
noncomputable def eitherBeside (X Y : Mat N 2) : Mat N 4 :=
  (1 / 2 : ℝ) • pairsBeside X Y + (1 - 1 / 2 : ℝ) • pairsBeside Y X

/-- To read the matrix of four things as that of two pairs goes along with sums and multiples. -/
noncomputable def asPairsMap (N : ℕ) : Mat N 4 →ₗ[ℝ] PairMat (N ^ 2) where
  toFun := asPairs
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem asPairs_either (X Y : Mat N 2) : asPairs (eitherBeside X Y) =
    (1 / 2 : ℝ) • asPairs (pairsBeside X Y) + (1 - 1 / 2 : ℝ) • asPairs (pairsBeside Y X) := by
  change asPairsMap N (eitherBeside X Y) = _
  rw [eitherBeside, map_add, map_smul, map_smul]
  rfl

/-- Where there is nothing to trade, a step of the pairs changes nothing, in matrices. -/
theorem either_is_left (hF : NotBelow (severalList E 2))
    (hV : V.groups 1 = {v | ∃ w, CanComeAbout W 2 w ∧ byItself v = severalAsOne w})
    (d2 : AsksOfAny V 2) {X Y : Mat N 2} (hX : PairComes W E X) (hY : PairComes W E Y) :
    V.step (table (severalList E 2) (asPairs (eitherBeside X Y))) =
      table (severalList E 2) (asPairs (eitherBeside X Y)) := by
  have h1 := (density_asOnePair hX.density).not_below.isHermitian
  have h2 := (density_asOnePair hY.density).not_below.isHermitian
  have h3 : table (severalList E 2) (asPairs (eitherBeside X Y)) =
      eitherWay (chances (severalList E 2) (asOnePair X))
        (chances (severalList E 2) (asOnePair Y)) := by
    rw [asPairs_either, table_toss, eitherWay, own_table hF h1 h2, own_table hF h2 h1,
      ← asPairs_beside, ← asPairs_beside]
  have h4 := d2 _ _ (pair_there hV hX) (pair_there hV hY)
  rw [h3]
  exact h4


end Demands

/-! ## No such mean does just what a step of the pairs does -/

section NoRule

variable {Q : Type} [Nonempty Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}
  {V : Beginning (OfSeveral Q 2)}

omit [Nonempty Q] in
/-- Four single ways that come about, side by side, are two pairs that come about. -/
theorem pairs_of_four (hE : NotBelow E) {r : Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hr : ∀ i, r i ∈ singleOnes W E) :
    ∃ X Y : Mat N 2, PairComes W E X ∧ PairComes W E Y ∧ product r = pairsBeside X Y := by
  have h : ∀ i j, PairComes W E (onesBeside (r i) (r j)) := fun i j =>
    ⟨density_onesBeside (hr i).1 (hr j).1, ones_come hE (hr i).1.not_below.isHermitian
      (hr j).1.not_below.isHermitian (hr i).2 (hr j).2⟩
  exact ⟨_, _, h 0 1, h 2 3, (product_of_four r).symm⟩

/-- **No mean of turns that keep what steps of single things keep does just what a step of the pairs
does.** Conditions: the list `E` tells all, for two levels or more; the density matrices of what can
come about for one thing make up all matrices; at the beginning a pair can be there in just the ways
that can come about for two of the things; two steps are the trade for any two pairs that are each
on their own; where a toss has settled which of two pairs is in which way, a step changes nothing;
and `t` is a mean of turns by matrices of the kind `keptBySteps`. Then it is not so that `t` tells,
for any four single things side by side in ways that can come about, what a step of the two pairs
makes of them. -/
theorem no_rule_does_it (hE : TellsAll E) (hN : 2 ≤ N)
    (hspan : Submodule.span ℂ (singleOnes W E) = ⊤)
    (hV : V.groups 1 = {v | ∃ w, CanComeAbout W 2 w ∧ byItself v = severalAsOne w})
    (d1 : AsksOfAny V 1) (d2 : AsksOfAny V 2) {t : LinearRule (Fin 4 → Fin N)}
    (ht : t ∈ convexHull ℝ (turnRule '' keptBySteps hN))
    (h : ∀ r : Fin 4 → Matrix (Fin N) (Fin N) ℂ, (∀ i, r i ∈ singleOnes W E) →
      table (severalList E 2) (asPairs (ruled t (product r))) =
        V.step (table (severalList E 2) (asPairs (product r)))) : False := by
  have hF := tellsAll_severalList hE 2
  have hN2 : 2 ≤ N ^ 2 := two_le_pow hN (by norm_num)
  have h4 := four_ways_enough hspan
  have hP : ∀ R ∈ {R : Mat N 4 | ∃ r : Fin 4 → Matrix (Fin N) (Fin N) ℂ,
      (∀ i, r i ∈ singleOnes W E) ∧ R = product r}, R.IsHermitian := by
    rintro _ ⟨r, hr, rfl⟩
    exact product_isHermitian fun i => (hr i).1.not_below.isHermitian
  let L1 : Mat N 4 →ₗ[ℝ] Both (OfSeveral Q 2) := (Gather.tableMap (severalList E 2)).comp
    ((asPairsMap N).comp ((ruledMap t).restrictScalars ℝ))
  let L2 : Mat N 4 →ₗ[ℝ] Both (OfSeveral Q 2) :=
    V.step.comp ((Gather.tableMap (severalList E 2)).comp (asPairsMap N))
  -- what holds for things that are each on their own holds for all Hermitian matrices
  have h5 : ∀ X : Mat N 4, X.IsHermitian → table (severalList E 2) (asPairs (ruled t X)) =
      V.step (table (severalList E 2) (asPairs X)) := by
    intro X hX
    have h6 : Set.EqOn L1 L2 {R : Mat N 4 | ∃ r : Fin 4 → Matrix (Fin N) (Fin N) ℂ,
        (∀ i, r i ∈ singleOnes W E) ∧ R = product r} := by
      rintro _ ⟨r, hr, rfl⟩
      exact h r hr
    exact LinearMap.eqOn_span h6 (real_span_of_hermitian hP h4 hX)
  have tell : ∀ {X Y : Mat N 4}, X.IsHermitian → Y.IsHermitian →
      table (severalList E 2) (asPairs X) = table (severalList E 2) (asPairs Y) → X = Y :=
    fun hX hY h => asPairs_injective
      (pair_tells hF hN2 (asPairs_hermitian hX) (asPairs_hermitian hY) h)
  -- done twice it is the trade
  have h6 : ∀ X, ruled t (ruled t X) = tradeOfPairs N * X * tradeOfPairs N := by
    have h7 : (ruledMap t).comp (ruledMap t) = turnBy (tradeOfPairs N) := by
      refine LinearMap.ext_on h4 ?_
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨X, Y, hX, hY, hR⟩ := pairs_of_four hE.not_below hr
      change ruled t (ruled t (product r)) =
        tradeOfPairs N * product r * (tradeOfPairs N)ᴴ
      have h8 := (density_pairsBeside hX.density hY.density).not_below.isHermitian
      rw [trade_conj, hR, trade_beside]
      refine tell (ruled_hermitian ht (ruled_hermitian ht h8))
        (density_pairsBeside hY.density hX.density).not_below.isHermitian ?_
      rw [h5 _ (ruled_hermitian ht h8), h5 _ h8, twice_is_trade hF.not_below hV d1 hX hY]
    intro X
    have h8 : ruled t (ruled t X) = tradeOfPairs N * X * (tradeOfPairs N)ᴴ :=
      LinearMap.congr_fun h7 X
    rwa [trade_conj] at h8
  -- and it leaves alone what the trade leaves alone
  have h7 : ∀ X, tradeOfPairs N * X * tradeOfPairs N = X → ruled t X = X := by
    let ev : Mat N 4 →ₗ[ℂ] Mat N 4 :=
      (1 / 2 : ℂ) • LinearMap.id + (1 / 2 : ℂ) • turnBy (tradeOfPairs N)
    have hev : ∀ X, ev X = (1 / 2 : ℂ) • X +
        (1 / 2 : ℂ) • (tradeOfPairs N * X * tradeOfPairs N) := by
      intro X
      change (1 / 2 : ℂ) • X + (1 / 2 : ℂ) • (tradeOfPairs N * X * (tradeOfPairs N)ᴴ) = _
      rw [trade_conj]
    have h8 : (ruledMap t).comp ev = ev := by
      refine LinearMap.ext_on h4 ?_
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨X, Y, hX, hY, hR⟩ := pairs_of_four hE.not_below hr
      have h9 : ev (product r) = eitherBeside X Y := by
        rw [hev, hR, trade_beside, eitherBeside]
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast
        ring
      have a1 := (density_pairsBeside hX.density hY.density).not_below.isHermitian
      have a2 := (density_pairsBeside hY.density hX.density).not_below.isHermitian
      have h10 : (eitherBeside X Y).IsHermitian :=
        (a1.smul (IsSelfAdjoint.all _)).add (a2.smul (IsSelfAdjoint.all _))
      change ruled t (ev (product r)) = ev (product r)
      rw [h9]
      refine tell (ruled_hermitian ht h10) h10 ?_
      rw [h5 _ h10, either_is_left hF.not_below hV d2 hX hY]
    intro X hX
    have h9 : ev X = X := by
      rw [hev, hX, ← add_smul]
      norm_num
    have h10 : ruled t (ev X) = ev X := LinearMap.congr_fun h8 X
    rwa [h9] at h10
  exact no_mean_is_half hN ht h6 h7

end NoRule

end Three

end HalfATrade
