import TradingPlaces.Proof.FourDemandsSeveralCarry
import TradingPlaces.Proof.FourDemandsSeveralRim

/-!
# Four demands: the kind of thing settles the list (part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Claim S says that *some* full list of questions for *some* number of levels goes with a kind of
thing that meets the four demands. Can there be two such lists?

What is proved here, in plain words:

* `Several.same_ways_of_same_step`: two full lists that go with the same step, the one of which
  allows no ways that the other does not, allow the same ways of one thing.
* `Several.list_settled_by_the_step`: they are even the same list, but for the coordinates.
* `settled_but_for_coordinates`: so if a kind of thing with a finite list of questions, one at
  least, meets the four demands, then the number of levels and the matrices of the questions are
  settled, but for the coordinates.
* `everything_comes_about_for_one`: so for *each* full list that goes with it, what can come about
  for one of the things, the rim counted in, are all the ways of one such quantum thing.

**Nothing is taken as given here.**

The way: by `Several.between` the carry from the one list to the other goes along with a crossing
over in which an answer stands between. Take the matrix one as the answer. Then the carry goes along
with `r s - s r`. So it takes the matrix one to the matrix one, and the questions of the one list to
those of the other, for the difference would go along with all matrices, and has the trace nought.
So the carry keeps the trace of a product of two matrices. If a matrix is not below nought, then its
trace with each other such matrix is not below nought, and the other way round. So the carry back is
not below nought either, and the two lists allow the same ways.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped Kronecker ComplexOrder

namespace Several

section Lists

variable {Q n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {E : Q → Matrix n n ℂ} {F : Q → Matrix m m ℂ}

/-- What goes along with all matrices and has the trace nought is nought. -/
theorem eq_zero_of_commutes [Nonempty m] {Z : Matrix m m ℂ} (h : ∀ X, X * Z = Z * X)
    (h0 : Z.trace = 0) : Z = 0 := by
  obtain ⟨c, rfl⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j =>
    (h (Matrix.single i j 1) : _)
  have h1 : (Matrix.scalar m c : Matrix m m ℂ) = c • 1 := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h1, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at h0
  rcases mul_eq_zero.mp h0 with h2 | h2
  · rw [h1, h2, zero_smul]
  · exact absurd h2 (by exact_mod_cast Fintype.card_ne_zero)

/-- **The carry takes the questions to the questions, and keeps the trace of a product.** Two full
lists of finitely many questions, one at least; the same step goes with both; and the one list
allows no ways that the other does not. -/
theorem carry_keeps [Fintype Q] [Nonempty Q] (hE : FullList E) (hF : FullList F)
    (h : (quantum E).one ⊆ (quantum F).one) {T : Both Q → Both Q} (hTE : GoesWith E T)
    (hTF : GoesWith F T) {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦ : ∀ X o, (Φ X * withOne F o).trace = (X * withOne E o).trace) :
    (∀ o, Φ (withOne E o) = withOne F o) ∧ ∀ X Y, (Φ X * Φ Y).trace = (X * Y).trace := by
  have hn := hE.nonempty
  have hm := hF.nonempty
  have htr : ∀ X, (Φ X).trace = X.trace := fun X => by
    have h3 : (Φ X * 1).trace = (X * 1).trace := hΦ X none
    rwa [Matrix.mul_one, Matrix.mul_one] at h3
  -- the way back
  obtain ⟨Ψ, hΨ⟩ := exists_carry (E := F) hE
  have hback : ∀ Y, Φ (Ψ Y) = Y := fun Y => list_tells hF fun o => by rw [hΦ, hΨ]
  have hcard : Fintype.card n = Fintype.card m :=
    Nat.pow_left_injective two_ne_zero (hE.card_add_one.symm.trans hF.card_add_one)
  -- it goes along with `r s - s r`
  have hcom : ∀ r s, Φ (r * s - s * r) = Φ r * Φ s - Φ s * Φ r := by
    intro r s
    have h1 := between hE hF h hTE hTF hΦ none r s
    change Φ (r * 1 * s - s * 1 * r) = Φ r * 1 * Φ s - Φ s * 1 * Φ r at h1
    simpa only [Matrix.mul_one] using h1
  -- the matrix one goes to the matrix one
  have hone : Φ 1 = 1 := by
    refine sub_eq_zero.mp (eq_zero_of_commutes (fun Y => ?_) ?_)
    · have h1 := hcom (Ψ Y) 1
      rw [Matrix.mul_one, Matrix.one_mul, sub_self, map_zero, hback] at h1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        sub_eq_zero.mp h1.symm]
    · rw [Matrix.trace_sub, htr, Matrix.trace_one, Matrix.trace_one, hcard, sub_self]
  -- the questions go to the questions
  have hq : ∀ o, Φ (withOne E o) = withOne F o := by
    intro o
    refine sub_eq_zero.mp (eq_zero_of_commutes (fun Y => ?_) ?_)
    · have h1 := between hE hF h hTE hTF hΦ o (Ψ Y) 1
      have h2 := hcom (Ψ Y) (withOne E o)
      rw [Matrix.mul_one, Matrix.one_mul, hone, hback, Matrix.mul_one, Matrix.one_mul] at h1
      rw [hback, h1] at h2
      rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_sub_iff_sub_eq_sub]
      exact h2.symm
    · have h1 := hΦ 1 o
      rw [hone, Matrix.one_mul, Matrix.one_mul] at h1
      rw [Matrix.trace_sub, htr, h1, sub_self]
  refine ⟨hq, fun X Y => ?_⟩
  -- the trace of a product, first with the questions, then with all matrices
  have h1 : (Matrix.traceLinearMap m ℂ ℂ).comp ((LinearMap.mulLeft ℂ (Φ X)).comp Φ) =
      (Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ X) := by
    refine LinearMap.ext_on (top_le_iff.mp hE.enough) ?_
    rintro _ ⟨o, rfl⟩
    change (Φ X * Φ (withOne E o)).trace = (X * withOne E o).trace
    rw [hq, hΦ]
  exact LinearMap.congr_fun h1 Y

/-- **The same step, the same ways.** Two full lists of finitely many questions, one at least; the
same step goes with both; and the one list allows no ways that the other does not. Then the two
lists allow the same ways of one thing. -/
theorem same_ways_of_same_step [Fintype Q] [Nonempty Q] (hE : FullList E) (hF : FullList F)
    (h : (quantum E).one ⊆ (quantum F).one) {T : Both Q → Both Q} (hTE : GoesWith E T)
    (hTF : GoesWith F T) : (quantum E).one = (quantum F).one := by
  refine h.antisymm ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs : Density s := hs
  obtain ⟨Φ, hΦ⟩ := exists_carry (E := E) hF
  obtain ⟨Ψ, hΨ⟩ := exists_carry (E := F) hE
  have hback : Φ (Ψ s) = s := list_tells hF fun o => by rw [hΦ, hΨ]
  obtain ⟨-, h1⟩ := carry_keeps hE hF h hTE hTF hΦ
  have hr : Density (Ψ s) := by
    refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mpr fun x => ?_, ?_⟩
    · have h2 := Matrix.posSemidef_vecMulVec_self_star x
      have h3 := trace_mul_nonneg hs.not_below (carry_posSemidef hE hF h hΦ h2)
      rw [← hback, h1, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h3
      exact h3
    · have h2 : (Ψ s * 1).trace = (s * 1).trace := hΨ s none
      rwa [Matrix.mul_one, Matrix.mul_one, hs.trace_one] at h2
  refine ⟨Ψ s, hr, ?_⟩
  rw [← (carry_density hE hF h hΦ hr).2, hback]

/-- **The step settles the list, but for the coordinates.** Two full lists of finitely many
questions, one at least; the same step goes with both; and the one list allows no ways that the
other does not. Then there is a change of coordinates `V` that stretches nothing, such that for each
question the matrix of the second list is that of the first in the new coordinates. -/
theorem list_settled_by_the_step [Fintype Q] [Nonempty Q] (hE : FullList E) (hF : FullList F)
    (h : (quantum E).one ⊆ (quantum F).one) {T : Both Q → Both Q} (hTE : GoesWith E T)
    (hTF : GoesWith F T) :
    ∃ V : Matrix m n ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ q, F q = V * E q * Vᴴ := by
  obtain ⟨V, hV, hV', h1 | h1⟩ := list_settled hE hF (same_ways_of_same_step hE hF h hTE hTF)
  · exact ⟨V, hV, hV', h1⟩
  -- turned over: this cannot be, for then `r s - s r` would go to its opposite
  exfalso
  obtain ⟨Φ, hΦ⟩ := exists_carry (E := E) hF
  obtain ⟨h2, h3⟩ := carry_keeps hE hF h hTE hTF hΦ
  have h4 : ∀ X, Φ X = V * Xᵀ * Vᴴ := by
    let Φ' : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
      ((mulRightLinearMap m ℂ Vᴴ).comp (mulLeftLinearMap n ℂ V)).comp
        (Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap
    have h5 : Φ = Φ' := by
      refine LinearMap.ext_on (top_le_iff.mp hE.enough) ?_
      rintro _ ⟨o, rfl⟩
      change Φ (withOne E o) = V * (withOne E o)ᵀ * Vᴴ
      rw [h2]
      rcases o with _ | q
      · change 1 = V * (1 : Matrix n n ℂ)ᵀ * Vᴴ
        rw [Matrix.transpose_one, Matrix.mul_one, hV']
      · exact h1 q
    exact fun X => LinearMap.congr_fun h5 X
  have h5 : ∀ r s, Φ r * Φ s = Φ (s * r) := by
    intro r s
    rw [h4, h4, h4, Matrix.transpose_mul]
    calc V * rᵀ * Vᴴ * (V * sᵀ * Vᴴ) = V * rᵀ * (Vᴴ * V) * sᵀ * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (rᵀ * sᵀ) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h6 : ∀ r s, Φ (r * s - s * r) = 0 := by
    intro r s
    have h7 := between hE hF h hTE hTF hΦ none r s
    change Φ (r * 1 * s - s * 1 * r) = Φ r * 1 * Φ s - Φ s * 1 * Φ r at h7
    simp only [Matrix.mul_one] at h7
    rw [h5, h5, ← map_sub, ← neg_sub (r * s) (s * r), map_neg] at h7
    have h8 : (2 : ℂ) • Φ (r * s - s * r) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h7
    exact (smul_eq_zero.mp h8).resolve_left two_ne_zero
  -- there are two levels at least, for there is a question
  have hcard : 1 < Fintype.card n := by
    have h7 := hE.card_add_one
    have h8 : 0 < Fintype.card Q := Fintype.card_pos
    by_contra h9
    have h10 : Fintype.card n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hcard
  have h7 := h3 (Matrix.single i j 1 * Matrix.single j i 1 - Matrix.single j i 1 *
    Matrix.single i j 1) (Matrix.single i i 1)
  rw [h6, Matrix.zero_mul, Matrix.trace_zero, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, Matrix.sub_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, sub_zero, Matrix.trace_single_eq_same] at h7
  norm_num at h7

end Lists

end Several

/-! ## For kinds of thing -/

section Kinds

variable {Q : Type} [Fintype Q] [Nonempty Q] {K : KindOfThing Q} {N N' : ℕ}
  {E : Q → Matrix (Fin N) (Fin N) ℂ} {F : Q → Matrix (Fin N') (Fin N') ℂ}

omit [Fintype Q] [Nonempty Q] in
theorem mem_one_iff (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Way Q) :
    x ∈ (quantum E).one ↔ rowOfOne x ∈ quantumRows E 1 := by
  rw [← quantumMany_one]
  exact mem_one (quantumMany E) x

/-- For a kind of thing that meets the four demands there is a list with which what can come about
for one thing is all of the ways of one quantum thing, and which allows no ways that another list
that goes with this kind of thing does not. -/
theorem exists_least_list (hK : ∀ i, Asks K i) : ∃ M, ∃ G : Q → Matrix (Fin M) (Fin M) ℂ,
    FullList G ∧ HalfTradedAs G K ∧ closure {w : Row Q 1 | ComesAbout K 1 w} = quantumRows G 1 ∧
      ∀ {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}, FullList E → HalfTradedAs E K →
        (quantum G).one ⊆ (quantum E).one := by
  obtain ⟨M, -, G, hG, hKG, h1⟩ := one_thing_comes_about Q K hK
  refine ⟨M, G, hG, hKG, h1, fun {N E} hE hKE x hx => ?_⟩
  rw [mem_one_iff, ← h1] at hx
  rw [mem_one_iff]
  exact closure_of_what_comes_about hE hKE 1 hx

/-- **The number of levels and the list are settled, but for the coordinates.** Take a kind of thing
with a finite list of questions, one at least, that meets the four demands. If it is half traded as
quantum things with `N` levels that are asked the full list `E`, and also as quantum things with
`N'` levels that are asked the full list `F`, then `N` is `N'`, and there is a change of coordinates
`V` that stretches nothing, such that for each question the matrix in `F` is the one in `E`, in the
new coordinates. -/
theorem settled_but_for_coordinates (hK : ∀ i, Asks K i) (hE : FullList E) (hF : FullList F)
    (hKE : HalfTradedAs E K) (hKF : HalfTradedAs F K) :
    N = N' ∧ ∃ V : Matrix (Fin N') (Fin N) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ q, F q = V * E q * Vᴴ := by
  obtain ⟨M, G, hG, hKG, -, h1⟩ := exists_least_list hK
  obtain ⟨V, hV, hV', h2⟩ := list_settled_by_the_step hG hE (h1 hE hKE) hKG.2 hKE.2
  obtain ⟨W, hW, hW', h3⟩ := list_settled_by_the_step hG hF (h1 hF hKF) hKG.2 hKF.2
  refine ⟨?_, W * Vᴴ, ?_, ?_, fun q => ?_⟩
  · have h4 := hE.card_add_one.symm.trans hF.card_add_one
    rw [Fintype.card_fin, Fintype.card_fin] at h4
    exact Nat.pow_left_injective two_ne_zero h4
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V * Wᴴ * (W * Vᴴ) = V * (Wᴴ * W) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hV']
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc W * Vᴴ * (V * Wᴴ) = W * (Vᴴ * V) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hW']
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h2, h3]
    calc W * G q * Wᴴ = W * (Vᴴ * V) * G q * (Vᴴ * V) * Wᴴ := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]
      _ = W * Vᴴ * (V * G q * Vᴴ) * (V * Wᴴ) := by simp only [Matrix.mul_assoc]

/-- **Everything comes about for one thing, whichever list one takes.** Take a kind of thing with a
finite list of questions, one at least, that meets the four demands, and any full list with which it
is half traded as quantum things are. Then what can come about for one thing by steps, by tosses and
by asking other things, the rim counted in, are all the ways of one such quantum thing. -/
theorem everything_comes_about_for_one (hK : ∀ i, Asks K i) (hE : FullList E)
    (hKE : HalfTradedAs E K) : closure {w : Row Q 1 | ComesAbout K 1 w} = quantumRows E 1 := by
  obtain ⟨M, G, hG, hKG, h1, h2⟩ := exists_least_list hK
  refine (closure_of_what_comes_about hE hKE 1).antisymm fun w hw => ?_
  have h3 := same_ways_of_same_step hG hE (h2 hE hKE) hKG.2 hKE.2
  have h4 : rowOfOne (fun q a => w (fun _ => q) fun _ => a) = w := rowOfOne_back w
  rw [← h4, ← mem_one_iff, ← h3, mem_one_iff, ← h1, h4] at hw
  exact hw

end Kinds

end HalfATrade
