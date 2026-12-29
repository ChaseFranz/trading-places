import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TradingPlaces.Proof.HalfATradeLevels
import TradingPlaces.Proof.JustQuantumSettled
import TradingPlaces.Proof.JustQuantumWords

/-!
# Whatever else there is: a cheaper demand for two (part 3)

A hostile reader (AI) of part 3 found this demand and its proof while looking for something cheaper than
*things of things are things*. The words were not saved before the proof.

*The sentence as it stood then:* **Two things can trade places in two equal steps, whatever else there is.**

*Still a thing* (demand 4) is asked of a thing that is alone with the other. Here the same is asked of a thing
that is one of two: one of two takes a step with a third thing; when the third has answered, the two are still
two. Nothing new can be done, no second kind of thing is spoken of, and no step of pairs is asked for.
-/

namespace HalfATrade

open Levels

variable {Q : Type*}

/-- How likely the one says `a` if it is asked `p`. -/
def oneSays (s : Both Q) (p : Q) (a : Bool) : ℝ := otherSays (trade s) p a

/-- What the other is like once the one, asked `p`, has said `a`. -/
noncomputable def otherOnceHeard (s : Both Q) (p : Q) (a : Bool) : Way Q := onceHeard (trade s) p a

/-- **A rule** tells how likely a yes is from the chances of the list: `f none`, and for each question `q` the
number `f (some q)` times the chance of its yes. -/
def yesBy [Fintype Q] (f : Option Q → ℝ) (x : Way Q) : ℝ := f none + ∑ q, f (some q) * x q true

/-- **With a third thing.** Two are together in the way `s`; a third is by itself in the way `c`. The second and
the third take a step, whatever the first is like. This is how likely it then is that the first says `a` to `p`,
the second says `b` to `q`, and the third says yes by the rule `f`. -/
noncomputable def withAThird [Fintype Q] (W : World Q) (s : Both Q) (c : Way Q) (f : Option Q → ℝ) :
    Both Q := fun p a q b =>
  let t := W.step (onTheirOwn (otherOnceHeard s p a) c)
  oneSays s p a * (oneSays t q b * yesBy f (otherOnceHeard t q b))

/-- **Still two.** One of two takes a step with a third thing. When the third has answered, whatever it was asked,
the two are in one of the ways in which two can be together. (`m` is how likely the third says yes.) -/
def StillTwo [Fintype Q] (W : World Q) : Prop :=
  ∀ s ∈ W.two, ∀ c ∈ W.one, ∀ f : Option Q → ℝ, (∀ x ∈ W.one, 0 ≤ yesBy f x ∧ yesBy f x ≤ 1) →
    ∀ m : ℝ, m ≠ 0 → (∀ p q, withAThird W s c f p true q true + withAThird W s c f p true q false +
        withAThird W s c f p false q true + withAThird W s c f p false q false = m) →
      (fun p a q b => withAThird W s c f p a q b / m) ∈ W.two

/-- **J'. Whatever else there is.** If all demands but the last are met, and if two are still two when one of them
has taken a step with a third and the third has answered, then two can be together in just the ways of two quantum
things. (The conclusion is word for word that of `HowTwoCanBeTogether`.) -/
def WhateverElseThereIs : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : World Q), (∀ i, i ≠ 8 → Demand W i) →
    StillTwo W → ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      closure W.one = (quantum E).one ∧ closure W.two = (quantum E).two ∧
        ∀ s ∈ W.two, W.step s = (quantum E).step s

/-- **K'. It can be.** Quantum things meet *still two*. -/
def QuantumThingsAreStillTwo : Prop :=
  ∀ N, 2 ≤ N → ∀ (Q : Type) [Fintype Q] (E : Q → Matrix (Fin N) (Fin N) ℂ), FullList E → StillTwo (quantum E)

end HalfATrade


/-!
A vector of two N-level things is an N by N matrix `Z`. What is done to one hand alone is a row or a column
operation; half the trade is `Z - i Zᵀ`. These, sizes and limits lead from one entry on the diagonal to every
matrix.
-/

namespace StillTwo

open Matrix Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A set of matrices that is kept by row and column operations, by half the trade, by sizes and limits. -/
structure Reach (V : Set (Matrix n n ℂ)) : Prop where
  closed : IsClosed V
  size : ∀ c : ℂ, ∀ Z ∈ V, c • Z ∈ V
  left : ∀ i j, i ≠ j → ∀ t : ℂ, ∀ Z ∈ V, transvection i j t * Z ∈ V
  right : ∀ i j, i ≠ j → ∀ t : ℂ, ∀ Z ∈ V, Z * transvection i j t ∈ V
  step : ∀ Z ∈ V, Z - I • Zᵀ ∈ V
  start : ∀ i, ∀ x : ℂ, Matrix.single i i x ∈ V

/-- A diagonal matrix with nought at `i` is nought when met with an entry of that row or column. -/
theorem diag_mul_single {r : n → ℂ} {i : n} (h : r i = 0) (j : n) (c : ℂ) :
    diagonal r * Matrix.single i j c = 0 := by
  ext p q
  by_cases hp : p = i
  · subst hp; simp [diagonal_mul, h]
  · simp [diagonal_mul, Ne.symm hp]

theorem single_mul_diag {r : n → ℂ} {j : n} (h : r j = 0) (i : n) (c : ℂ) :
    Matrix.single i j c * diagonal r = 0 := by
  ext p q
  by_cases hq : q = j
  · subst hq; simp [mul_diagonal, h]
  · simp [mul_diagonal, Ne.symm hq]

/-- One more entry on the diagonal. -/
theorem Reach.one_more {V : Set (Matrix n n ℂ)} (hV : Reach V) {i j : n} (hij : i ≠ j) {r : n → ℂ}
    (hi : r i = 0) (hj : r j = 0) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ a : ℂ, a ≠ 0 → diagonal r + Matrix.single i i a ∈ V) :
    diagonal ((1 - I) • r) + Matrix.single i i x + Matrix.single j j y ∈ V := by
  obtain ⟨a, ha⟩ := IsAlgClosed.isSquare (-I * x * y)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [hx, hy] at ha
  have hji : j ≠ i := hij.symm
  have h0 := h a ha0
  -- the entry moves from (i,i) to (i,j)
  have h2 : diagonal r + Matrix.single i j a ∈ V := by
    have h1 := hV.right j i hji (-1) _ (hV.right i j hij 1 _ h0)
    convert h1 using 1
    simp only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, diag_mul_single hi,
      diag_mul_single hj, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
      add_zero, zero_add, mul_one, mul_neg]
    rw [← Matrix.single_neg]
    abel
  -- half the trade
  have h3 : diagonal ((1 - I) • r) + Matrix.single i j a - Matrix.single j i (I * a) ∈ V := by
    have h1 := hV.step _ h2
    convert h1 using 1
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp [Matrix.single_apply]
      ring
    · simp [Matrix.single_apply, hpq, diagonal_apply_ne]
  have ri : ((1 - I) • r) i = 0 := by simp [hi]
  have rj : ((1 - I) • r) j = 0 := by simp [hj]
  -- three row and column operations
  have h4 : diagonal ((1 - I) • r) + Matrix.single i i x + Matrix.single i j a
      - Matrix.single j i (I * a) ∈ V := by
    have h1 := hV.left i j hij (I * x / a) _ h3
    convert h1 using 1
    simp only [transvection, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
      single_mul_diag rj, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hji, add_zero, zero_add]
    have e : I * x / a * (I * a) = -x := by
      field_simp
      linear_combination I_mul_I
    rw [e, ← Matrix.single_neg]
    abel
  have h5 : diagonal ((1 - I) • r) + Matrix.single i i x + Matrix.single j j y
      - Matrix.single j i (I * a) ∈ V := by
    have h1 := hV.right i j hij (-a / x) _ h4
    convert h1 using 1
    simp only [transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul,
      diag_mul_single ri, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hji, add_zero, zero_add]
    have e1 : x * (-a / x) = -a := by field_simp
    have e2 : I * a * (-a / x) = -y := by
      have : I * a * (-a / x) = -(I * (a * a)) / x := by ring
      rw [this, ← ha]
      field_simp
      linear_combination I_mul_I
    rw [e1, e2, ← Matrix.single_neg, ← Matrix.single_neg]
    abel
  have h6 := hV.left j i hji (I * a / x) _ h5
  convert h6 using 1
  simp only [transvection, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
    single_mul_diag ri, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij, add_zero, zero_add,
    sub_zero]
  have e : I * a / x * x = I * a := by field_simp
  rw [e]
  abel

/-- Every diagonal matrix with entries other than nought in just the places `s`. -/
theorem Reach.some_diagonal {V : Set (Matrix n n ℂ)} (hV : Reach V) (s : Finset n) (hs : s.Nonempty) :
    ∀ D : n → ℂ, (∀ k ∈ s, D k ≠ 0) → (∀ k, k ∉ s → D k = 0) → diagonal D ∈ V := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro D _ h0
    convert hV.start i (D i) using 1
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hp : p = i
      · subst hp; simp
      · simp [Ne.symm hp, h0 p (by simpa using hp)]
    · rw [diagonal_apply_ne _ hpq, Matrix.single_apply]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hpq
      · rfl
  | cons j s hj hs ih =>
    intro D h1 h0
    obtain ⟨i, hi⟩ := hs
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hI : (1 - I : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    let r : n → ℂ := fun k => if k = i ∨ k = j then 0 else (1 - I)⁻¹ * D k
    have key := hV.one_more hij (r := r) (by simp [r]) (by simp [r])
      (h1 i (by simp [hi])) (h1 j (by simp)) (fun a ha => by
        have := ih (r + Pi.single i a) (fun k hk => by
          by_cases hki : k = i
          · subst hki; simpa [r] using ha
          · have hkj : k ≠ j := fun h => hj (h ▸ hk)
            simpa [r, hki, hkj, hI] using h1 k (by simp [hk])) (fun k hk => by
          have hki : k ≠ i := fun h => hk (h ▸ hi)
          by_cases hkj : k = j
          · subst hkj; simp [r, hki]
          · simp [r, hki, hkj, h0 k (by simp [hk, hkj])])
        convert this using 1
        rw [← Matrix.diagonal_single, Matrix.diagonal_add]
        rfl)
    convert key using 1
    rw [← Matrix.diagonal_single, ← Matrix.diagonal_single, Matrix.diagonal_add, Matrix.diagonal_add]
    congr 1
    funext k
    by_cases hki : k = i
    · subst hki; simp [r, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [r, hki]
      · simp [r, hki, hkj, hI]

/-- **Every matrix is reached.** -/
theorem Reach.all [Nonempty n] {V : Set (Matrix n n ℂ)} (hV : Reach V) (Z : Matrix n n ℂ) : Z ∈ V := by
  have hD : ∀ D : n → ℂ, diagonal D ∈ V := by
    intro D
    have hc : IsClosed {D : n → ℂ | diagonal D ∈ V} := hV.closed.preimage (Continuous.matrix_diagonal continuous_id)
    have hd : Dense (Set.pi Set.univ (fun _ : n => ({0}ᶜ : Set ℂ))) :=
      dense_pi _ fun _ _ => dense_compl_singleton 0
    have hsub : Set.pi Set.univ (fun _ : n => ({0}ᶜ : Set ℂ)) ⊆ {D : n → ℂ | diagonal D ∈ V} := by
      intro D hD
      exact hV.some_diagonal Finset.univ Finset.univ_nonempty D (fun k _ => hD k (Set.mem_univ k))
        (fun k hk => absurd (Finset.mem_univ k) hk)
    have := (hd.mono hsub).closure_eq
    rw [hc.closure_eq] at this
    exact this.ge (Set.mem_univ D)
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec Z
  have hl : ∀ (L : List (TransvectionStruct n ℂ)) (Y : Matrix n n ℂ), Y ∈ V →
      (L.map TransvectionStruct.toMatrix).prod * Y ∈ V := by
    intro L
    induction L with
    | nil => intro Y hY; simpa using hY
    | cons t L ih =>
      intro Y hY
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      exact hV.left t.i t.j t.hij t.c _ (ih Y hY)
  have hr : ∀ (L : List (TransvectionStruct n ℂ)) (Y : Matrix n n ℂ), Y ∈ V →
      Y * (L.map TransvectionStruct.toMatrix).prod ∈ V := by
    intro L
    induction L with
    | nil => intro Y hY; simpa using hY
    | cons t L ih =>
      intro Y hY
      rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
      exact ih _ (hV.right t.i t.j t.hij t.c _ hY)
  rw [h]
  exact hr L' _ (hl L _ (hD D))

end StillTwo


/-!
Still two: a cheaper demand that settles in which ways two can be together. Terms of matrices.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- What becomes of the second of two when it has taken the step with a third thing that was in the way
`c c*`, and the third has then said yes to `φ φ*` (up to a number). -/
def met (c φ : n → ℂ) : Matrix n n ℂ := (star φ ⬝ᵥ c) • 1 - I • vecMulVec c (star φ)

/-- **The ways of two,** sizes counted in. `own`: two can be together each on its own, both in the way `e_i`.
`aThing`: the one is a thing (no chance of it is below nought). `step`: half the trade leads from ways to ways.
`stillTwo`: if the second has taken a step with a third thing that was in the way `c c*`, and the third has given
one of the answers `e_j e_j*`, the two are still two. Only the answers of one orthonormal basis are asked for. -/
structure WaysOfTwo (K : Set (Matrix (n × n) (n × n) ℂ)) : Prop where
  closed : IsClosed K
  add : ∀ A ∈ K, ∀ B ∈ K, A + B ∈ K
  size : ∀ r : ℝ, 0 ≤ r → ∀ A ∈ K, r • A ∈ K
  own : ∀ i : n, Matrix.single i i (1 : ℂ) ⊗ₖ Matrix.single i i (1 : ℂ) ∈ K
  aThing : ∀ w ∈ K, ∀ i : n, 0 ≤ (w * (Matrix.single i i (1 : ℂ) ⊗ₖ 1)).trace
  step : ∀ w ∈ K, halfSwap n * w * (halfSwap n)ᴴ ∈ K
  stillTwo : ∀ w ∈ K, ∀ (c : n → ℂ) (j : n),
    (1 ⊗ₖ met c (Pi.single j 1)) * w * (1 ⊗ₖ met c (Pi.single j 1))ᴴ ∈ K

variable {K : Set (Matrix (n × n) (n × n) ℂ)}

/-- `G` keeps the ways of two. -/
def Keeps (K : Set (Matrix (n × n) (n × n) ℂ)) (G : Matrix (n × n) (n × n) ℂ) : Prop :=
  ∀ w ∈ K, G * w * Gᴴ ∈ K

omit [DecidableEq n] in
theorem Keeps.mul {G H : Matrix (n × n) (n × n) ℂ} (hG : Keeps K G) (hH : Keeps K H) :
    Keeps K (G * H) := by
  intro w hw
  have e : G * H * w * (G * H)ᴴ = G * (H * w * Hᴴ) * Gᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact hG _ (hH w hw)

theorem WaysOfTwo.keeps_size (h : WaysOfTwo K) {G : Matrix (n × n) (n × n) ℂ} (hG : Keeps K G) (c : ℂ) :
    Keeps K (c • G) := by
  intro w hw
  have h1 := h.size (normSq c) (normSq_nonneg c) _ (hG w hw)
  convert h1 using 1
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext p q
  simp [normSq_eq_conj_mul_self, mul_comm]

theorem WaysOfTwo.keeps_swap (h : WaysOfTwo K) : Keeps K (swap n) := by
  rw [← halfSwap_mul_halfSwap]
  exact Keeps.mul h.step h.step

theorem WaysOfTwo.keeps_back (h : WaysOfTwo K) : Keeps K (halfSwap n)ᴴ := by
  rw [← swap_mul_halfSwap]
  exact h.keeps_swap.mul h.step

/-- One hand after the other. -/
theorem second_mul {A B : Matrix n n ℂ} (hA : Keeps K (1 ⊗ₖ A)) (hB : Keeps K (1 ⊗ₖ B)) :
    Keeps K (1 ⊗ₖ (A * B)) := by
  have h := hA.mul hB
  rwa [← mul_kronecker_mul, Matrix.one_mul] at h

theorem met_self (k : n) :
    met (Pi.single k 1) (Pi.single k 1) = diagonal (fun l => if l = k then 1 - I else 1) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    by_cases hp : p = k
    · subst hp; simp [met, vecMulVec_apply]
    · simp [met, vecMulVec_apply, hp]
  · by_cases hp : p = k
    · subst hp
      simp [met, vecMulVec_apply, hpq, Ne.symm hpq]
    · simp [met, vecMulVec_apply, hpq, hp]

/-- The numbers `1 - i` in the places `s` of the diagonal. -/
theorem WaysOfTwo.keeps_places (h : WaysOfTwo K) (s : Finset n) :
    Keeps K (1 ⊗ₖ diagonal (fun l : n => if l ∈ s then 1 - I else 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    simpa using hw
  | insert k s hk ih =>
    have h1 : Keeps K (1 ⊗ₖ met (Pi.single k 1) (Pi.single k 1)) := fun w hw => h.stillTwo w hw _ _
    have h2 := second_mul h1 ih
    rw [met_self, diagonal_mul_diagonal] at h2
    convert h2 using 3
    funext l
    by_cases hl : l = k
    · subst hl; simp [hk]
    · simp [hl]

/-- **Row operations of the second hand.** -/
theorem WaysOfTwo.keeps_second (h : WaysOfTwo K) {i j : n} (hij : i ≠ j) (t : ℂ) :
    Keeps K (1 ⊗ₖ transvection i j t) := by
  have h1 : Keeps K (1 ⊗ₖ met (Pi.single j 1 + Pi.single i ((1 + I) * t)) (Pi.single j 1)) :=
    fun w hw => h.stillTwo w hw _ _
  have h2 := h.keeps_size (second_mul h1 (h.keeps_places (Finset.univ.erase j))) (1 - I)⁻¹
  have hI : (1 - I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  convert h2 using 1
  rw [← kronecker_smul]
  congr 1
  rw [eq_inv_smul_iff₀ hI]
  have e1 : star (Pi.single j (1 : ℂ) : n → ℂ) ⬝ᵥ (Pi.single j 1 + Pi.single i ((1 + I) * t)) = 1 := by
    simp [dotProduct_add, hij]
  rw [met, e1]
  ext p q
  rw [mul_diagonal]
  simp only [transvection, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.single_apply, vecMulVec_apply, Pi.add_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul,
    Finset.mem_erase, Finset.mem_univ, and_true]
  have hI2 : I * I = -1 := I_mul_I
  by_cases hq : q = j
  · subst hq
    by_cases hp : p = q
    · subst hp
      simp [hij, Ne.symm hij]
    · by_cases hpi : p = i
      · subst hpi
        simp [hp]
        linear_combination t * hI2
      · simp [hp, hpi, Ne.symm hpi]
  · by_cases hp : p = q
    · subst hp
      simp [hq, Ne.symm hq]
    · simp [hp, hq, Ne.symm hq]

end StillTwo


/-!
Still two, second half: the ways of two are all matrices of pairs that are not below nought.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Set (Matrix (n × n) (n × n) ℂ)}

theorem WaysOfTwo.keeps_first (h : WaysOfTwo K) {i j : n} (hij : i ≠ j) (t : ℂ) :
    Keeps K (transvection i j t ⊗ₖ 1) := by
  have h1 := (h.keeps_swap.mul (h.keeps_second hij t)).mul h.keeps_swap
  rwa [swap_kronecker] at h1

omit [Fintype n] in
theorem transvection_conj (i j : n) (t : ℂ) : (transvection i j t)ᴴ = transvection j i (star t) := by
  simp [transvection, conjTranspose_add, conjTranspose_single]

omit [Fintype n] in
theorem transvection_turned (i j : n) (t : ℂ) : (transvection i j t)ᵀ = transvection j i t := by
  simp [transvection, transpose_add, transpose_single]

/-- A way on the rim, turned. -/
theorem pure_turn (G : Matrix (n × n) (n × n) ℂ) (v : n × n → ℂ) :
    G * vecMulVec v (star v) * Gᴴ = vecMulVec (G *ᵥ v) (star (G *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The chance of a rule on the rim, turned. -/
theorem chance_turn (G w : Matrix (n × n) (n × n) ℂ) (v : n × n → ℂ) :
    star (G *ᵥ v) ⬝ᵥ w *ᵥ (G *ᵥ v) = star v ⬝ᵥ (Gᴴ * w * G) *ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem swap_vec (Z : Matrix n n ℂ) : swap n *ᵥ vec Z = vec Zᵀ := by
  ext p
  simp [mulVec, dotProduct, swap_apply, vec]

/-- Half the trade of a vector of two, written as a matrix. -/
theorem half_vec (Z : Matrix n n ℂ) :
    halfSwap n *ᵥ vec Z = ((1 + I) / 2) • vec (Z - I • Zᵀ) := by
  rw [halfSwap_eq, smul_mulVec, sub_mulVec, one_mulVec, smul_mulVec, swap_vec, vec_sub, vec_smul]

theorem half_ne : ((1 + I) / 2 : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem left_vec (T Z : Matrix n n ℂ) : vec (T * Z) = (1 ⊗ₖ T) *ᵥ vec Z := by
  rw [kronecker_mulVec_vec, transpose_one, Matrix.mul_one]

theorem right_vec (T Z : Matrix n n ℂ) : vec (Z * T) = (Tᵀ ⊗ₖ 1) *ᵥ vec Z := by
  rw [kronecker_mulVec_vec, transpose_transpose, Matrix.one_mul]

/-- One entry on the diagonal is two on their own, both in the way `e_i`. -/
theorem single_vec (i : n) :
    vecMulVec (vec (Matrix.single i i (1 : ℂ))) (star (vec (Matrix.single i i (1 : ℂ)))) =
      Matrix.single i i (1 : ℂ) ⊗ₖ Matrix.single i i (1 : ℂ) := by
  have v : vec (Matrix.single i i (1 : ℂ)) = Pi.single (i, i) 1 := by
    funext p
    rcases eq_or_ne p.1 i with h1 | h1 <;> rcases eq_or_ne p.2 i with h2 | h2
    · simp [vec, h1, h2, Pi.single_apply, Prod.ext_iff]
    · simp [vec, h2, Matrix.single_apply, Ne.symm h2, Pi.single_apply, Prod.ext_iff]
    · simp [vec, h1, Matrix.single_apply, Ne.symm h1, Pi.single_apply, Prod.ext_iff]
    · simp [vec, h1, Matrix.single_apply, Ne.symm h1, Pi.single_apply, Prod.ext_iff]
  rw [v, single_kronecker_single, mul_one, ← Pi.single_star, star_one]
  exact (Matrix.single_eq_single_vecMulVec_single (i, i) (i, i)).symm

theorem size_vec (i : n) (x : ℂ) : vec (Matrix.single i i x) = x • vec (Matrix.single i i (1 : ℂ)) := by
  rw [← vec_smul, Matrix.smul_single, smul_eq_mul, mul_one]
/-- **All ways on the rim are there.** -/
theorem WaysOfTwo.rim [Nonempty n] (h : WaysOfTwo K) (Z : Matrix n n ℂ) :
    vecMulVec (vec Z) (star (vec Z)) ∈ K := by
  have key : ∀ (G : Matrix (n × n) (n × n) ℂ), Keeps K G → ∀ v : n × n → ℂ, vecMulVec v (star v) ∈ K →
      vecMulVec (G *ᵥ v) (star (G *ᵥ v)) ∈ K := by
    intro G hG v hv
    rw [← pure_turn]
    exact hG _ hv
  have k1 : Keeps K (1 : Matrix (n × n) (n × n) ℂ) := by
    intro w hw
    simpa using hw
  have hsize : ∀ c : ℂ, ∀ v : n × n → ℂ, vecMulVec v (star v) ∈ K →
      vecMulVec (c • v) (star (c • v)) ∈ K := by
    intro c v hv
    have := key _ (h.keeps_size k1 c) v hv
    rwa [smul_mulVec, one_mulVec] at this
  have hR : Reach {Z : Matrix n n ℂ | vecMulVec (vec Z) (star (vec Z)) ∈ K} := by
    refine ⟨h.closed.preimage ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold vec vecMulVec
      fun_prop
    · intro c Z hZ
      exact hsize c _ hZ
    · intro i j hij t Z hZ
      simp only [Set.mem_setOf_eq, left_vec]
      exact key _ (h.keeps_second hij t) _ hZ
    · intro i j hij t Z hZ
      simp only [Set.mem_setOf_eq, right_vec, transvection_turned]
      exact key _ (h.keeps_first hij.symm t) _ hZ
    · intro Z hZ
      have h1 := key _ h.step _ hZ
      rw [half_vec] at h1
      have h2 := hsize ((1 + I) / 2)⁻¹ _ h1
      rwa [smul_smul, inv_mul_cancel₀ half_ne, one_smul] at h2
    · intro i x
      rw [Set.mem_setOf_eq, size_vec]
      refine hsize x _ ?_
      rw [single_vec]
      exact h.own i
  exact hR.all Z

/-- **No rule on the rim goes below nought.** -/
theorem WaysOfTwo.no_less [Nontrivial n] (h : WaysOfTwo K) (Z : Matrix n n ℂ) :
    ∀ w ∈ K, 0 ≤ star (vec Z) ⬝ᵥ w *ᵥ vec Z := by
  have key : ∀ (G : Matrix (n × n) (n × n) ℂ), Keeps K Gᴴ → ∀ v : n × n → ℂ,
      (∀ w ∈ K, 0 ≤ star v ⬝ᵥ w *ᵥ v) → ∀ w ∈ K, 0 ≤ star (G *ᵥ v) ⬝ᵥ w *ᵥ (G *ᵥ v) := by
    intro G hG v hv w hw
    rw [chance_turn]
    have := hG w hw
    rw [conjTranspose_conjTranspose] at this
    exact hv _ this
  have hsize : ∀ c : ℂ, ∀ v : n × n → ℂ, (∀ w ∈ K, 0 ≤ star v ⬝ᵥ w *ᵥ v) →
      ∀ w ∈ K, 0 ≤ star (c • v) ⬝ᵥ w *ᵥ (c • v) := by
    intro c v hv w hw
    have h1 := hv w hw
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
    exact mul_nonneg (star_mul_self_nonneg c) h1
  have hR : Reach {Z : Matrix n n ℂ | ∀ w ∈ K, 0 ≤ star (vec Z) ⬝ᵥ w *ᵥ vec Z} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Set.setOf_forall]
      refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
      refine isClosed_le continuous_const ?_
      unfold vec dotProduct mulVec dotProduct
      fun_prop
    · intro c Z hZ
      exact hsize c _ hZ
    · intro i j hij t Z hZ
      simp only [Set.mem_setOf_eq, left_vec]
      refine key _ ?_ _ hZ
      rw [conjTranspose_kronecker, conjTranspose_one, transvection_conj]
      exact h.keeps_second hij.symm _
    · intro i j hij t Z hZ
      simp only [Set.mem_setOf_eq, right_vec, transvection_turned]
      refine key _ ?_ _ hZ
      rw [conjTranspose_kronecker, conjTranspose_one, transvection_conj]
      exact h.keeps_first hij _
    · intro Z hZ
      have h1 := key _ h.keeps_back _ hZ
      rw [half_vec] at h1
      have h2 := hsize ((1 + I) / 2)⁻¹ _ h1
      rwa [smul_smul, inv_mul_cancel₀ half_ne, one_smul] at h2
    · intro i x
      rw [Set.mem_setOf_eq, size_vec]
      refine hsize x _ fun w hw => ?_
      -- a third thing in another way `e_j`, asked for `e_i`
      obtain ⟨j, hj⟩ := exists_ne i
      have hm : met (Pi.single j 1) (Pi.single i 1) = -I • Matrix.single j i (1 : ℂ) := by
        have e : star (Pi.single i (1 : ℂ) : n → ℂ) ⬝ᵥ Pi.single j 1 = 0 := by simp [hj]
        rw [met, e, zero_smul, zero_sub, neg_smul, Matrix.single_eq_single_vecMulVec_single]
        simp [← Pi.single_star]
      have h1 := h.aThing _ (h.stillTwo w hw (Pi.single j 1) i) i
      rw [hm] at h1
      have e2 : ((1 : Matrix n n ℂ) ⊗ₖ (-I • Matrix.single j i (1 : ℂ)) * w *
          ((1 : Matrix n n ℂ) ⊗ₖ (-I • Matrix.single j i (1 : ℂ)))ᴴ *
            (Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ))).trace =
          (w * (Matrix.single i i (1 : ℂ) ⊗ₖ Matrix.single i i (1 : ℂ))).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
          conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
        congr 3
        · simp
        · simp [conjTranspose_smul, conjTranspose_single, smul_smul]
      rw [e2, ← single_vec, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h1
      exact h1
  exact hR.all Z

/-- **Still two is enough.** If two can be together each on its own, if the one of two is a thing, if half the
trade and *still two* keep the ways of two, and if tosses, sizes and the rim are counted in, the ways of two are
all matrices of pairs that are not below nought, and no others. -/
theorem still_two_is_enough [Nontrivial n] (h : WaysOfTwo K) :
    K = {R : Matrix (n × n) (n × n) ℂ | R.PosSemidef} := by
  ext R
  constructor
  · intro hR
    rw [Set.mem_setOf_eq, posSemidef_iff_dotProduct_mulVec_of_complex]
    intro x
    exact h.no_less (Matrix.of fun i j => x (j, i)) R hR
  · intro hR
    open scoped MatrixOrder in
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.PosSemidef.nonneg hR)
    have h0 : (0 : Matrix (n × n) (n × n) ℂ) ∈ K := by
      obtain ⟨i⟩ := (inferInstance : Nonempty n)
      simpa using h.size 0 le_rfl _ (h.own i)
    have e : R = ∑ k, vecMulVec (star (C k)) (star (star (C k))) := by
      rw [hC, star_eq_conjTranspose]
      ext p q
      simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
    rw [e]
    refine Finset.sum_induction _ (· ∈ K) (fun a b ha hb => h.add a ha b hb) h0 fun k _ => ?_
    exact h.rim (Matrix.of fun i j => star (C k) (j, i))

end StillTwo



/-!
Bridge, part one: what a step with a third thing, and its answer, does to the matrix of two.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_swap_mul (P T : Matrix n n ℂ) : (swap n * (P ⊗ₖ T)).trace = (P * T).trace := by
  rw [swap_mul]
  simp only [trace, diag, submatrix_apply, id, kroneckerMap_apply, Fintype.sum_prod_type, Prod.swap,
    Matrix.mul_apply]
  exact Finset.sum_comm

/-- Two that were each on their own, after half the trade, met with two rules. -/
theorem half_trace (X r B F : Matrix n n ℂ) :
    (halfSwap n * (X ⊗ₖ r) * (halfSwap n)ᴴ * (B ⊗ₖ F)).trace =
      (1 / 2 : ℂ) * ((X * B).trace * (r * F).trace + (r * B).trace * (X * F).trace
        + I * ((X * (F * r * B)).trace - (X * (B * r * F)).trace)) := by
  have e1 : (X ⊗ₖ r * swap n * (B ⊗ₖ F)).trace = (X * (F * r * B)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← mul_kronecker_mul, trace_swap_mul]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : (swap n * (X ⊗ₖ r) * (B ⊗ₖ F)).trace = (X * (B * r * F)).trace := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, trace_swap_mul]
    simp only [Matrix.mul_assoc]
  rw [halfSwap_turn, swap_kronecker]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul, smul_eq_mul,
    e1, e2, ← mul_kronecker_mul, trace_kronecker]
  ring

/-- **What is left of two** in the matrix `R`, when the second has taken the step with a third thing in the way
`r`, and the third has said yes by the rule with the matrix `F` (sizes counted in). -/
noncomputable def dealt (r F : Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) : Matrix (n × n) (n × n) ℂ :=
  (1 / 2 : ℂ) • ((r * F).trace • R + rest R F ⊗ₖ r + I • (R * (1 ⊗ₖ (F * r)) - (1 ⊗ₖ (r * F)) * R))

theorem dealt_trace (r F A B : Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) :
    (dealt r F R * (A ⊗ₖ B)).trace =
      (1 / 2 : ℂ) * ((R * (A ⊗ₖ B)).trace * (r * F).trace + (r * B).trace * (R * (A ⊗ₖ F)).trace
        + I * ((R * (A ⊗ₖ (F * r * B))).trace - (R * (A ⊗ₖ (B * r * F))).trace)) := by
  have e1 : (R * ((1 : Matrix n n ℂ) ⊗ₖ (F * r)) * (A ⊗ₖ B)).trace = (R * (A ⊗ₖ (F * r * B))).trace := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have e2 : (((1 : Matrix n n ℂ) ⊗ₖ (r * F)) * R * (A ⊗ₖ B)).trace = (R * (A ⊗ₖ (B * r * F))).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  simp only [dealt, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul,
    smul_eq_mul, e1, e2, ← mul_kronecker_mul, trace_kronecker, trace_rest_mul]
  ring

/-- **The two agree:** if `Y` is the second once the first has given the answer `A`, the step of the second and
the third, met with `B` and `F`, gives what `dealt` gives for `A` and `B`. -/
theorem dealt_agrees {Y A : Matrix n n ℂ} {R : Matrix (n × n) (n × n) ℂ}
    (hY : ∀ C, (Y * C).trace = (R * (A ⊗ₖ C)).trace) (r F B : Matrix n n ℂ) :
    (halfSwap n * (Y ⊗ₖ r) * (halfSwap n)ᴴ * (B ⊗ₖ F)).trace = (dealt r F R * (A ⊗ₖ B)).trace := by
  rw [half_trace, dealt_trace, hY, hY, hY, hY]

/-- Matrices of pairs are told by their traces with products. -/
theorem same_of_traces {R T : Matrix (n × n) (n × n) ℂ}
    (h : ∀ A B : Matrix n n ℂ, (R * (A ⊗ₖ B)).trace = (T * (A ⊗ₖ B)).trace) : R = T := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h1 := h (Matrix.single k i 1) (Matrix.single l j 1)
  rw [single_kronecker_single, trace_mul_single, trace_mul_single] at h1
  simpa using h1

omit [Fintype n] [DecidableEq n] in
theorem kron_sub (A B C : Matrix n n ℂ) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext p q
  simp [mul_sub]

theorem met_around (c φ : n → ℂ) (B : Matrix n n ℂ) :
    (met c φ)ᴴ * B * met c φ =
      (vecMulVec c (star c) * vecMulVec φ (star φ)).trace • B +
        (vecMulVec c (star c) * B).trace • vecMulVec φ (star φ) +
        I • (vecMulVec φ (star φ) * vecMulVec c (star c) * B -
          B * vecMulVec c (star c) * vecMulVec φ (star φ)) := by
  have ha : star (star φ ⬝ᵥ c) = star c ⬝ᵥ φ := by rw [star_dotProduct, star_star]
  have h1 : (met c φ)ᴴ = (star c ⬝ᵥ φ) • (1 : Matrix n n ℂ) + I • vecMulVec φ (star c) := by
    simp [met, conjTranspose_sub, conjTranspose_smul, conjTranspose_vecMulVec, ha, sub_eq_add_neg]
  have h2 : vecMulVec φ (star c) * B * vecMulVec c (star φ) =
      (vecMulVec c (star c) * B).trace • vecMulVec φ (star φ) := by
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_comm c]
    ext p q
    simp [vecMulVec_apply]
    ring
  have h3 : vecMulVec φ (star φ) * vecMulVec c (star c) * B = (star φ ⬝ᵥ c) • (vecMulVec φ (star c) * B) := by
    rw [vecMulVec_mul_vecMulVec, ← Matrix.smul_mul]
    congr 1
    ext p q
    simp [vecMulVec_apply]
    ring
  have h4 : B * vecMulVec c (star c) * vecMulVec φ (star φ) = (star c ⬝ᵥ φ) • (B * vecMulVec c (star φ)) := by
    rw [Matrix.mul_assoc, vecMulVec_mul_vecMulVec, ← Matrix.mul_smul]
    congr 1
    ext p q
    simp [vecMulVec_apply]
    ring
  have h5 : (vecMulVec c (star c) * vecMulVec φ (star φ)).trace = (star c ⬝ᵥ φ) * (star φ ⬝ᵥ c) := by
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm c]
  rw [h3, h4, h5, ← h2, h1, met]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_sub, smul_smul]
  match_scalars <;> first | ring1 | linear_combination (-1 : ℂ) * I_mul_I | linear_combination I_mul_I

/-- For a third thing on the rim and a rule on the rim, `dealt` is `met`. -/
theorem dealt_rim (c φ : n → ℂ) (R : Matrix (n × n) (n × n) ℂ) :
    dealt (vecMulVec c (star c)) (vecMulVec φ (star φ)) R =
      (1 / 2 : ℂ) • ((1 ⊗ₖ met c φ) * R * (1 ⊗ₖ met c φ)ᴴ) := by
  refine same_of_traces fun A B => ?_
  have hm := met_around c φ B
  have e : ((1 ⊗ₖ met c φ) * R * (1 ⊗ₖ met c φ)ᴴ * (A ⊗ₖ B)).trace =
      (R * (A ⊗ₖ ((met c φ)ᴴ * B * met c φ))).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  rw [dealt_trace, Matrix.smul_mul, trace_smul, e, hm]
  simp only [kronecker_add, kron_sub, kronecker_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    trace_add, trace_sub, trace_smul, smul_eq_mul]
  ring

end StillTwo


/-!
Bridge, part two: tables and matrices, rules and matrices.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {n : Type*} [Fintype n] [DecidableEq n] {E : Q → Matrix n n ℂ}

theorem answer_herm (hE : FullList E) (q : Q) (a : Bool) : (answer E q a).IsHermitian :=
  (hE.not_below q a).isHermitian

/-- A Hermitian matrix is told by the chances it gives. -/
theorem herm_told [Nonempty Q] (hE : FullList E) {r : Matrix n n ℂ} (hr : r.IsHermitian)
    (h : ∀ q a, (r * answer E q a).trace.re = 0) : r = 0 := by
  have h' : ∀ q a, (r * answer E q a).trace = 0 := by
    intro q a
    rw [← ofReal_trace_mul hr (answer_herm hE q a), h, ofReal_zero]
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine eq_zero_of_list hE ?_
  rintro (_ | q)
  · change (r * (1 : Matrix n n ℂ)).trace = 0
    rw [← answer_sum E q₀, Matrix.mul_add, trace_add, h', h', add_zero]
  · exact h' q true

/-- A Hermitian matrix of pairs is told by its table. -/
theorem herm_table [Nonempty Q] (hE : FullList E) {R R' : Matrix (n × n) (n × n) ℂ} (hR : R.IsHermitian)
    (hR' : R'.IsHermitian) (h : table E R = table E R') : R = R' := by
  have h0 : ∀ p a q b, ((R - R') * (answer E p a ⊗ₖ answer E q b)).trace = 0 := by
    intro p a q b
    have hK : (answer E p a ⊗ₖ answer E q b).IsHermitian :=
      ((hE.not_below p a).kronecker (hE.not_below q b)).isHermitian
    have h1 := congrFun (congrFun (congrFun (congrFun h p) a) q) b
    rw [← ofReal_trace_mul (hR.sub hR') hK, Matrix.sub_mul, trace_sub, sub_re]
    simp only [table] at h1
    rw [h1, sub_self, ofReal_zero]
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have hs : ∀ q, answer E q true + answer E q false = 1 := answer_sum E
  refine sub_eq_zero.mp (eq_zero_of_products hE ?_)
  have h1 : ∀ p a, ((R - R') * (answer E p a ⊗ₖ (1 : Matrix n n ℂ))).trace = 0 := by
    intro p a
    rw [← hs q₀, kronecker_add, Matrix.mul_add, trace_add, h0, h0, add_zero]
  have h2 : ∀ q b, ((R - R') * ((1 : Matrix n n ℂ) ⊗ₖ answer E q b)).trace = 0 := by
    intro q b
    rw [← hs q₀, add_kronecker, Matrix.mul_add, trace_add, h0, h0, add_zero]
  rintro (_ | p) (_ | q)
  · change ((R - R') * ((1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix n n ℂ))).trace = 0
    nth_rewrite 1 [← hs q₀]
    rw [add_kronecker, Matrix.mul_add, trace_add, h1, h1, add_zero]
  · exact h2 q true
  · exact h1 p true
  · exact h0 p true q true

/-- The matrix of a rule. -/
noncomputable def ruleMatrix [Fintype Q] (E : Q → Matrix n n ℂ) (f : Option Q → ℝ) : Matrix n n ℂ :=
  ((f none : ℝ) : ℂ) • 1 + ∑ q, ((f (some q) : ℝ) : ℂ) • E q

/-- Each Hermitian matrix is the matrix of a rule. -/
theorem exists_rule [Fintype Q] (hE : FullList E) {F : Matrix n n ℂ} (hF : F.IsHermitian) :
    ∃ f : Option Q → ℝ, ruleMatrix E f = F := by
  classical
  let B := Module.Basis.mk hE.apart hE.enough
  have hB : ∀ i, B i = withOne E i := fun i => by simp [B]
  have hs : ∑ i, B.repr F i • withOne E i = F := by
    simp_rw [← hB]
    exact B.sum_repr F
  have hh : ∀ i, (withOne E i)ᴴ = withOne E i := by
    rintro (_ | q)
    · exact conjTranspose_one
    · exact (answer_herm hE q true).eq
  have hc : ∑ i, star (B.repr F i) • withOne E i = F := by
    have h := congrArg conjTranspose hs
    rw [conjTranspose_sum, hF.eq] at h
    simpa only [conjTranspose_smul, hh] using h
  have hr : ∀ i, star (B.repr F i) = B.repr F i := by
    intro i
    have h1 := hE.apart
    rw [Fintype.linearIndependent_iff] at h1
    have h2 := h1 (fun i => star (B.repr F i) - B.repr F i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hc, hs, sub_self]) i
    exact sub_eq_zero.mp h2
  refine ⟨fun i => (B.repr F i).re, ?_⟩
  have hre : ∀ i, (((B.repr F i).re : ℝ) : ℂ) = B.repr F i := fun i =>
    conj_eq_iff_re.mp (hr i)
  conv_rhs => rw [← hs, Fintype.sum_option]
  simp only [ruleMatrix, hre]
  rfl

theorem yesBy_chances [Fintype Q] (E : Q → Matrix n n ℂ) (f : Option Q → ℝ) {r : Matrix n n ℂ}
    (hr : r.trace = 1) : yesBy f (chances E r) = (r * ruleMatrix E f).trace.re := by
  simp only [yesBy, ruleMatrix, chances, answer, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_sum, trace_add, trace_smul, trace_sum, hr, add_re, re_sum, smul_eq_mul, re_ofReal_mul, mul_one,
    ofReal_re]

/-- How likely the one says `b` to `q` and the other yes by the rule. -/
theorem yes_joint [Fintype Q] {t : Both Q} (ht : ChancesOfTwo t) (f : Option Q → ℝ) (q : Q) (b : Bool) :
    oneSays t q b * yesBy f (otherOnceHeard t q b) =
      f none * (t q b q true + t q b q false) + ∑ r, f (some r) * t q b r true := by
  have e : oneSays t q b = t q b q true + t q b q false := rfl
  have e2 : ∀ r d, otherOnceHeard t q b r d = t q b r d / oneSays t q b := fun _ _ => rfl
  rw [← e]
  by_cases h0 : oneSays t q b = 0
  · rw [h0, zero_mul, mul_zero, zero_add]
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    have h1 := ht.one_by_itself q b r q
    have h2 := ht.not_below q b r true
    have h3 := ht.not_below q b r false
    rw [e] at h0
    have h4 : t q b r true = 0 := by linarith
    rw [h4, mul_zero]
  · simp only [yesBy, e2]
    rw [mul_add, Finset.mul_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp

omit [Fintype n] [DecidableEq n] in
theorem kron_sum [Fintype Q] (A : Matrix n n ℂ) (c : Q → ℂ) (E : Q → Matrix n n ℂ) :
    A ⊗ₖ ∑ r, c r • E r = ∑ r, c r • (A ⊗ₖ E r) := by
  ext i j
  simp [Matrix.sum_apply, Finset.mul_sum, mul_left_comm]
theorem yes_joint_table [Fintype Q] (E : Q → Matrix n n ℂ) (T : Matrix (n × n) (n × n) ℂ)
    (f : Option Q → ℝ) (q : Q) (b : Bool) :
    f none * (table E T q b q true + table E T q b q false) + ∑ r, f (some r) * table E T q b r true =
      (T * (answer E q b ⊗ₖ ruleMatrix E f)).trace.re := by
  rw [table_one]
  simp only [ruleMatrix, table, answer, kronecker_add, kronecker_smul, Matrix.mul_add, Matrix.mul_smul, trace_add,
    trace_smul, add_re, smul_eq_mul, re_ofReal_mul]
  congr 1
  rw [kron_sum, Matrix.mul_sum, trace_sum, re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, re_ofReal_mul]

end StillTwo


/-!
Bridge, part three: a world whose things are quantum things, in matrices.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {n : Type*} [Fintype n] [DecidableEq n]

/-- What the larger claim gives for one thing. -/
structure Near [Fintype Q] (W : World Q) (E : Q → Matrix n n ℂ) : Prop where
  demands : ∀ i, i ≠ 8 → Demand W i
  full : FullList E
  one : closure W.one = chances E '' {r | Density r}
  half : ∀ s ∈ W.two, ∃ R : Matrix (n × n) (n × n) ℂ, R.IsHermitian ∧ table E R = s ∧
    table E (halfSwap n * R * (halfSwap n)ᴴ) = W.step s

/-- The same, and *still two*. -/
structure Got [Fintype Q] (W : World Q) (E : Q → Matrix n n ℂ) : Prop extends Near W E where
  still : HalfATrade.StillTwo W

/-- The matrices of the ways of two. -/
def Pairs (W : World Q) (E : Q → Matrix n n ℂ) : Set (Matrix (n × n) (n × n) ℂ) :=
  {R | R.IsHermitian ∧ table E R ∈ W.two}

/-- The matrices of the ways of one. -/
def Things (W : World Q) (E : Q → Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {r | Density r ∧ chances E r ∈ W.one}

omit [DecidableEq n] in
theorem rest_conj (R : Matrix (n × n) (n × n) ℂ) (F : Matrix n n ℂ) : (rest R F)ᴴ = rest Rᴴ Fᴴ := by
  ext i j
  simp only [rest, conjTranspose_apply, of_apply, star_sum, star_mul']
  exact Finset.sum_comm

/-- What is left of the second, once the first has given the answer with the matrix `A`. -/
def restSecond (R : Matrix (n × n) (n × n) ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ := rest (swap n * R * swap n) A

theorem trace_restSecond (R : Matrix (n × n) (n × n) ℂ) (A C : Matrix n n ℂ) :
    (restSecond R A * C).trace = (R * (A ⊗ₖ C)).trace := by
  rw [restSecond, trace_rest_mul, ← swap_kronecker A C, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [swap_mul_swap]
  have : swap n * (swap n * (A ⊗ₖ C)) = A ⊗ₖ C := by rw [← Matrix.mul_assoc, swap_mul_swap, Matrix.one_mul]
  simp only [← Matrix.mul_assoc, swap_mul_swap, Matrix.one_mul, Matrix.mul_one]

theorem restSecond_herm {R : Matrix (n × n) (n × n) ℂ} (hR : R.IsHermitian) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : (restSecond R A).IsHermitian := by
  rw [IsHermitian, restSecond, rest_conj, hA.eq, conjTranspose_mul, conjTranspose_mul, swap_conj, hR.eq,
    Matrix.mul_assoc]

theorem dealt_herm {r F : Matrix n n ℂ} {R : Matrix (n × n) (n × n) ℂ} (hr : r.IsHermitian)
    (hF : F.IsHermitian) (hR : R.IsHermitian) : (dealt r F R).IsHermitian := by
  have h1 : star (r * F).trace = (r * F).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hr.eq, hF.eq, Matrix.trace_mul_comm]
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [IsHermitian, dealt, conjTranspose_smul, conjTranspose_add, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_mul, rest_conj,
    conjTranspose_one, hr.eq, hF.eq, hR.eq, h1, h2]
  congr 2
  simp only [star_def, conj_I, neg_smul, smul_sub]
  abel

variable [Fintype Q] [Nonempty Q] {W : World Q} {E : Q → Matrix n n ℂ}

theorem Near.trade_mem (G : Near W E) {s : Both Q} (hs : s ∈ W.two) : trade s ∈ W.two := by
  rw [← G.demands 6 (by decide) s hs]
  exact G.demands 5 (by decide) _ (G.demands 5 (by decide) s hs)

theorem Near.chances (G : Near W E) {s : Both Q} (hs : s ∈ W.two) : ChancesOfTwo s :=
  (G.demands 0 (by decide)).2 s hs

theorem Near.exists_pair (G : Near W E) {s : Both Q} (hs : s ∈ W.two) : ∃ R ∈ Pairs W E, table E R = s := by
  obtain ⟨R, hR, h1, -⟩ := G.half s hs
  exact ⟨R, ⟨hR, h1 ▸ hs⟩, h1⟩

theorem Near.exists_thing (G : Near W E) {x : Way Q} (hx : x ∈ W.one) :
    ∃ r ∈ Things W E, Levels.chances E r = x := by
  have h := subset_closure hx
  rw [G.one] at h
  obtain ⟨r, hr, h1⟩ := h
  exact ⟨r, ⟨hr, h1 ▸ hx⟩, h1⟩

theorem Near.step_mem (G : Near W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) :
    halfSwap n * R * (halfSwap n)ᴴ ∈ Pairs W E ∧
      table E (halfSwap n * R * (halfSwap n)ᴴ) = W.step (table E R) := by
  obtain ⟨R', hR', h1, h2⟩ := G.half _ hR.2
  have e : R' = R := herm_table G.full hR' hR.1 h1
  subst e
  refine ⟨⟨?_, ?_⟩, h2⟩
  · exact isHermitian_mul_mul_conjTranspose _ hR.1
  · rw [h2]
    exact G.demands 5 (by decide) _ hR.2

theorem Near.own_mem (G : Near W E) {r r' : Matrix n n ℂ} (hr : r ∈ Things W E) (hr' : r' ∈ Things W E) :
    r ⊗ₖ r' ∈ Pairs W E ∧ table E (r ⊗ₖ r') = onTheirOwn (Levels.chances E r) (Levels.chances E r') := by
  have h := (on_their_own G.full hr.1 hr'.1).symm
  refine ⟨⟨(hr.1.not_below.kronecker hr'.1.not_below).isHermitian, ?_⟩, h⟩
  rw [h]
  exact G.demands 3 (by decide) _ hr.2 _ hr'.2

/-- The second, once the first has said `a` to `p`. -/
theorem Near.second (G : Near W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) (p : Q) (a : Bool) :
    ∃ r : Matrix n n ℂ, (∀ C, (((oneSays (table E R) p a : ℝ) : ℂ) • r * C).trace =
      (R * (answer E p a ⊗ₖ C)).trace) ∧ (oneSays (table E R) p a ≠ 0 →
        r ∈ Things W E ∧ Levels.chances E r = otherOnceHeard (table E R) p a) := by
  have hY := restSecond_herm hR.1 (answer_herm G.full p a)
  have hc := G.chances hR.2
  have ht : ∀ q b, (restSecond R (answer E p a) * answer E q b).trace.re = table E R p a q b := by
    intro q b
    rw [trace_restSecond]
    rfl
  have e : oneSays (table E R) p a = table E R p a p true + table E R p a p false := rfl
  by_cases h0 : oneSays (table E R) p a = 0
  · refine ⟨0, fun C => ?_, fun h => absurd h0 h⟩
    have hz : restSecond R (answer E p a) = 0 := by
      refine herm_told G.full hY fun q b => ?_
      rw [ht]
      have h1 := hc.one_by_itself p a q p
      have h2 := hc.not_below p a q true
      have h3 := hc.not_below p a q false
      rw [e] at h0
      cases b <;> linarith
    rw [← trace_restSecond, hz, smul_zero, Matrix.zero_mul]
  · have h1 : otherOnceHeard (table E R) p a ∈ W.one :=
      G.demands 4 (by decide) _ (G.trade_mem hR.2) p a h0
    obtain ⟨r, hr, h2⟩ := G.exists_thing h1
    refine ⟨r, fun C => ?_, fun _ => ⟨hr, h2⟩⟩
    have hz : ((oneSays (table E R) p a : ℝ) : ℂ) • r = restSecond R (answer E p a) := by
      refine sub_eq_zero.mp (herm_told G.full (IsHermitian.sub ?_ hY) fun q b => ?_)
      · rw [IsHermitian, conjTranspose_smul, hr.1.not_below.isHermitian.eq]
        simp
      · rw [Matrix.sub_mul, trace_sub, sub_re, ht, Matrix.smul_mul, trace_smul, smul_eq_mul, re_ofReal_mul]
        have h3 := congrFun (congrFun h2 q) b
        have h4 : otherOnceHeard (table E R) p a q b = table E R p a q b / oneSays (table E R) p a := rfl
        rw [h4] at h3
        have h5 : (r * answer E q b).trace.re = table E R p a q b / oneSays (table E R) p a := h3
        rw [h5]
        field_simp
        ring
    rw [hz, trace_restSecond]

end StillTwo


/-!
Bridge, part four: what *still two* says in matrices.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {n : Type*} [Fintype n] [DecidableEq n]
variable [Fintype Q] [Nonempty Q] {W : World Q} {E : Q → Matrix n n ℂ}

omit [Nonempty Q] in
theorem rule_herm (hE : FullList E) (f : Option Q → ℝ) : (ruleMatrix E f).IsHermitian := by
  rw [IsHermitian, ruleMatrix, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp
  · refine Finset.sum_congr rfl fun q _ => ?_
    have h : (E q)ᴴ = E q := (answer_herm hE q true).eq
    rw [conjTranspose_smul, h]
    simp

/-- **The words in matrices.** -/
theorem Near.main (G : Near W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) {r : Matrix n n ℂ}
    (hr : r ∈ Things W E) (f : Option Q → ℝ) (p : Q) (a : Bool) (q : Q) (b : Bool) :
    withAThird W (table E R) (Levels.chances E r) f p a q b =
      (dealt r (ruleMatrix E f) R * (answer E p a ⊗ₖ answer E q b)).trace.re := by
  obtain ⟨y, hy, hy'⟩ := G.second hR p a
  rw [← dealt_agrees hy, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, re_ofReal_mul]
  simp only [withAThird]
  by_cases h0 : oneSays (table E R) p a = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := hy' h0
    have h3 := G.own_mem h1 hr
    have h4 := G.step_mem h3.1
    rw [← h2, ← h3.2, ← h4.2, yes_joint (G.chances h4.1.2), yes_joint_table]

omit [Fintype Q] [Nonempty Q] in
theorem four_sum (E : Q → Matrix n n ℂ) (M : Matrix (n × n) (n × n) ℂ) (p q : Q) :
    (M * (answer E p true ⊗ₖ answer E q true)).trace.re + (M * (answer E p true ⊗ₖ answer E q false)).trace.re +
      (M * (answer E p false ⊗ₖ answer E q true)).trace.re +
        (M * (answer E p false ⊗ₖ answer E q false)).trace.re = M.trace.re := by
  have h : M.trace = (M * ((answer E p true + answer E p false) ⊗ₖ (answer E q true + answer E q false))).trace := by
    rw [answer_sum, answer_sum, one_kronecker_one, Matrix.mul_one]
  rw [h]
  simp only [kronecker_add, add_kronecker, Matrix.mul_add, trace_add, add_re]
  ring

theorem Near.nonneg (G : Near W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) {r : Matrix n n ℂ}
    (hr : r ∈ Things W E) {f : Option Q → ℝ} (hf : ∀ x ∈ W.one, 0 ≤ yesBy f x) (p : Q) (a : Bool) (q : Q)
    (b : Bool) : 0 ≤ withAThird W (table E R) (Levels.chances E r) f p a q b := by
  have key : ∀ s ∈ W.two, ∀ p a, 0 ≤ oneSays s p a := fun s hs p a =>
    add_nonneg ((G.chances hs).not_below _ _ _ _) ((G.chances hs).not_below _ _ _ _)
  simp only [withAThird]
  by_cases h0 : oneSays (table E R) p a = 0
  · rw [h0, zero_mul]
  · have h1 : otherOnceHeard (table E R) p a ∈ W.one := G.demands 4 (by decide) _ (G.trade_mem hR.2) p a h0
    have h2 := G.demands 5 (by decide) _ (G.demands 3 (by decide) _ h1 _ hr.2)
    refine mul_nonneg (key _ hR.2 _ _) ?_
    by_cases h3 : oneSays (W.step (onTheirOwn (otherOnceHeard (table E R) p a) (Levels.chances E r))) q b = 0
    · rw [h3, zero_mul]
    · exact mul_nonneg (key _ h2 _ _) (hf _ (G.demands 4 (by decide) _ (G.trade_mem h2) q b h3))

/-- The ways of two with sizes. -/
def Cone (W : World Q) (E : Q → Matrix n n ℂ) : Set (Matrix (n × n) (n × n) ℂ) :=
  {M | ∃ t : ℝ, 0 ≤ t ∧ ∃ R ∈ Pairs W E, M = t • R}

/-- **Still two, in matrices.** -/
theorem Got.dealt_mem (G : Got W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) {r : Matrix n n ℂ}
    (hr : r ∈ Things W E) {f : Option Q → ℝ} (hf : ∀ x ∈ W.one, 0 ≤ yesBy f x ∧ yesBy f x ≤ 1) :
    dealt r (ruleMatrix E f) R ∈ Cone W E := by
  have hh := dealt_herm hr.1.not_below.isHermitian (rule_herm G.full f) hR.1
  have hm := G.main hR hr f
  have hn := G.nonneg hR hr (fun x hx => (hf x hx).1)
  have hsum : ∀ p q, withAThird W (table E R) (Levels.chances E r) f p true q true +
      withAThird W (table E R) (Levels.chances E r) f p true q false +
      withAThird W (table E R) (Levels.chances E r) f p false q true +
      withAThird W (table E R) (Levels.chances E r) f p false q false =
        (dealt r (ruleMatrix E f) R).trace.re := by
    intro p q
    rw [hm, hm, hm, hm, four_sum]
  by_cases h0 : (dealt r (ruleMatrix E f) R).trace.re = 0
  · have hz : dealt r (ruleMatrix E f) R = 0 := by
      refine herm_table G.full hh isHermitian_zero ?_
      funext p a q b
      have e : table E (0 : Matrix (n × n) (n × n) ℂ) p a q b = 0 := by simp [table]
      have h1 := hsum p q
      rw [h0] at h1
      have h2 := hn p true q true
      have h3 := hn p true q false
      have h4 := hn p false q true
      have h5 := hn p false q false
      change (dealt r (ruleMatrix E f) R * (answer E p a ⊗ₖ answer E q b)).trace.re = _
      rw [e, ← hm]
      cases a <;> cases b <;> linarith
    exact ⟨0, le_rfl, R, hR, by rw [hz, zero_smul]⟩
  · have hpos : 0 < (dealt r (ruleMatrix E f) R).trace.re := by
      refine lt_of_le_of_ne ?_ (Ne.symm h0)
      obtain ⟨p⟩ := ‹Nonempty Q›
      rw [← hsum p p]
      have h2 := hn p true p true
      have h3 := hn p true p false
      have h4 := hn p false p true
      have h5 := hn p false p false
      linarith
    have h1 := G.still _ hR.2 _ hr.2 f hf _ h0 hsum
    refine ⟨_, hpos.le, (dealt r (ruleMatrix E f) R).trace.re⁻¹ • dealt r (ruleMatrix E f) R, ⟨?_, ?_⟩, ?_⟩
    · rw [IsHermitian, conjTranspose_smul, hh.eq]
      simp
    · convert h1 using 1
      funext p a q b
      rw [hm, table, Matrix.smul_mul, trace_smul, smul_re, smul_eq_mul, div_eq_inv_mul]
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

end StillTwo


/-!
Bridge, part five: the rim counted in.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {n : Type*} [Fintype n] [DecidableEq n]
variable [Fintype Q] [Nonempty Q] {W : World Q} {E : Q → Matrix n n ℂ}

omit [Nonempty Q] in
/-- The matrix of a thing is a continuous function of its chances. -/
theorem back_one (hE : FullList E) : ∃ g : Way Q → Matrix n n ℂ, Continuous g ∧
    ∀ r, Density r → g (Levels.chances E r) = r := by
  let T : Matrix n n ℂ →ₗ[ℂ] (Option Q → ℂ) :=
    LinearMap.pi fun i => (traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ (withOne E i))
  have hT : ∀ r i, T r i = (r * withOne E i).trace := fun r i => rfl
  have hinj : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro r hr
    exact eq_zero_of_list hE fun i => by rw [← hT, hr]; rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective hinj
  refine ⟨fun x => S (fun i => i.elim 1 fun q => ((x q true : ℝ) : ℂ)), ?_, ?_⟩
  · refine (LinearMap.continuous_of_finiteDimensional S).comp (continuous_pi fun i => ?_)
    cases i with
    | none => exact continuous_const
    | some q => exact continuous_ofReal.comp ((continuous_apply true).comp (continuous_apply q))
  · intro r hr
    have e : (fun i : Option Q => i.elim (1 : ℂ) fun q => ((Levels.chances E r q true : ℝ) : ℂ)) = T r := by
      funext i
      rw [hT]
      cases i with
      | none => exact (by rw [show withOne E none = 1 from rfl, Matrix.mul_one, hr.trace_one]; rfl)
      | some q => exact ofReal_trace_mul hr.not_below.isHermitian (answer_herm hE q true)
    change S _ = r
    rw [e]
    exact LinearMap.congr_fun hS r

/-- Each density matrix is a limit of ways of one. -/
theorem Got.all_things (G : Got W E) {r : Matrix n n ℂ} (hr : Density r) : r ∈ closure (Things W E) := by
  obtain ⟨g, hg, h⟩ := back_one G.full
  have h1 : Levels.chances E r ∈ closure W.one := by
    rw [G.one]
    exact ⟨r, hr, rfl⟩
  have h2 : g '' W.one ⊆ Things W E := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r', hr', rfl⟩ := G.exists_thing hx
    rwa [h r' hr'.1]
  have h3 := image_closure_subset_closure_image hg ⟨_, h1, rfl⟩
  rw [h r hr] at h3
  exact closure_mono h2 h3

theorem Got.pair_mix (G : Got W E) {R R' : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E)
    (hR' : R' ∈ Pairs W E) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : c • R + (1 - c) • R' ∈ Pairs W E := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hR.1.eq, hR'.1.eq]
    simp
  · rw [table_toss]
    exact ((G.demands 1 (by decide)).2 _ hR.2 _ hR'.2 c h0 h1).1

theorem Got.exists_some (G : Got W E) : ∃ R, R ∈ Pairs W E := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, -⟩ := G.demands 2 (by decide) q
  obtain ⟨R, hR, -⟩ := G.exists_pair (G.demands 3 (by decide) x hx x hx)
  exact ⟨R, hR⟩

theorem Got.cone_add (G : Got W E) {A B : Matrix (n × n) (n × n) ℂ} (hA : A ∈ Cone W E) (hB : B ∈ Cone W E) :
    A + B ∈ Cone W E := by
  obtain ⟨t, ht, R, hR, rfl⟩ := hA
  obtain ⟨u, hu, R', hR', rfl⟩ := hB
  rcases (add_nonneg ht hu).eq_or_lt with h | h
  · have h1 : t = 0 := by linarith
    have h2 : u = 0 := by linarith
    exact ⟨0, le_rfl, R, hR, by simp [h1, h2]⟩
  · refine ⟨t + u, h.le, (t / (t + u)) • R + (1 - t / (t + u)) • R',
      G.pair_mix hR hR' (div_nonneg ht h.le) ((div_le_one h).2 (by linarith)), ?_⟩
    rw [smul_add, smul_smul, smul_smul]
    congr 2
    · field_simp
    · field_simp
      ring

omit [Fintype n] [DecidableEq n] [Fintype Q] [Nonempty Q] in
theorem cone_size [Fintype n] [DecidableEq n] {A : Matrix (n × n) (n × n) ℂ} (hA : A ∈ Cone W E) {u : ℝ}
    (hu : 0 ≤ u) : u • A ∈ Cone W E := by
  obtain ⟨t, ht, R, hR, rfl⟩ := hA
  exact ⟨u * t, mul_nonneg hu ht, R, hR, smul_smul u t R⟩

theorem Got.swap_mem (G : Got W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) :
    swap n * R * swap n ∈ Pairs W E := by
  refine ⟨?_, ?_⟩
  · have h := isHermitian_mul_mul_conjTranspose (swap n) hR.1
    rwa [swap_conj] at h
  · rw [table_swap]
    exact G.trade_mem hR.2

/-- The one of two is a thing. -/
theorem Got.first_thing (G : Got W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) {C : Matrix n n ℂ}
    (hC : C.PosSemidef) : 0 ≤ (R * (C ⊗ₖ 1)).trace := by
  obtain ⟨p⟩ := ‹Nonempty Q›
  have h1 : (R * (C ⊗ₖ (1 : Matrix n n ℂ))).trace =
      (swap n * R * swap n * ((1 : Matrix n n ℂ) ⊗ₖ C)).trace := by
    rw [← swap_kronecker 1 C]
    calc (R * (swap n * ((1 : Matrix n n ℂ) ⊗ₖ C) * swap n)).trace
        = (R * swap n * ((1 : Matrix n n ℂ) ⊗ₖ C) * swap n).trace := by simp only [Matrix.mul_assoc]
      _ = (swap n * (R * swap n * ((1 : Matrix n n ℂ) ⊗ₖ C))).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 : ∀ a, 0 ≤ (swap n * R * swap n * (answer E p a ⊗ₖ C)).trace := by
    intro a
    obtain ⟨y, hy, hy'⟩ := G.second (G.swap_mem hR) p a
    rw [← hy, Matrix.smul_mul, trace_smul, smul_eq_mul]
    by_cases h0 : oneSays (table E (swap n * R * swap n)) p a = 0
    · rw [h0]; simp
    · refine mul_nonneg ?_ (trace_mul_nonneg (hy' h0).1.1.not_below hC)
      have hc := G.chances (G.swap_mem hR).2
      exact_mod_cast add_nonneg (hc.not_below p a p true) (hc.not_below p a p false)
  rw [h1, ← answer_sum E p, add_kronecker, Matrix.mul_add, trace_add]
  exact add_nonneg (h2 true) (h2 false)

omit [Fintype Q] [Nonempty Q] [Fintype n] in
theorem density_single [Fintype n] (i : n) : Density (Matrix.single i i (1 : ℂ)) := by
  refine ⟨?_, by simp⟩
  rw [Matrix.single_eq_single_vecMulVec_single]
  have h := posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ) : n → ℂ)
  rwa [← Pi.single_star, star_one] at h

end StillTwo


/-!
Whatever else there is: from the eight demands, the larger claim for ONE thing, and *still two*, it follows that
two can be together in just the ways of two quantum things.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {n : Type*} [Fintype n] [DecidableEq n]
variable [Fintype Q] [Nonempty Q] {W : World Q} {E : Q → Matrix n n ℂ}

omit [Fintype Q] [Nonempty Q] in
theorem sub_cone {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) : R ∈ Cone W E :=
  ⟨1, zero_le_one, R, hR, (one_smul _ _).symm⟩

theorem continuous_kron {X : Type*} [TopologicalSpace X] {f g : X → Matrix n n ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => f x ⊗ₖ g x := by
  refine continuous_matrix fun i j => ?_
  exact (hf.matrix_elem _ _).mul (hg.matrix_elem _ _)

theorem continuous_dealt (F : Matrix n n ℂ) :
    Continuous fun x : Matrix n n ℂ × Matrix (n × n) (n × n) ℂ => dealt x.1 F x.2 := by
  have h1 : Continuous fun x : Matrix n n ℂ × Matrix (n × n) (n × n) ℂ => rest x.2 F := by
    refine continuous_matrix fun i j => ?_
    simp only [rest, of_apply]
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
    exact (continuous_snd.matrix_elem _ _).mul continuous_const
  have a1 : Continuous fun x : Matrix n n ℂ × Matrix (n × n) (n × n) ℂ => (x.1 * F).trace • x.2 :=
    ((continuous_fst.matrix_mul continuous_const).matrix_trace).smul continuous_snd
  have a2 : Continuous fun x : Matrix n n ℂ × Matrix (n × n) (n × n) ℂ => rest x.2 F ⊗ₖ x.1 :=
    continuous_kron h1 continuous_fst
  have a3 : Continuous fun x : Matrix n n ℂ × Matrix (n × n) (n × n) ℂ =>
      x.2 * ((1 : Matrix n n ℂ) ⊗ₖ (F * x.1)) :=
    continuous_snd.matrix_mul (continuous_kron continuous_const (continuous_const.matrix_mul continuous_fst))
  have a4 : Continuous fun x : Matrix n n ℂ × Matrix (n × n) (n × n) ℂ =>
      ((1 : Matrix n n ℂ) ⊗ₖ (x.1 * F)) * x.2 :=
    (continuous_kron continuous_const (continuous_fst.matrix_mul continuous_const)).matrix_mul continuous_snd
  exact ((a1.add a2).add ((a3.sub a4).const_smul I)).const_smul (1 / 2 : ℂ)

theorem dealt_size (r F : Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) (t : ℝ) :
    dealt r F (t • R) = t • dealt r F R := by
  have h1 : rest (t • R) F = t • rest R F := by
    ext i j
    simp [rest, Finset.mul_sum, mul_assoc]
  rw [dealt, dealt, h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_kronecker, ← smul_sub, smul_comm _ t, ← smul_add]

theorem dealt_size' (r F : Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) (t : ℝ) :
    dealt (t • r) F R = t • dealt r F R := by
  rw [dealt, dealt]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_assoc, kronecker_smul, ← smul_sub,
    smul_comm _ t, ← smul_add]

theorem met_zero (φ : n → ℂ) : met (0 : n → ℂ) φ = 0 := by
  ext p q
  simp [met, vecMulVec_apply]

/-- An answer of an orthonormal basis is given by a rule. -/
theorem Got.rule_of (G : Got W E) (j : n) : ∃ f : Option Q → ℝ,
    ruleMatrix E f = vecMulVec (Pi.single j (1 : ℂ)) (star (Pi.single j (1 : ℂ))) ∧
      ∀ x ∈ W.one, 0 ≤ yesBy f x ∧ yesBy f x ≤ 1 := by
  have hF : vecMulVec (Pi.single j (1 : ℂ)) (star (Pi.single j (1 : ℂ))) = Matrix.single j j (1 : ℂ) := by
    rw [Matrix.single_eq_single_vecMulVec_single, ← Pi.single_star, star_one]
  have hd := density_single j
  obtain ⟨f, hf⟩ := exists_rule G.full hd.not_below.isHermitian
  refine ⟨f, hf.trans hF.symm, fun x hx => ?_⟩
  obtain ⟨r, hr, rfl⟩ := G.exists_thing hx
  rw [yesBy_chances E f hr.1.trace_one, hf]
  have h1 := (Complex.nonneg_iff.mp (trace_mul_nonneg hr.1.not_below hd.not_below)).1
  have h2 := (Complex.nonneg_iff.mp (trace_mul_nonneg hr.1.not_below hd.one_sub)).1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, hr.1.trace_one, sub_re, one_re] at h2
  exact ⟨h1, by linarith⟩

/-- *Still two*, with the rim: the third may be in any density matrix. -/
theorem Got.dealt_closure (G : Got W E) {r : Matrix n n ℂ} (hr : Density r) {f : Option Q → ℝ}
    (hf : ∀ x ∈ W.one, 0 ≤ yesBy f x ∧ yesBy f x ≤ 1) {w : Matrix (n × n) (n × n) ℂ}
    (hw : w ∈ closure (Cone W E)) : dealt r (ruleMatrix E f) w ∈ closure (Cone W E) := by
  have hp : (r, w) ∈ closure (Things W E ×ˢ Cone W E) := by
    rw [closure_prod_eq]
    exact ⟨G.all_things hr, hw⟩
  have h1 := image_closure_subset_closure_image (continuous_dealt (n := n) (ruleMatrix E f))
    (Set.mem_image_of_mem _ hp)
  refine closure_mono ?_ h1
  rintro _ ⟨⟨r', M⟩, ⟨hr', t, ht, R, hR, hM⟩, rfl⟩
  have e : M = t • R := hM
  subst e
  change dealt r' (ruleMatrix E f) (t • R) ∈ Cone W E
  rw [dealt_size]
  exact cone_size (G.dealt_mem hR hr' hf) ht

theorem twice_half (M : Matrix (n × n) (n × n) ℂ) : (2 : ℝ) • ((1 / 2 : ℂ) • M) = M := by
  ext p q
  simp

omit [DecidableEq n] in
theorem trace_pos {c : n → ℂ} (h0 : c ≠ 0) : ∃ T : ℝ, (vecMulVec c (star c)).trace = (T : ℂ) ∧ 0 < T := by
  refine ⟨∑ i, normSq (c i), ?_, ?_⟩
  · rw [trace_vecMulVec, dotProduct, ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (normSq_eq_conj_mul_self (z := c i)).trans (mul_comm _ _) |>.symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    exact Finset.sum_pos' (fun i _ => normSq_nonneg _) ⟨i, Finset.mem_univ i, normSq_pos.mpr hi⟩
theorem Got.met_closure (G : Got W E) {w : Matrix (n × n) (n × n) ℂ} (hw : w ∈ closure (Cone W E)) (c : n → ℂ)
    (j : n) : (1 ⊗ₖ met c (Pi.single j 1)) * w * (1 ⊗ₖ met c (Pi.single j 1))ᴴ ∈ closure (Cone W E) := by
  obtain ⟨f, hf, hr⟩ := G.rule_of j
  have hsize : ∀ u : ℝ, 0 ≤ u → ∀ A ∈ closure (Cone W E), u • A ∈ closure (Cone W E) := fun u hu A hA =>
    map_mem_closure (continuous_const_smul u) hA fun a ha => cone_size ha hu
  by_cases h0 : c = 0
  · rw [h0, met_zero, kronecker_zero, Matrix.zero_mul, Matrix.zero_mul]
    have := hsize 0 le_rfl w hw
    rwa [zero_smul] at this
  · obtain ⟨T, hT, hpos⟩ := trace_pos h0
    have hd : Density (T⁻¹ • vecMulVec c (star c)) := by
      refine ⟨(posSemidef_vecMulVec_self_star c).smul (inv_nonneg.mpr hpos.le), ?_⟩
      rw [trace_smul, hT, real_smul, ← ofReal_mul, inv_mul_cancel₀ hpos.ne', ofReal_one]
    have h1 := G.dealt_closure hd hr hw
    have h2 := hsize (2 * T) (by positivity) _ h1
    rw [dealt_size', hf, dealt_rim, smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one, twice_half] at h2
    exact h2
/-- **The ways of two of such a world, with sizes and with the rim, meet all that is asked.** -/
theorem Got.ways (G : Got W E) : WaysOfTwo (closure (Cone W E)) where
  closed := isClosed_closure
  add A hA B hB := map_mem_closure₂ continuous_add hA hB fun a ha b hb => G.cone_add ha hb
  size r hr A hA := map_mem_closure (continuous_const_smul r) hA fun a ha => cone_size ha hr
  own i := by
    have h := G.all_things (density_single i)
    have hc : Continuous fun x : Matrix n n ℂ × Matrix n n ℂ => x.1 ⊗ₖ x.2 :=
      continuous_kron continuous_fst continuous_snd
    exact map_mem_closure₂ hc h h fun a ha b hb => sub_cone (G.own_mem ha hb).1
  aThing w hw i := by
    have hc : IsClosed {w : Matrix (n × n) (n × n) ℂ | 0 ≤ (w * (Matrix.single i i (1 : ℂ) ⊗ₖ 1)).trace} :=
      isClosed_le continuous_const (continuous_id.matrix_mul continuous_const).matrix_trace
    refine closure_minimal ?_ hc hw
    rintro _ ⟨t, ht, R, hR, rfl⟩
    rw [Set.mem_setOf_eq, Matrix.smul_mul, trace_smul]
    exact smul_nonneg ht (G.first_thing hR (density_single i).not_below)
  step w hw := by
    have hc : Continuous fun w : Matrix (n × n) (n × n) ℂ => halfSwap n * w * (halfSwap n)ᴴ :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine map_mem_closure (f := fun w => halfSwap n * w * (halfSwap n)ᴴ) hc hw ?_
    rintro _ ⟨t, ht, R, hR, rfl⟩
    refine ⟨t, ht, _, (G.step_mem hR).1, ?_⟩
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  stillTwo w hw c j := G.met_closure hw c j

end StillTwo


/-!
**J', proved from the larger claim for one thing alone.**
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

section

variable {Q : Type*} {n : Type*} [Fintype n] [DecidableEq n]

theorem continuous_table (E : Q → Matrix n n ℂ) : Continuous fun R : Matrix (n × n) (n × n) ℂ => table E R := by
  refine continuous_pi fun p => continuous_pi fun a => continuous_pi fun q => continuous_pi fun b => ?_
  exact continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace

/-- The matrix of two is a continuous function of their table. -/
theorem back_two [Fintype Q] {E : Q → Matrix n n ℂ} (hE : FullList E) :
    ∃ g : Both Q → Matrix (n × n) (n × n) ℂ, Continuous g ∧ ∀ R, Density R → g (table E R) = R := by
  let T : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] (Option Q × Option Q → ℂ) :=
    LinearMap.pi fun i => (traceLinearMap (n × n) ℂ ℂ).comp
      (LinearMap.mulRight ℂ (withOne E i.1 ⊗ₖ withOne E i.2))
  have hT : ∀ R i, T R i = (R * (withOne E i.1 ⊗ₖ withOne E i.2)).trace := fun R i => rfl
  have hinj : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro R hR
    exact eq_zero_of_products hE fun i j => by
      have := congrFun hR (i, j)
      rwa [hT] at this
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective hinj
  let u : Both Q → Option Q × Option Q → ℂ := fun s i => match i with
    | (none, none) => 1
    | (some p, none) => ((s p true p true + s p true p false : ℝ) : ℂ)
    | (none, some q) => ((s q true q true + s q false q true : ℝ) : ℂ)
    | (some p, some q) => ((s p true q true : ℝ) : ℂ)
  have ev : ∀ p a q b, Continuous fun s : Both Q => s p a q b := fun p a q b =>
    (continuous_apply b).comp ((continuous_apply q).comp ((continuous_apply a).comp (continuous_apply p)))
  refine ⟨fun s => S (u s), (LinearMap.continuous_of_finiteDimensional S).comp (continuous_pi fun i => ?_), ?_⟩
  · rcases i with ⟨_ | p, _ | q⟩
    · exact continuous_const
    · exact continuous_ofReal.comp ((ev _ _ _ _).add (ev _ _ _ _))
    · exact continuous_ofReal.comp ((ev _ _ _ _).add (ev _ _ _ _))
    · exact continuous_ofReal.comp (ev _ _ _ _)
  · intro R hR
    have hh : ∀ i j, (withOne E i ⊗ₖ withOne E j).IsHermitian := by
      have h1 : ∀ i, (withOne E i)ᴴ = withOne E i := by
        rintro (_ | q)
        · exact conjTranspose_one
        · exact (answer_herm hE q true).eq
      intro i j
      rw [IsHermitian, conjTranspose_kronecker, h1, h1]
    have e : u (table E R) = T R := by
      funext i
      rw [hT, ← ofReal_trace_mul hR.not_below.isHermitian (hh _ _)]
      rcases i with ⟨_ | p, _ | q⟩
      · change (1 : ℂ) = (((R * ((1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix n n ℂ))).trace.re : ℝ) : ℂ)
        rw [one_kronecker_one, Matrix.mul_one, hR.trace_one, one_re, ofReal_one]
      · exact congrArg (fun x : ℝ => (x : ℂ)) (table_other E R q q true)
      · exact congrArg (fun x : ℝ => (x : ℂ)) (table_one E R p true p)
      · rfl
    change S _ = R
    rw [e]
    exact LinearMap.congr_fun hS R

variable [Fintype Q] [Nonempty Q] {W : World Q} {E : Q → Matrix n n ℂ}

theorem Got.trace_one (G : Got W E) {R : Matrix (n × n) (n × n) ℂ} (hR : R ∈ Pairs W E) : R.trace = 1 := by
  obtain ⟨p⟩ := ‹Nonempty Q›
  have h1 := (G.chances hR.2).add_up p p
  have h2 : R.trace.re = 1 := (four_sum E R p p).symm.trans h1
  have h3 := ofReal_trace_mul hR.1 (isHermitian_one (n := n × n) (α := ℂ))
  rw [Matrix.mul_one, h2, ofReal_one] at h3
  exact h3.symm

/-- **The rest follows by linear algebra.** -/
theorem Got.settled [Nontrivial n] (G : Got W E) : closure W.one = (quantum E).one ∧
    closure W.two = (quantum E).two ∧ ∀ s ∈ W.two, W.step s = (quantum E).step s := by
  have hK := still_two_is_enough G.ways
  have hd : ∀ R ∈ Pairs W E, Density R := fun R hR =>
    ⟨by have := subset_closure (sub_cone hR); rw [hK] at this; exact this, G.trace_one hR⟩
  refine ⟨G.one, Set.Subset.antisymm ?_ ?_, ?_⟩
  · -- no other ways
    obtain ⟨g, hg, h⟩ := back_two G.full
    have h1 : ∀ s ∈ W.two, g s ∈ Pairs W E ∧ table E (g s) = s := by
      intro s hs
      obtain ⟨R, hR, rfl⟩ := G.exists_pair hs
      rw [h R (hd R hR)]
      exact ⟨hR, rfl⟩
    intro s hs
    have h2 : table E (g s) = s :=
      closure_minimal (fun s hs => (h1 s hs).2) (isClosed_eq ((continuous_table E).comp hg) continuous_id) hs
    have h3 : g s ∈ closure (Cone W E) := map_mem_closure hg hs fun s hs => sub_cone (h1 s hs).1
    have h4 : (g s).trace = 1 :=
      closure_minimal (fun s hs => G.trace_one (h1 s hs).1) (isClosed_eq hg.matrix_trace continuous_const) hs
    rw [hK] at h3
    exact ⟨g s, ⟨h3, h4⟩, h2⟩
  · -- all of them
    rintro _ ⟨R, hR, rfl⟩
    have h1 : R ∈ closure (Cone W E) := by rw [hK]; exact hR.not_below
    let U : Set (Matrix (n × n) (n × n) ℂ) := {M | 0 < M.trace.re}
    have ct : Continuous fun M : Matrix (n × n) (n × n) ℂ => M.trace.re :=
      continuous_re.comp continuous_id.matrix_trace
    have hU : IsOpen U := isOpen_lt continuous_const ct
    have hr : R.trace.re = 1 := by rw [hR.trace_one, one_re]
    have h2 : R ∈ closure (Cone W E ∩ U) := by
      refine hU.closure_inter ⟨h1, ?_⟩
      change 0 < R.trace.re
      rw [hr]
      exact one_pos
    have hc : ContinuousAt (fun M : Matrix (n × n) (n × n) ℂ => table E (M.trace.re⁻¹ • M)) R := by
      refine (continuous_table E).continuousAt.comp ?_
      exact (ct.continuousAt.inv₀ (by rw [hr]; exact one_ne_zero)).smul continuousAt_id
    have h3 := hc.continuousWithinAt.mem_closure_image h2
    have h4 : table E (R.trace.re⁻¹ • R) = table E R := by rw [hr, inv_one, one_smul]
    rw [← h4]
    refine closure_mono ?_ h3
    rintro _ ⟨M, ⟨⟨t, ht, R', hR', rfl⟩, hM⟩, rfl⟩
    have h5 : (t • R').trace.re = t := by
      rw [trace_smul, G.trace_one hR', smul_re, one_re, smul_eq_mul, mul_one]
    change 0 < (t • R').trace.re at hM
    rw [h5] at hM
    change table E ((t • R').trace.re⁻¹ • t • R') ∈ W.two
    rw [h5, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
    exact hR'.2
  · -- the step
    intro s hs
    obtain ⟨R, hR, rfl⟩ := G.exists_pair hs
    rw [step_table G.full (hd R hR)]
    exact (G.step_mem hR).2.symm

end

/-- **J'. Whatever else there is.** The larger claim is used once, for one thing. The larger claim for pairs is
not needed, nor a step of pairs. -/
theorem whatever_else (F : JustTheQuantumThings) : WhateverElseThereIs := by
  intro Q _ _ W hW hS
  obtain ⟨N, hN, -, E, hE, hone, hstep⟩ := F Q W hW
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have G : Got W E := ⟨⟨hW, hE, hone, hstep⟩, hS⟩
  exact ⟨N, hN, E, hE, G.settled⟩

end StillTwo



/-!
**K'. It can be.** Quantum things with two levels or more meet *still two* as well as the eight demands. So the
premises of `whatever_else` do not contradict each other.
-/

namespace StillTwo

open Matrix Complex HalfATrade HalfATrade.Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {n : Type*} [Fintype n] [DecidableEq n]

theorem isClosed_density : IsClosed {r : Matrix n n ℂ | Density r} := by
  have e : {r : Matrix n n ℂ | Density r} =
      (⋂ x : n → ℂ, {r : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ r *ᵥ x}) ∩ {r | r.trace = 1} := by
    ext r
    rw [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨posSemidef_iff_dotProduct_mulVec_of_complex.mp h.not_below, h.trace_one⟩
    · intro h
      exact ⟨posSemidef_iff_dotProduct_mulVec_of_complex.mpr h.1, h.2⟩
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const ?_)
    (isClosed_eq continuous_id.matrix_trace continuous_const)
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

theorem continuous_chances (E : Q → Matrix n n ℂ) : Continuous fun r : Matrix n n ℂ => Levels.chances E r :=
  continuous_pi fun _ => continuous_pi fun _ =>
    continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace

variable [Fintype Q] {E : Q → Matrix n n ℂ}

/-- The quantum world, seen as a world whose things are quantum things. -/
theorem near_quantum (hE : FullList E) : Near (quantum E) E where
  demands := quantum_meets hE
  full := hE
  one := by
    refine Set.Subset.antisymm ?_ subset_closure
    obtain ⟨g, hg, h⟩ := back_one hE
    intro x hx
    have h1 : ∀ y ∈ (quantum E).one, Density (g y) ∧ Levels.chances E (g y) = y := by
      rintro _ ⟨r, hr, rfl⟩
      rw [h r hr]
      exact ⟨hr, rfl⟩
    exact ⟨g x, closure_minimal (fun y hy => (h1 y hy).1) (isClosed_density.preimage hg) hx,
      closure_minimal (fun y hy => (h1 y hy).2)
        (isClosed_eq ((continuous_chances E).comp hg) continuous_id) hx⟩
  half := by
    rintro _ ⟨R, hR, rfl⟩
    exact ⟨R, hR.not_below.isHermitian, rfl, (step_table hE hR).symm⟩

omit [Fintype Q] in
theorem dealt_add_one (r r' F : Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) :
    dealt (r + r') F R = dealt r F R + dealt r' F R := by
  refine same_of_traces fun A B => ?_
  rw [Matrix.add_mul, trace_add, dealt_trace, dealt_trace, dealt_trace]
  simp only [Matrix.add_mul, Matrix.mul_add, kronecker_add, trace_add]
  ring

theorem dealt_add_two (r F F' : Matrix n n ℂ) (R : Matrix (n × n) (n × n) ℂ) :
    dealt r (F + F') R = dealt r F R + dealt r F' R := by
  refine same_of_traces fun A B => ?_
  rw [Matrix.add_mul, trace_add, dealt_trace, dealt_trace, dealt_trace]
  simp only [Matrix.add_mul, Matrix.mul_add, kronecker_add, trace_add]
  ring

/-- A matrix not below nought is a sum of ways on the rim. -/
theorem sum_of_rim {r : Matrix n n ℂ} (hr : r.PosSemidef) :
    ∃ c : n → n → ℂ, r = ∑ k, vecMulVec (c k) (star (c k)) := by
  open scoped MatrixOrder in
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.PosSemidef.nonneg hr)
  refine ⟨fun k => star (C k), ?_⟩
  rw [hC, star_eq_conjTranspose]
  ext p q
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- What is left of two is not below nought. -/
theorem dealt_posSemidef {r F : Matrix n n ℂ} {R : Matrix (n × n) (n × n) ℂ} (hr : r.PosSemidef)
    (hF : F.PosSemidef) (hR : R.PosSemidef) : (dealt r F R).PosSemidef := by
  obtain ⟨c, hc⟩ := sum_of_rim hr
  obtain ⟨φ, hφ⟩ := sum_of_rim hF
  have h1 : dealt r F R = ∑ k, dealt (vecMulVec (c k) (star (c k))) F R := by
    rw [hc]
    exact map_sum (AddMonoidHom.mk' (fun r => dealt r F R) fun a b => dealt_add_one a b F R) _ _
  have h2 : ∀ r', dealt r' F R = ∑ l, dealt r' (vecMulVec (φ l) (star (φ l))) R := by
    intro r'
    rw [hφ]
    exact map_sum (AddMonoidHom.mk' (fun F => dealt r' F R) fun a b => dealt_add_two r' a b R) _ _
  rw [h1]
  refine posSemidef_sum _ fun k _ => ?_
  rw [h2]
  refine posSemidef_sum _ fun l _ => ?_
  rw [dealt_rim]
  exact (hR.mul_mul_conjTranspose_same _).smul (by norm_num [Complex.le_def])

/-- A rule that goes below nought for no density matrix has a matrix not below nought. -/
theorem rule_posSemidef (hE : FullList E) {f : Option Q → ℝ}
    (hf : ∀ x ∈ (quantum E).one, 0 ≤ yesBy f x) : (ruleMatrix E f).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_of_complex]
  intro v
  by_cases h0 : v = 0
  · simp [h0]
  · obtain ⟨T, hT, hpos⟩ := trace_pos h0
    have hd : Density (T⁻¹ • vecMulVec v (star v)) := by
      refine ⟨(posSemidef_vecMulVec_self_star v).smul (inv_nonneg.mpr hpos.le), ?_⟩
      rw [trace_smul, hT, real_smul, ← ofReal_mul, inv_mul_cancel₀ hpos.ne', ofReal_one]
    have h1 := hf _ ⟨_, hd, rfl⟩
    rw [yesBy_chances E f hd.trace_one, Matrix.smul_mul, trace_smul, smul_re, smul_eq_mul] at h1
    have h2 : 0 ≤ (vecMulVec v (star v) * ruleMatrix E f).trace.re :=
      (mul_nonneg_iff_of_pos_left (inv_pos.mpr hpos)).mp h1
    have h3 := ofReal_trace_mul (posSemidef_vecMulVec_self_star v).isHermitian (rule_herm hE f)
    have h4 : star v ⬝ᵥ ruleMatrix E f *ᵥ v = (vecMulVec v (star v) * ruleMatrix E f).trace := by
      rw [Matrix.trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    rw [h4, ← h3]
    exact_mod_cast h2

/-- **Quantum things meet *still two*.** -/
theorem quantum_still_two [Nonempty Q] (hE : FullList E) : HalfATrade.StillTwo (quantum E) := by
  rintro _ ⟨R, hR, rfl⟩ _ ⟨r, hr, rfl⟩ f hf m hm hsum
  have G := near_quantum hE
  have hR' : R ∈ Pairs (quantum E) E := ⟨hR.not_below.isHermitian, ⟨R, hR, rfl⟩⟩
  have hr' : r ∈ Things (quantum E) E := ⟨hr, ⟨r, hr, rfl⟩⟩
  have hmain := G.main hR' hr' f
  have hp := dealt_posSemidef hr.not_below (rule_posSemidef hE fun x hx => (hf x hx).1) hR.not_below
  obtain ⟨p⟩ := ‹Nonempty Q›
  have h1 : (dealt r (ruleMatrix E f) R).trace.re = m := by
    rw [← four_sum E _ p p, ← hmain, ← hmain, ← hmain, ← hmain]
    exact hsum p p
  have h2 : (dealt r (ruleMatrix E f) R).trace = (m : ℂ) := by
    have h3 := ofReal_trace_mul hp.isHermitian (isHermitian_one (n := n × n) (α := ℂ))
    rw [Matrix.mul_one, h1] at h3
    exact h3.symm
  have h4 : 0 < m := by
    refine lt_of_le_of_ne ?_ (Ne.symm hm)
    rw [← h1]
    exact (Complex.nonneg_iff.mp hp.trace_nonneg).1
  refine ⟨m⁻¹ • dealt r (ruleMatrix E f) R, ⟨hp.smul (inv_nonneg.mpr h4.le), ?_⟩, ?_⟩
  · rw [trace_smul, h2, real_smul, ← ofReal_mul, inv_mul_cancel₀ hm, ofReal_one]
  · funext p a q b
    rw [hmain, table, Matrix.smul_mul, trace_smul, smul_re, smul_eq_mul, div_eq_inv_mul]

/-- **K', word for word.** -/
theorem quantum_things_are_still_two : QuantumThingsAreStillTwo := by
  intro N hN Q _ E hE
  have hc := hE.card_add_one
  rw [Fintype.card_fin] at hc
  have : Nonempty Q := by
    rw [← Fintype.card_pos_iff]
    nlinarith
  exact quantum_still_two hE

end StillTwo

namespace HalfATrade

/-- **Two, whatever else there is.** Let a world with a finite list of questions, not empty, meet all demands but
the last, and let two still be two when one of them has taken a step with a third and the third has answered,
whatever it was asked. Then two can be together in just the ways of two quantum things, the rim counted in. -/
theorem two_whatever_else : WhateverElseThereIs := StillTwo.whatever_else no_others

end HalfATrade
