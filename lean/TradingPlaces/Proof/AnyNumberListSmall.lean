import TradingPlaces.Proof.AnyNumberListHelpers

/-!
# Many small turns with two helpers make a phase (part 4, the list alone, file 5 of 6)

What is proved: let `r` be the way of a first helper that can come on its own, and `A` an answer
that can be heard, with the chance one in the way `r`, such that `r A` twice is `r A` once. Then
the phase `exp (-i t)` on the part `r A` of the thing at `i`, and nothing on the rest, leads from
ways to ways, for each real `t` (`keeps_phase`).

The way in plain words: a turn with two helpers is a linear map of the ways of the `n` things. It
is written out in the sine and the cosine of the angle (`small_form`), and so is the phase
(`flow_form`). To first order they are the same, by file 4. The second orders are noise. With many
small turns the noise goes away, by file 1.
-/

namespace HalfATrade.AnyNumber.FromList

open Matrix Complex Topology
open scoped ComplexOrder

variable {N n : ℕ}

/-! ### The maps -/

/-- `X` from the left and `Y` from the right. -/
def around (X Y : Mat N n) : Mat N n →ₗ[ℂ] Mat N n :=
  LinearMap.mulRight ℂ Y ∘ₗ LinearMap.mulLeft ℂ X

@[simp] theorem around_apply (X Y R : Mat N n) : around X Y R = X * R * Y := rfl

/-- Two helpers come on their own, `X` is done from the left and `Y` from the right, and then the
second helper is not heeded and the first gives the answer `A`. -/
noncomputable def withHelp (A r : Matrix (Fin N) (Fin N) ℂ) (X Y : Mat N (n + 1 + 1)) :
    Mat N n →ₗ[ℂ] Mat N n :=
  (1 / N : ℂ) • (leftTwo A ∘ₗ (LinearMap.mulRight ℂ Y ∘ₗ LinearMap.mulLeft ℂ X) ∘ₗ helped r)

@[simp] theorem withHelp_apply (A r : Matrix (Fin N) (Fin N) ℂ) (X Y : Mat N (n + 1 + 1))
    (R : Mat N n) : withHelp A r X Y R = (1 / N : ℂ) • leftTwo A (X * helped r R * Y) := rfl

/-- One turn of the thing at `i` with two helpers. -/
noncomputable def small (A r : Matrix (Fin N) (Fin N) ℂ) (i : Fin n) (θ : ℝ) :
    Mat N n →ₗ[ℂ] Mat N n :=
  withHelp A r (turnBy (there i) (firstHelper n) (secondHelper n) θ)
    (turnBy (there i) (firstHelper n) (secondHelper n) θ)ᴴ

theorem helpTurn (i : Fin n) (θ : ℝ) :
    (turnBy (there i) (firstHelper n) (secondHelper n) θ : Mat N (n + 1 + 1)) =
      1 + ((Real.cos θ : ℂ) - 1) • helpPart i +
        ((Real.sin θ * (2 / √15) : ℝ) : ℂ) • helpWay i := rfl

theorem helpTurn_conj (i : Fin n) (θ : ℝ) :
    (turnBy (there i) (firstHelper n) (secondHelper n) θ : Mat N (n + 1 + 1))ᴴ =
      1 + ((Real.cos θ : ℂ) - 1) • helpPart i -
        ((Real.sin θ * (2 / √15) : ℝ) : ℂ) • helpWay i := by
  rw [helpTurn]
  simp only [conjTranspose_add, conjTranspose_smul, helpPart_conj, helpWay_conj, conjTranspose_one,
    Complex.star_def, map_sub, conj_ofReal, map_one]
  module

theorem small_form (A r : Matrix (Fin N) (Fin N) ℂ) (i : Fin n) (θ : ℝ) :
    small A r i θ = withHelp A r 1 1 +
      ((Real.sin θ * (2 / √15) : ℝ) : ℂ) •
        (withHelp A r (helpWay i) 1 - withHelp A r 1 (helpWay i)) +
      ((Real.cos θ : ℂ) - 1) • (withHelp A r (helpPart i) 1 + withHelp A r 1 (helpPart i)) +
      (((Real.cos θ : ℂ) - 1) * ((Real.cos θ : ℂ) - 1)) •
        withHelp A r (helpPart i) (helpPart i) +
      (((Real.cos θ : ℂ) - 1) * ((Real.sin θ * (2 / √15) : ℝ) : ℂ)) •
        (withHelp A r (helpWay i) (helpPart i) - withHelp A r (helpPart i) (helpWay i)) +
      (((Real.sin θ * (2 / √15) : ℝ) : ℂ) * ((Real.sin θ * (2 / √15) : ℝ) : ℂ)) •
        (-withHelp A r (helpWay i) (helpWay i)) := by
  apply LinearMap.ext
  intro R
  rw [small, helpTurn_conj, helpTurn]
  generalize ((Real.sin θ * (2 / √15) : ℝ) : ℂ) = s
  generalize (Real.cos θ : ℂ) - 1 = c
  simp only [withHelp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, map_add, map_sub, map_smul]
  module

theorem deriv_sine : HasDerivAt (fun θ : ℝ => ((Real.sin θ * (2 / √15) : ℝ) : ℂ))
    ((2 / √15 : ℝ) : ℂ) 0 := by
  have h := ((Real.hasDerivAt_sin 0).mul_const (2 / √15)).ofReal_comp
  simpa using h

theorem deriv_cosine : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ) - 1) 0 0 := by
  have h := ((Real.hasDerivAt_cos 0).ofReal_comp).sub_const 1
  simpa using h

/-! ### The flow -/

/-- A phase on the part `M`, and nothing on the rest. -/
noncomputable def phaseOn (M : Mat N n) (t : ℝ) : Mat N n := 1 + (cexp (-(t : ℂ) * I) - 1) • M

theorem phaseOn_conj (M : Mat N n) (t : ℝ) :
    (phaseOn M t)ᴴ = 1 + (cexp ((t : ℂ) * I) - 1) • Mᴴ := by
  simp only [phaseOn, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    map_sub, map_one, ← Complex.exp_conj, map_mul, map_neg, conj_ofReal, conj_I, neg_mul_neg]

theorem phaseOn_add {M : Mat N n} (hM : M * M = M) (s t : ℝ) :
    phaseOn M (s + t) = phaseOn M s * phaseOn M t := by
  have h : cexp (-((s + t : ℝ) : ℂ) * I) = cexp (-(s : ℂ) * I) * cexp (-(t : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [phaseOn, h, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hM]
  module

/-- What the phase on `M` does to the ways. -/
noncomputable def flow (M : Mat N n) (θ : ℝ) : Mat N n →ₗ[ℂ] Mat N n :=
  around (phaseOn M (θ * (2 / √15))) (phaseOn M (θ * (2 / √15)))ᴴ

theorem flow_add {M : Mat N n} (hM : M * M = M) (s t : ℝ) :
    flow M (s + t) = flow M s * flow M t := by
  apply LinearMap.ext
  intro R
  simp [flow, add_mul, phaseOn_add hM, conjTranspose_mul, Matrix.mul_assoc]

theorem flow_form (M : Mat N n) (θ : ℝ) :
    flow M θ = around 1 1 + (cexp (-((θ * (2 / √15) : ℝ) : ℂ) * I) - 1) • around M 1 +
      (cexp (((θ * (2 / √15) : ℝ) : ℂ) * I) - 1) • around 1 Mᴴ +
      ((cexp (-((θ * (2 / √15) : ℝ) : ℂ) * I) - 1) * (cexp (((θ * (2 / √15) : ℝ) : ℂ) * I) - 1)) •
        around M Mᴴ := by
  apply LinearMap.ext
  intro R
  rw [flow, phaseOn_conj, phaseOn]
  generalize cexp (-((θ * (2 / √15) : ℝ) : ℂ) * I) - 1 = u
  generalize cexp (((θ * (2 / √15) : ℝ) : ℂ) * I) - 1 = v
  simp only [around_apply, LinearMap.add_apply, LinearMap.smul_apply, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem deriv_back : HasDerivAt (fun θ : ℝ => cexp (-((θ * (2 / √15) : ℝ) : ℂ) * I) - 1)
    (-((2 / √15 : ℝ) : ℂ) * I) 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 / √15)).ofReal_comp.fun_neg).mul_const
    I).cexp.sub_const 1
  simpa using h

theorem deriv_forth : HasDerivAt (fun θ : ℝ => cexp (((θ * (2 / √15) : ℝ) : ℂ) * I) - 1)
    (((2 / √15 : ℝ) : ℂ) * I) 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 / √15)).ofReal_comp).mul_const
    I).cexp.sub_const 1
  simpa using h

/-! ### What can be heard -/

/-- The answer with the matrix `A` can be heard from any one of up to `m` things: what is left for
the others is one of their ways. -/
def Heard (m : ℕ) (K : (n : ℕ) → Set (Mat N n)) (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ n < m, ∀ R ∈ K (n + 1), ∀ i, leftOnce i R A ∈ K n

variable {m : ℕ} {F : Set (Matrix (Fin N) (Fin N) ℂ)} {K : (n : ℕ) → Set (Mat N n)}

theorem leftOnce_add (i : Fin (n + 1)) (R : Mat N (n + 1)) (A B : Matrix (Fin N) (Fin N) ℂ) :
    leftOnce i R (A + B) = leftOnce i R A + leftOnce i R B := by
  ext k l; simp [leftOnce, mul_add, Finset.sum_add_distrib]

theorem leftOnce_size (i : Fin (n + 1)) (R : Mat N (n + 1)) (t : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) : leftOnce i R (t • A) = t • leftOnce i R A := by
  ext k l; simp [leftOnce, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem Heard.add (h : Needed m F K) {A B : Matrix (Fin N) (Fin N) ℂ} (hA : Heard m K A)
    (hB : Heard m K B) : Heard m K (A + B) := by
  intro n hn R hR i
  rw [leftOnce_add]; exact h.add n hn.le _ (hA n hn R hR i) _ (hB n hn R hR i)

theorem Heard.size (h : Needed m F K) {A : Matrix (Fin N) (Fin N) ℂ} (hA : Heard m K A) {t : ℝ}
    (ht : 0 ≤ t) : Heard m K (t • A) := by
  intro n hn R hR i
  rw [leftOnce_size]; exact h.size n hn.le _ (hA n hn R hR i) t ht

theorem heard_of_mem (h : Needed m F K) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ F) :
    Heard m K A := fun n hn R hR i => h.heard n hn R hR i A hA

/-- One may also not heed what is said: the matrix one can be heard. -/
theorem heard_one (h : Needed m F K) : Heard m K (1 : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨A, hA⟩ := h.some_answer
  have := (heard_of_mem h hA).add h (heard_of_mem h (h.opposite A hA))
  simpa using this

/-- One more in the way `r`, sizes counted in, can come on its own to any ways of fewer than `m`
things. -/
def Alone (m : ℕ) (K : (n : ℕ) → Set (Mat N n)) (r : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ n < m, ∀ R ∈ K n, withOneMore R r ∈ K (n + 1)

/-- One that is evenly mixed can come on its own, because one in each of the levels can. -/
theorem alone_even (h : Needed m F K) (hN : N ≠ 0) :
    Alone m K (1 : Matrix (Fin N) (Fin N) ℂ) := by
  intro n hn R hR
  have h1 : withOneMore R 1 = ∑ a : Fin N, withOneMore R (Matrix.single a a 1) := by
    ext k l
    simp [withOneMore, Matrix.sum_apply, Matrix.one_apply, Matrix.single_apply, ite_and]
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  rw [h1]
  exact Finset.sum_induction_nonempty _ (· ∈ K (n + 1)) (fun A B hA hB => h.add _ hn A hA B hB)
    Finset.univ_nonempty fun a _ => h.alone n hn R hR a

/-- **A small turn with two helpers leads from ways to ways,** if `A` can be heard, if one in the
way `r` can come on its own, and if with the two helpers there are no more than `m` things. -/
theorem small_keeps (h : Needed m F K) (hN : N ≠ 0) (hn : n + 2 ≤ m)
    {A r : Matrix (Fin N) (Fin N) ℂ} (hA : Heard m K A) (hr : Alone m K r) (i : Fin n) (θ : ℝ) :
    ∀ R ∈ K n, small A r i θ R ∈ K n := by
  intro R hR
  have h1 : helped r R ∈ K (n + 1 + 1) :=
    alone_even h hN _ (by omega) _ (hr _ (by omega) _ hR)
  have h2 := keeps_turn h (by omega) (there_ne_first i) (there_ne_second i) first_ne_second θ _ h1
  have h3 : leftTwo A _ ∈ K n := hA _ (by omega) _
    (heard_one h _ (by omega) _ h2 (Fin.last (n + 1))) (Fin.last n)
  have h4 := h.size n (by omega) _ h3 (1 / N : ℝ) (by positivity)
  have h5 : small A r i θ R = (1 / N : ℝ) • leftTwo A
      (turnBy (there i) (firstHelper n) (secondHelper n) θ * helped r R *
        (turnBy (there i) (firstHelper n) (secondHelper n) θ)ᴴ) := by
    rw [small, withHelp_apply, ← Complex.coe_smul]; push_cast; rfl
  rw [h5]; exact h4

/-! ### Many small ones -/

theorem atPlace_mul (i : Fin n) (A B : Matrix (Fin N) (Fin N) ℂ) :
    atPlace i A * atPlace i B = atPlace i (A * B) := by
  ext k l
  have h : ∀ x, (∀ j, j ≠ i → Function.update k i x j = l j) ↔ ∀ j, j ≠ i → k j = l j := by
    intro x
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Function.update_of_ne hj]
  rw [atPlace_mul_entry]
  simp only [atPlace, Matrix.of_apply, h, Function.update_self, Matrix.mul_apply]
  split <;> simp

/-- **Many small turns make a phase.** The cones and the answers are as in `Needed` for up to `m`
things, there is a level at least, and there are `n` things with `n + 2` at most `m`. `r` and `A`
are Hermitian, one in the way `r` can come on its own, `A` can be heard, the chance of `A` in the
way `r` is one, and `r A` twice is `r A` once. Then the phase `exp (-i t)` on the part `r A` of
the thing at `i`, and nothing on the rest, leads from ways to ways, for each real `t`. -/
theorem keeps_phase (h : Needed m F K) (hN : N ≠ 0) (hn : n + 2 ≤ m)
    {A r : Matrix (Fin N) (Fin N) ℂ} (hA : Heard m K A) (hAh : A.IsHermitian) (hr : Alone m K r)
    (hrh : r.IsHermitian) (h1 : (r * A).trace = 1) (hM : r * A * (r * A) = r * A) (i : Fin n)
    (t : ℝ) : Keeps K (phaseOn (atPlace i (r * A)) t) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hMM : atPlace i (r * A) * atPlace i (r * A) = atPlace i (r * A) := by rw [atPlace_mul, hM]
  have hone : (withHelp A r 1 1 : Mat N n →ₗ[ℂ] Mat N n) = 1 := by
    apply LinearMap.ext
    intro R
    rw [withHelp_apply, one_mul, mul_one, leftTwo_none, h1, smul_smul]
    simp [hN']
  have hone' : (around 1 1 : Mat N n →ₗ[ℂ] Mat N n) = 1 := by
    apply LinearMap.ext
    intro R
    simp
  have hsame : ((2 / √15 : ℝ) : ℂ) • (withHelp A r (helpWay i) 1 - withHelp A r 1 (helpWay i)) =
      (-((2 / √15 : ℝ) : ℂ) * I) • around (atPlace i (r * A)) 1 +
        (((2 / √15 : ℝ) : ℂ) * I) • around 1 (atPlace i (r * A))ᴴ := by
    apply LinearMap.ext
    intro R
    have := first_order hrh hAh h1 R i
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, withHelp_apply,
      around_apply, mul_one, one_mul, ← smul_sub, this, smul_smul]
    rw [one_div, inv_mul_cancel₀ hN']
    module
  intro R hR
  have key := keeps_of_forms (h.closed n (by omega)) deriv_sine deriv_cosine deriv_back deriv_forth
    (by simp) (by simp) (by simp) (by simp) (f := small A r i) (g := flow (atPlace i (r * A)))
    (fun θ => by rw [small_form, hone]) (fun θ => by rw [flow_form, hone']) hsame (flow_add hMM)
    (small_keeps h hN hn hA hr i) (t * (√15 / 2)) hR
  have h15 : (√15 : ℝ) ≠ 0 := by positivity
  have ht : t * (√15 / 2) * (2 / √15) = t := by field_simp
  simpa [flow, ht] using key

end HalfATrade.AnyNumber.FromList
