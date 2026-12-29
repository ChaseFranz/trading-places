import TradingPlaces.Proof.JustQuantumRim

/-!
# Just the quantum things: a world without the rim (part 2)

*What is proved.* `the_rim_can_be_missing`: for each `N` from two on and each full list of
questions there is a world that meets all demands but the last, whose things are quantum things
with `N` levels, half traded, and in which one thing can be in just those ways that positive
definite density matrices give. So the ways on the rim are missing there. So the words *the rim
counted in* cannot be left out of claim F. No joint is needed.

*The way, in plain words.* Say of a matrix that it is inside if some multiple of the matrix one,
above nought, can be taken from it and what is left is not below nought. Take the density matrices
that are inside, for one thing and for pairs. Each demand is met since what it does leads from the
inside to the inside: a toss, a product, half a trade, and an answer of the other. For the demand
*questions* the two density matrices that differ in one question alone are first mixed with the
middle one. That the rim is missing is shown by the matrix with a one in one place and noughts
elsewhere. -/

namespace HalfATrade
namespace JustWorld

open Matrix
open Levels
open scoped Kronecker ComplexOrder

section Inside

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem Inside.mix {r r' : Matrix n n ℂ} (h : Inside r) (h' : Inside r') {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) : Inside (c • r + (1 - c) • r') := by
  obtain ⟨a, ha, h2⟩ := h
  obtain ⟨b, hb, h3⟩ := h'
  refine ⟨c * a + (1 - c) * b, ?_, ?_⟩
  · rcases h0.eq_or_lt with h4 | h4
    · rw [← h4]
      linarith
    · have h5 := mul_pos h4 ha
      have h6 := mul_nonneg (sub_nonneg.2 h1) hb.le
      linarith
  · have h4 := (h2.smul h0).add (h3.smul (sub_nonneg.2 h1))
    convert h4 using 1
    module

omit [Fintype n] in
/-- A toss with a chance above nought for something inside leads to the inside. -/
theorem Inside.mix_rim {r r' : Matrix n n ℂ} (h : Inside r) (h' : r'.PosSemidef) {c : ℝ}
    (h0 : 0 < c) (h1 : c ≤ 1) : Inside (c • r + (1 - c) • r') := by
  obtain ⟨a, ha, h2⟩ := h
  refine ⟨c * a, mul_pos h0 ha, ?_⟩
  have h4 := (h2.smul h0.le).add (h'.smul (sub_nonneg.2 h1))
  convert h4 using 1
  module

omit [Fintype n] in
theorem Inside.kronecker {r r' : Matrix n n ℂ} (h : Inside r) (h' : Inside r')
    (hr' : r'.PosSemidef) : Inside (r ⊗ₖ r') := by
  obtain ⟨a, ha, h2⟩ := h
  obtain ⟨b, hb, h3⟩ := h'
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  have h4 := (h2.kronecker hr').add
    (((Matrix.PosSemidef.one (n := n) (R := ℂ)).kronecker h3).smul ha.le)
  convert h4 using 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    ← Matrix.one_kronecker_one, Complex.real_smul]
  push_cast
  ring

theorem Inside.turn {R : Matrix (n × n) (n × n) ℂ} (h : Inside R) :
    Inside (halfSwap n * R * (halfSwap n)ᴴ) := by
  obtain ⟨a, ha, h2⟩ := h
  refine ⟨a, ha, ?_⟩
  have h3 := h2.mul_mul_conjTranspose_same (halfSwap n)
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    halfSwap_unitary] at h3

/-- What is left for the one after an answer of the other is inside, if the pair is. -/
theorem Inside.rest {R : Matrix (n × n) (n × n) ℂ} (h : Inside R) {F : Matrix n n ℂ}
    (hF : F.PosSemidef) (h0 : F ≠ 0) : Inside (Levels.rest R F) := by
  obtain ⟨a, ha, h2⟩ := h
  have h1 : 0 < F.trace.re := by
    have h3 := Complex.nonneg_iff.mp hF.trace_nonneg
    refine lt_of_le_of_ne h3.1 fun h4 => h0 (hF.trace_eq_zero_iff.mp ?_)
    exact Complex.ext h4.symm h3.2.symm
  have h3 : ((F.trace.re : ℝ) : ℂ) = F.trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp hF.trace_nonneg).2
  refine ⟨a * F.trace.re, mul_pos ha h1, ?_⟩
  have h4 := rest_posSemidef h2 hF
  convert h4 using 1
  ext i j
  simp only [Levels.rest, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, sub_mul,
    Finset.sum_sub_distrib, Complex.real_smul]
  congr 1
  have h5 : ∀ k l, (1 : Matrix (n × n) (n × n) ℂ) (i, k) (j, l) =
      (1 : Matrix n n ℂ) i j * (1 : Matrix n n ℂ) k l := fun k l => by
    rw [← Matrix.one_kronecker_one]
    rfl
  simp only [h5]
  push_cast
  rw [h3, Matrix.trace, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.one_apply_eq, Matrix.diag_apply]
    ring
  · intro l _ hl
    rw [Matrix.one_apply_ne (Ne.symm hl)]
    ring
  · simp

omit [Fintype n] in
theorem Inside.scale {r : Matrix n n ℂ} (h : Inside r) {c : ℝ} (hc : 0 < c) : Inside (c • r) := by
  obtain ⟨a, ha, h2⟩ := h
  refine ⟨c * a, mul_pos hc ha, ?_⟩
  have h3 := h2.smul hc.le
  convert h3 using 1
  module

/-- The matrix in the middle is a density matrix, and it is inside. -/
theorem middle_inside [Nonempty n] :
    Density ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) ∧
      Inside ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩, (Fintype.card n : ℝ)⁻¹, by positivity,
    by rw [sub_self]; exact .zero⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast hN.ne')

end Inside

/-! ## The world of the density matrices that are inside -/

section World

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- The same as the quantum world, but only with the density matrices that are inside. -/
noncomputable def insideWorld (E : Q → Matrix (Fin N) (Fin N) ℂ) : World Q where
  one := chances E '' {r | Density r ∧ Inside r}
  two := table E '' {R | Density R ∧ Inside R}
  step := (quantum E).step

/-- When the other has answered, the one is in a way that is inside, if the pair was. -/
theorem still_inside (hE : FullList E) {R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hR : Density R) (hi : Inside R) (q : Q) (b : Bool) (h : otherSays (table E R) q b ≠ 0) :
    ∃ r, (Density r ∧ Inside r) ∧ chances E r = onceHeard (table E R) q b := by
  have hF := hE.not_below q b
  have hs : otherSays (table E R) q b =
      (R * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ answer E q b)).trace.re := by
    rw [otherSays, table_other]
  have ht : (Levels.rest R (answer E q b)).trace =
      (R * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ answer E q b)).trace := by
    rw [← trace_rest_mul, Matrix.mul_one]
  have hP := rest_posSemidef hR.not_below hF
  have hre : (((Levels.rest R (answer E q b)).trace.re : ℝ) : ℂ) =
      (Levels.rest R (answer E q b)).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp hP.trace_nonneg).2
  have hpos : 0 < (Levels.rest R (answer E q b)).trace.re := by
    refine lt_of_le_of_ne (Complex.nonneg_iff.mp hP.trace_nonneg).1 fun h1 => h ?_
    rw [hs, ← ht, ← h1]
  have hF0 : answer E q b ≠ 0 := by
    intro h1
    rw [hs, h1, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.trace_zero] at h
    exact h rfl
  have h0 : (Levels.rest R (answer E q b)).trace ≠ 0 := by
    rw [← hre]
    exact_mod_cast hpos.ne'
  refine ⟨_, ⟨density_of hP h0, ?_⟩, ?_⟩
  · have h1 := (hi.rest hF hF0).scale (inv_pos.2 hpos)
    have h2 : (Levels.rest R (answer E q b)).trace⁻¹ • Levels.rest R (answer E q b) =
        ((Levels.rest R (answer E q b)).trace.re)⁻¹ • Levels.rest R (answer E q b) := by
      rw [← Complex.coe_smul, Complex.ofReal_inv, hre]
    rw [h2]
    exact h1
  · funext p a
    simp only [chances, onceHeard]
    rw [hs, ← ht, Matrix.smul_mul, Matrix.trace_smul, trace_rest_mul, smul_eq_mul, ← hre,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
    rfl

/-- The world without the rim meets all the demands but the last. -/
theorem insideWorld_meets (hE : FullList E) : ∀ i, i ≠ 8 → Demand (insideWorld E) i := by
  have hq := quantum_meets hE
  have h1 : (insideWorld E).one ⊆ (quantum E).one := Set.image_mono fun r hr => hr.1
  have h2 : (insideWorld E).two ⊆ (quantum E).two := Set.image_mono fun r hr => hr.1
  have hn := hE.nonempty
  intro i hi
  fin_cases i
  · exact ⟨fun x hx => (hq 0 (by decide)).1 x (h1 hx), fun s hs => (hq 0 (by decide)).2 s (h2 hs)⟩
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨r, ⟨hr, hi⟩, rfl⟩ _ ⟨r', ⟨hr', hi'⟩, rfl⟩ c h0 h1
      exact ⟨_, ⟨hr.mix hr' h0 h1, hi.mix hi' h0 h1⟩, chances_toss E r r' c⟩
    · rintro s ⟨R, ⟨hR, hi⟩, rfl⟩ t ⟨R', ⟨hR', hi'⟩, rfl⟩ c h0 h1
      exact ⟨⟨_, ⟨hR.mix hR' h0 h1, hi.mix hi' h0 h1⟩, table_toss E R R' c⟩,
        ((hq 1 (by decide)).2 _ ⟨R, hR, rfl⟩ _ ⟨R', hR', rfl⟩ c h0 h1).2⟩
  · intro q
    obtain ⟨r, r', hr, hr', h3, h4⟩ := differ_in_one hE q
    obtain ⟨hm, hmi⟩ := middle_inside (n := Fin N)
    refine ⟨_, ⟨_, ⟨hm.mix hr (c := 1 / 2) (by norm_num) (by norm_num),
      hmi.mix_rim hr.not_below (by norm_num) (by norm_num)⟩, rfl⟩, _, ⟨_, ⟨hm.mix hr' (c := 1 / 2)
        (by norm_num) (by norm_num), hmi.mix_rim hr'.not_below (by norm_num) (by norm_num)⟩, rfl⟩,
      fun h5 => h3 ?_, fun p hp => ?_⟩
    · rw [chances_toss, chances_toss] at h5
      funext a
      have h6 := congrFun h5 a
      simp only [tossOne] at h6
      linarith
    · rw [chances_toss, chances_toss]
      funext a
      simp only [tossOne, h4 p hp]
  · rintro _ ⟨r, ⟨hr, hi⟩, rfl⟩ _ ⟨r', ⟨hr', hi'⟩, rfl⟩
    exact ⟨_, ⟨hr.kronecker hr', hi.kronecker hi' hr'.not_below⟩, (on_their_own hE hr hr').symm⟩
  · rintro _ ⟨R, ⟨hR, hi⟩, rfl⟩ q b h
    obtain ⟨r, hr, h3⟩ := still_inside hE hR hi q b h
    exact ⟨r, hr, h3⟩
  · rintro _ ⟨R, ⟨hR, hi⟩, rfl⟩
    change (quantum E).step (table E R) ∈ _
    rw [step_table hE hR]
    exact ⟨_, ⟨hR.turn, hi.turn⟩, rfl⟩
  · exact fun s hs => hq 6 (by decide) s (h2 hs)
  · exact fun x hx => hq 7 (by decide) x (h1 hx)
  · exact absurd rfl hi

/-- With the rim the ways are again all those which density matrices give. -/
theorem closure_inside [Fintype Q] (hE : FullList E) :
    closure (insideWorld E).one = quantumWays E := by
  refine Set.Subset.antisymm (closure_minimal ?_ (quantumWays_closed hE)) ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr.1, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hn := hE.nonempty
    obtain ⟨hm, hmi⟩ := middle_inside (n := Fin N)
    -- tosses with a smaller and smaller chance for the middle
    let g : ℝ → Way Q := fun c =>
      tossOne c (chances E ((Fintype.card (Fin N) : ℝ)⁻¹ • 1)) (chances E r)
    have hg : Continuous g := by
      refine continuous_pi fun q => continuous_pi fun a => ?_
      exact (continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const)
    have h0 : g 0 = chances E r := by
      funext q a
      simp [g, tossOne]
    have h1 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (chances E r)) := by
      rw [← h0]
      exact hg.continuousWithinAt.tendsto
    refine mem_closure_of_tendsto h1 ?_
    have h2 : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT one_pos
    filter_upwards [h2] with c hc
    exact ⟨_, ⟨hm.mix hr hc.1.le hc.2, hmi.mix_rim hr.not_below hc.1 hc.2⟩, chances_toss E _ _ c⟩

end World

end JustWorld

open JustWorld Levels

open scoped ComplexOrder in
/-- **The rim can be missing.** Let `N` be two or more, and take a full and finite list of
questions with matrices with `N` rows. There is a world that meets all demands but the last, in
which one thing can be in just those ways that positive definite density matrices give. Its things
are quantum things with `N` levels, half traded, and yet some of the ways which density matrices
give are missing. So the words *the rim counted in* cannot be left out of claim F. (No joint is
needed.) -/
theorem the_rim_can_be_missing {N : ℕ} (hN : 2 ≤ N) {Q : Type*} [Fintype Q]
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) :
    ∃ W : World Q, W.one = {x | ∃ r, Density r ∧ r.PosDef ∧ chances E r = x} ∧
      (∀ i, i ≠ 8 → Demand W i) ∧ QuantumThingsHalfTraded N W ∧ W.one ≠ quantumWays E := by
  refine ⟨insideWorld E, ?_, insideWorld_meets hE, ⟨E, hE, closure_inside hE, ?_⟩, fun h => ?_⟩
  · ext x
    constructor
    · rintro ⟨r, ⟨hr, hi⟩, rfl⟩
      exact ⟨r, hr, (inside_iff_posDef r).1 hi, rfl⟩
    · rintro ⟨r, hr, hi, rfl⟩
      exact ⟨r, ⟨hr, (inside_iff_posDef r).2 hi⟩, rfl⟩
  · rintro _ ⟨R, ⟨hR, -⟩, rfl⟩
    exact ⟨R, hR.not_below.isHermitian, rfl, (step_table hE hR).symm⟩
  · -- a one in the first place and noughts elsewhere
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    let r : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Pi.single i 1)
    have hr : Density r := by
      refine ⟨Matrix.PosSemidef.diagonal fun k => ?_, ?_⟩
      · by_cases hk : k = i
        · subst hk
          simp
        · simp [hk]
      · simp [r, Matrix.trace_diagonal]
    obtain ⟨r', ⟨hr', hi'⟩, h1⟩ : chances E r ∈ (insideWorld E).one := by
      rw [h]
      exact ⟨r, hr, rfl⟩
    have h2 : r' = r := chances_injective hE hr' hr h1
    rw [h2] at hi'
    have h3 := ((inside_iff_posDef r).1 hi').diag_pos (i := j)
    simp [r, hij.symm] at h3

end HalfATrade
