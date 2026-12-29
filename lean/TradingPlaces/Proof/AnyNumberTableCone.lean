import TradingPlaces.Proof.AnyNumberTableMore

/-!
# Any number of things: all sizes of the matrices of a set of rows (part 4)

**What is proved here.** More than the claims need, for later use. `W` is a set of rows of chances,
and the list of questions is full.

* `AnyNumber.matricesOf E W`: the Hermitian matrices whose table is in `W` or on its rim. They are
  a closed and bounded set (`compact_matricesOf`).
* `AnyNumber.allSizes B`: all sizes of the matrices in `B`, nought counted in. This is closed if
  `B` is closed and bounded and all have the trace one (`closed_allSizes`), and it goes along with
  sums and sizes (`allSizes_add`, `allSizes_smul`).
* `AnyNumber.closure_of_allSizes`: the rows in `W`, the rim counted in, are the tables of the
  matrices with the trace one among all sizes of the matrices of `W`.

**The way, in plain words.** No chance is below nought or above one, and what is asked of chances
stays true on the rim. So the rim counted in, `W` is closed and bounded, and so are its matrices,
because small changes of the chances make small changes of the matrix. The size of a matrix is its
trace, so if sizes of such matrices come near something, their traces do, too, and no size runs
away.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-! ## The rim of a set of rows of chances -/

theorem continuous_entry (x : Fin n → Q) (a : Fin n → Bool) : Continuous fun w : Row Q n => w x a :=
  (continuous_apply a).comp (continuous_apply x)

/-- On the rim of a set of rows of chances there are rows of chances, too. -/
theorem closure_chances {W : Set (Row Q n)} (h : ∀ w ∈ W, ChancesOfRow w) :
    ∀ w ∈ closure W, ChancesOfRow w := by
  have h1 : IsClosed {w : Row Q n | ∀ x a, 0 ≤ w x a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun a =>
      isClosed_le continuous_const (continuous_entry x a)
  have h2 : IsClosed {w : Row Q n | ∀ x, ∑ a, w x a = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_finsetSum _ fun a _ => continuous_entry x a) continuous_const
  have h3 : IsClosed {w : Row Q n | OthersByThemselves w} := by
    simp only [OthersByThemselves, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun a =>
      isClosed_iInter fun q => isClosed_eq (continuous_finsetSum _ fun b _ => continuous_entry _ _)
        (continuous_finsetSum _ fun b _ => continuous_entry _ _)
  intro w hw
  exact ⟨closure_minimal (fun v hv => (h v hv).not_below) h1 hw,
    closure_minimal (fun v hv => (h v hv).add_up) h2 hw,
    closure_minimal (fun v hv => (h v hv).others_by_themselves) h3 hw⟩

/-- No chance is above one. -/
theorem chance_le_one {w : Row Q n} (h : ChancesOfRow w) (x : Fin n → Q) (a : Fin n → Bool) :
    w x a ≤ 1 := by
  rw [← h.add_up x]
  exact Finset.single_le_sum (fun b _ => h.not_below x b) (Finset.mem_univ a)

/-- The rim counted in, a set of rows of chances is closed and bounded. -/
theorem compact_closure {W : Set (Row Q n)} (h : ∀ w ∈ W, ChancesOfRow w) :
    IsCompact (closure W) := by
  have hb : IsCompact (Set.pi Set.univ fun _ : Fin n → Q => Set.pi Set.univ fun _ : Fin n → Bool =>
      Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hb.of_isClosed_subset isClosed_closure fun w hw => ?_
  intro x _ a _
  have h1 := closure_chances h w hw
  exact ⟨h1.not_below x a, chance_le_one h1 x a⟩

/-! ## The matrices of a set of rows, and all sizes of them -/

/-- The Hermitian matrices whose table is one of the rows in `W` or on the rim of them. -/
def matricesOf (E : Q → Matrix (Fin N) (Fin N) ℂ) (W : Set (Row Q n)) : Set (Mat N n) :=
  {R | R.IsHermitian ∧ tableOfRow E R ∈ closure W}

/-- All sizes of the matrices in `B`, nought counted in. -/
def allSizes (B : Set (Mat N n)) : Set (Mat N n) := {S | ∃ t : ℝ, 0 ≤ t ∧ ∃ R ∈ B, S = t • R}

/-- A Hermitian matrix whose table is a row of chances has the trace one. -/
theorem trace_one_of_chances [Nonempty Q] {R : Mat N n} (hR : R.IsHermitian)
    (h : ChancesOfRow (tableOfRow E R)) : R.trace = 1 := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have h1 := h.add_up fun _ => q
  rw [sum_tableOfRow] at h1
  have h2 := ofReal_trace_mul hR Matrix.isHermitian_one
  rw [Matrix.mul_one, h1, Complex.ofReal_one] at h2
  exact h2.symm

/-- Each row on the rim or within has a matrix. -/
theorem table_matricesOf [Fintype Q] (hE : FullList E) {W : Set (Row Q n)}
    (h : ∀ w ∈ W, ChancesOfRow w) : tableOfRow E '' matricesOf E W = closure W := by
  ext w
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact hR.2
  · intro hw
    obtain ⟨R, hR, rfl⟩ := exists_matrix hE w (closure_chances h w hw).others_by_themselves
    exact ⟨R, ⟨hR, hw⟩, rfl⟩

/-- For a full list with one question at least, the matrices of a set of rows of chances, the rim
counted in, are a closed and bounded set. -/
theorem compact_matricesOf [Fintype Q] [Nonempty Q] (hE : FullList E) {W : Set (Row Q n)}
    (h : ∀ w ∈ W, ChancesOfRow w) : IsCompact (matricesOf E W) := by
  obtain ⟨G, hG, -, hGR⟩ := exists_read_row (N := N) hE n
  have e : matricesOf E W = G '' closure W := by
    rw [← table_matricesOf hE h, Set.image_image]
    ext R
    constructor
    · intro hR
      exact ⟨R, hR, hGR R hR.1⟩
    · rintro ⟨S, hS, rfl⟩
      change G (tableOfRow E S) ∈ matricesOf E W
      rwa [hGR S hS.1]
  rw [e]
  exact (compact_closure h).image hG

/-- All sizes of a closed and bounded set of matrices with the trace one are a closed set. -/
theorem closed_allSizes {B : Set (Mat N n)} (hB : IsCompact B) (h1 : ∀ R ∈ B, R.trace = 1) :
    IsClosed (allSizes B) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have hc : IsClosed {p : B × Mat N n | 0 ≤ p.2.trace.re ∧ p.2 = p.2.trace.re • p.1.1} := by
    have hs : Continuous fun p : B × Mat N n => p.2 := continuous_snd
    have ht : Continuous fun p : B × Mat N n => p.2.trace.re :=
      Complex.continuous_re.comp hs.matrix_trace
    exact (isClosed_le continuous_const ht).inter
      (isClosed_eq hs (ht.smul (continuous_subtypeVal.comp continuous_fst)))
  have e : allSizes B = Prod.snd '' {p : B × Mat N n | 0 ≤ p.2.trace.re ∧
      p.2 = p.2.trace.re • p.1.1} := by
    ext S
    constructor
    · rintro ⟨t, ht, R, hR, rfl⟩
      have h2 : (t • R).trace.re = t := by
        rw [Matrix.trace_smul, h1 R hR, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
      exact ⟨(⟨R, hR⟩, t • R), ⟨by rw [h2]; exact ht, by rw [h2]⟩, rfl⟩
    · rintro ⟨⟨R, S⟩, ⟨h2, h3⟩, rfl⟩
      exact ⟨_, h2, R.1, R.2, h3⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hc

theorem allSizes_smul {B : Set (Mat N n)} {S : Mat N n} (hS : S ∈ allSizes B) {t : ℝ} (ht : 0 ≤ t) :
    t • S ∈ allSizes B := by
  obtain ⟨s, hs, R, hR, rfl⟩ := hS
  exact ⟨t * s, mul_nonneg ht hs, R, hR, smul_smul _ _ _⟩

/-- If a set of matrices goes along with tosses, all sizes of them go along with sums. -/
theorem allSizes_add {B : Set (Mat N n)}
    (hB : ∀ R ∈ B, ∀ S ∈ B, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c • R + (1 - c) • S ∈ B) {S T : Mat N n}
    (hS : S ∈ allSizes B) (hT : T ∈ allSizes B) : S + T ∈ allSizes B := by
  obtain ⟨s, hs, R, hR, rfl⟩ := hS
  obtain ⟨t, ht, R', hR', rfl⟩ := hT
  rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
  · have h1 : s = 0 := by linarith
    have h2 : t = 0 := by linarith
    exact ⟨0, le_rfl, R, hR, by rw [h1, h2, zero_smul, zero_smul, add_zero]⟩
  · refine ⟨s + t, h0.le, _, hB R hR R' hR' (s / (s + t)) (by positivity)
      ((div_le_one h0).mpr (by linarith)), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ h0.ne',
      add_sub_cancel_left]

/-- If a set of rows goes along with tosses, so do the matrices of these rows, the rim counted in.
-/
theorem matricesOf_toss (E : Q → Matrix (Fin N) (Fin N) ℂ) {W : Set (Row Q n)}
    (hW : ∀ w ∈ W, ∀ v ∈ W, ∀ c, 0 ≤ c → c ≤ 1 → tossRow c w v ∈ W) :
    ∀ R ∈ matricesOf E W, ∀ S ∈ matricesOf E W, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      c • R + (1 - c) • S ∈ matricesOf E W := by
  intro R hR S hS c h0 h1
  refine ⟨(hR.1.smul (IsSelfAdjoint.all _)).add (hS.1.smul (IsSelfAdjoint.all _)), ?_⟩
  rw [tableOfRow_toss]
  have hf : Continuous fun p : Row Q n × Row Q n => tossRow c p.1 p.2 := by
    refine continuous_pi fun x => continuous_pi fun a => ?_
    exact (continuous_const.mul ((continuous_entry x a).comp continuous_fst)).add
      (continuous_const.mul ((continuous_entry x a).comp continuous_snd))
  exact map_mem_closure₂ hf hR.2 hS.2 fun w hw v hv => hW w hw v hv c h0 h1

/-- **The rows are read off from the cone.** For a full list with one question at least and a set
`W` of rows of chances: the rows in `W`, the rim counted in, are the tables of the matrices with
the trace one among all sizes of the matrices of `W`. -/
theorem closure_of_allSizes [Fintype Q] [Nonempty Q] (hE : FullList E) {W : Set (Row Q n)}
    (h : ∀ w ∈ W, ChancesOfRow w) : closure W =
      {w | ∃ R ∈ allSizes (matricesOf E W), R.trace = 1 ∧ tableOfRow E R = w} := by
  have ht : ∀ R ∈ matricesOf E W, R.trace = 1 := fun R hR =>
    trace_one_of_chances hR.1 (closure_chances h _ hR.2)
  ext w
  constructor
  · intro hw
    rw [← table_matricesOf hE h] at hw
    obtain ⟨R, hR, rfl⟩ := hw
    exact ⟨R, ⟨1, zero_le_one, R, hR, (one_smul _ _).symm⟩, ht R hR, rfl⟩
  · rintro ⟨_, ⟨t, -, R, hR, rfl⟩, h1, rfl⟩
    have h2 : t = 1 := by
      have h3 := congrArg Complex.re h1
      rwa [Matrix.trace_smul, ht R hR, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at h3
    rw [h2, one_smul]
    exact hR.2

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
