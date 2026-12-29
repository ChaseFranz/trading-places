import TradingPlaces.Proof.AnyNumberFirstEight

/-!
# Any number of things: the cones of a kind of thing, part by part (part 4)

**What is proved here.** `M` is a kind of thing, `E` a full list of questions, and
`AnyNumber.coneOf E M n` holds all sizes of the Hermitian matrices whose table is a way of `n`
things or on the rim of these ways. The parts that make up the cones of `AnyNumberJoint.lean` are
shown one by one, here the first of them, the others in `AnyNumberConesMeet.lean`:

* `AnyNumber.closed_coneOf`, `coneOf_add`, `coneOf_size`: the cones are closed and go along with
  sums and sizes, by the demands 0 and 1.
* `AnyNumber.coneOf_none`: for no thing the cone holds just the numbers that are not below nought.
* `AnyNumber.coneOf_one`: for one thing the cone holds just the matrices that are not below
  nought, if the ways of one thing, the rim counted in, are those of a quantum thing.
* `AnyNumber.coneOf_to`: whether a rule leads from cone to cone has to be shown for the ways
  themselves only.

**The way, in plain words.** What holds for each way itself and goes along with small changes
holds on the rim, too, because the matrix is read off from the chances and small changes of the
chances make small changes of the matrix (`matricesOf_subset`). The ways, the rim counted in, are
bounded, and so all sizes of them are a closed set. For no thing there is one matrix with the
trace one only, and for one thing a matrix is told by its chances.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- **The cone of `n` things.** All sizes, nought counted in, of the Hermitian matrices whose
table is a way of `n` things or on the rim of these ways. -/
def coneOf (E : Q → Matrix (Fin N) (Fin N) ℂ) (M : Many Q) (n : ℕ) : Set (Mat N n) :=
  allSizes (matricesOf E (M.rows n))

/-! ## From the ways to the rim -/

/-- **What holds for the ways and goes along with small changes holds on the rim.** Take a full
list with finitely many questions, one at least, a set `W` of rows of chances and a closed set `S`
of matrices. If each Hermitian matrix with a table in `W` is in `S`, then so is each Hermitian
matrix with a table on the rim of `W`. -/
theorem matricesOf_subset [Fintype Q] [Nonempty Q] (hE : FullList E) {W : Set (Row Q n)}
    (hW : ∀ w ∈ W, ChancesOfRow w) {S : Set (Mat N n)} (hS : IsClosed S)
    (h : ∀ R : Mat N n, R.IsHermitian → tableOfRow E R ∈ W → R ∈ S) : matricesOf E W ⊆ S := by
  obtain ⟨G, hG, -, hGR⟩ := exists_read_row (N := N) hE n
  have h1 : closure W ⊆ G ⁻¹' S := by
    refine closure_minimal (fun w hw => ?_) (hS.preimage hG)
    obtain ⟨R, hR, rfl⟩ := exists_matrix hE w (hW w hw).others_by_themselves
    change G (tableOfRow E R) ∈ S
    rw [hGR R hR]
    exact h R hR hw
  intro R hR
  have h2 : G (tableOfRow E R) ∈ S := h1 hR.2
  rwa [hGR R hR.1] at h2

/-- A Hermitian matrix whose table is a way of `n` things is in the cone. -/
theorem mem_coneOf (M : Many Q) {R : Mat N n} (hR : R.IsHermitian)
    (hw : tableOfRow E R ∈ M.rows n) : R ∈ coneOf E M n :=
  ⟨1, zero_le_one, R, ⟨hR, subset_closure hw⟩, (one_smul _ _).symm⟩

/-- If there is a way of `n` things, nought is in the cone. -/
theorem zero_mem_coneOf [Fintype Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0)
    (h : (M.rows n).Nonempty) : (0 : Mat N n) ∈ coneOf E M n := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨R, hR, rfl⟩ := exists_matrix hE w (d0 n w hw).others_by_themselves
  exact ⟨0, le_rfl, R, ⟨hR, subset_closure hw⟩, (zero_smul _ _).symm⟩

theorem coneOf_hermitian {M : Many Q} {R : Mat N n} (hR : R ∈ coneOf E M n) : R.IsHermitian := by
  obtain ⟨t, -, S, hS, rfl⟩ := hR
  exact hS.1.smul (IsSelfAdjoint.all _)

theorem trace_matricesOf [Nonempty Q] (M : Many Q) (d0 : Asked M 0) :
    ∀ R ∈ matricesOf E (M.rows n), R.trace = 1 := fun _ hR =>
  trace_one_of_chances hR.1 (closure_chances (d0 n) _ hR.2)

/-- The cones are closed, if all answers come by chance. -/
theorem closed_coneOf [Fintype Q] [Nonempty Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0) :
    IsClosed (coneOf E M n) :=
  closed_allSizes (compact_matricesOf hE (d0 n)) (trace_matricesOf M d0)

theorem coneOf_size {M : Many Q} {R : Mat N n} (hR : R ∈ coneOf E M n) {t : ℝ} (ht : 0 ≤ t) :
    t • R ∈ coneOf E M n := allSizes_smul hR ht

/-- The cones go along with sums, if the ways go along with tosses. -/
theorem coneOf_add (M : Many Q) (d1 : Asked M 1) {R S : Mat N n} (hR : R ∈ coneOf E M n)
    (hS : S ∈ coneOf E M n) : R + S ∈ coneOf E M n :=
  allSizes_add (matricesOf_toss E (d1.1 n)) hR hS

/-- **It is enough to show it for the ways themselves.** Take a full list with finitely many
questions, one at least, let all answers come by chance, and take a rule from matrices of `n`
things to matrices of `m` things that goes along with small changes and with sizes. If it leads
from each Hermitian matrix whose table is a way of `n` things to the cone of `m` things, then it
leads from the cone of `n` things to the cone of `m` things. -/
theorem coneOf_to [Fintype Q] [Nonempty Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0) {m : ℕ}
    {f : Mat N n → Mat N m} (hf : Continuous f) (hs : ∀ (t : ℝ) R, f (t • R) = t • f R)
    (h : ∀ R : Mat N n, R.IsHermitian → tableOfRow E R ∈ M.rows n → f R ∈ coneOf E M m) :
    ∀ R ∈ coneOf E M n, f R ∈ coneOf E M m := by
  rintro _ ⟨t, ht, R, hR, rfl⟩
  rw [hs]
  exact coneOf_size (matricesOf_subset hE (d0 n) ((closed_coneOf hE M d0).preimage hf) h hR) ht

/-! ## None and one -/

/-- For no thing a matrix is a number times the matrix one. -/
theorem none_is_its_trace (R : Mat N 0) : R = R.trace • (1 : Mat N 0) := by
  ext k l
  obtain rfl := Subsingleton.elim k l
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.trace,
    Fintype.sum_unique, Subsingleton.elim k default]
  rfl

/-- A matrix not below nought is its trace, a number not below nought, times something. -/
theorem trace_not_below {m : Type*} [Fintype m] {R : Matrix m m ℂ} (hR : R.PosSemidef) :
    0 ≤ R.trace.re ∧ ((R.trace.re : ℝ) : ℂ) = R.trace := by
  have h := Complex.nonneg_iff.mp hR.trace_nonneg
  exact ⟨h.1, Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; exact h.2)⟩

/-- Each matrix that is not below nought is nought, or a density matrix times a number above
nought. -/
theorem nought_or_density {m : Type*} [Fintype m] {R : Matrix m m ℂ} (hR : R.PosSemidef) :
    R = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ ∃ r, Density r ∧ R = t • r := by
  obtain ⟨h1, h2⟩ := trace_not_below hR
  by_cases h0 : R.trace.re = 0
  · left
    refine hR.trace_eq_zero_iff.mp ?_
    rw [← h2, h0, Complex.ofReal_zero]
  · right
    refine ⟨_, h1, _, density_scaled hR h0, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- For no thing the cone holds just the matrices that are not below nought, if there is a way in
which none can be together. -/
theorem coneOf_none [Fintype Q] [Nonempty Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0)
    (h : (M.rows 0).Nonempty) (R : Mat N 0) : R ∈ coneOf E M 0 ↔ R.PosSemidef := by
  constructor
  · rintro ⟨t, ht, S, hS, rfl⟩
    have h1 : S = 1 := by
      rw [none_is_its_trace S, trace_matricesOf M d0 S hS, one_smul]
    rw [h1]
    exact Matrix.PosSemidef.one.smul ht
  · intro hR
    obtain ⟨w, hw⟩ := h
    obtain ⟨S, hS, rfl⟩ := exists_matrix hE w (d0 0 w hw).others_by_themselves
    have hS' : S ∈ matricesOf E (M.rows 0) := ⟨hS, subset_closure hw⟩
    have h1 : S = 1 := by
      rw [none_is_its_trace S, trace_matricesOf M d0 S hS', one_smul]
    obtain ⟨h2, h3⟩ := trace_not_below hR
    refine ⟨R.trace.re, h2, S, hS', ?_⟩
    rw [h1, ← Complex.coe_smul, h3]
    exact none_is_its_trace R

/-- The matrices of the ways of one thing, the rim counted in, are the density matrices, if these
ways are those of a quantum thing. -/
theorem matricesOf_one [Nonempty Q] (hE : FullList E) (M : Many Q)
    (hone : closure M.one = quantumWays E) (R : Mat N 1) :
    R ∈ matricesOf E (M.rows 1) ↔ Density R := by
  have key : tableOfRow E R ∈ closure (M.rows 1) ↔
      ∃ r, Density r ∧ chances E r = chances E (toOne R) := by
    rw [← table_toOne, ← mem_closure_one, hone]
    rfl
  constructor
  · rintro ⟨hR, hw⟩
    obtain ⟨r, hr, h⟩ := key.mp hw
    have h1 : ofOne r = R := by
      refine table_tells hE (ofOne_density.mpr hr).not_below.isHermitian hR ?_
      rw [table_ofOne, h, table_toOne]
    rw [← h1]
    exact ofOne_density.mpr hr
  · intro hR
    exact ⟨hR.not_below.isHermitian, key.mpr ⟨_, toOne_density.mpr hR, rfl⟩⟩

/-- For one thing the cone holds just the matrices that are not below nought, if the ways of one
thing, the rim counted in, are those of a quantum thing. -/
theorem coneOf_one [Fintype Q] [Nonempty Q] (hE : FullList E) (M : Many Q) (d0 : Asked M 0)
    (h : (M.rows 1).Nonempty) (hone : closure M.one = quantumWays E) (R : Mat N 1) :
    R ∈ coneOf E M 1 ↔ R.PosSemidef := by
  constructor
  · rintro ⟨t, ht, S, hS, rfl⟩
    exact ((matricesOf_one hE M hone S).mp hS).not_below.smul ht
  · intro hR
    rcases nought_or_density hR with rfl | ⟨t, ht, r, hr, rfl⟩
    · exact zero_mem_coneOf hE M d0 h
    · exact ⟨t, ht, r, (matricesOf_one hE M hone r).mpr hr, rfl⟩

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
