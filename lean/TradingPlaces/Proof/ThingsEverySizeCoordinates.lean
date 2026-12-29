import TradingPlaces.Proof.ThingsEverySizeLists
import TradingPlaces.Proof.ThingsEverySizeSettled

/-!
# Things of every size: other coordinates, and turning over (part 3, claim M, helper 5 of 5)

**What is proved here.**

* `EverySize.same_one_iff`: two full lists for quantum things, asked the same finitely many
  questions, allow the same ways of one thing if and only if the second is the first one in other
  coordinates, or the first one turned over in other coordinates.
* `EverySize.ways_of_one_settle`: then they allow the same ways of two, and half the trade does
  the same for both, or it does for the one list what half the trade undone does for the other.
* `EverySize.way_round`: and this goes on to every size: the ways of one and of two are the same
  at each size, and the way round of the steps is the same at all sizes, or the other one at all
  sizes.

**The way, in plain words.** A change of coordinates for one thing gives one for a pair: the same
change for both hands. It goes along with half the trade, and the questions to a pair in the new
coordinates are the new questions to a pair. Turning over takes half the trade to half the trade
undone, and the questions to a pair, turned over, are the questions turned over to a pair. So both
can be done at each size.
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ## In other coordinates -/

section Coordinates

variable {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (E : Q → Matrix n n ℂ)

/-- The list in other coordinates. -/
def inOther (V : Matrix m n ℂ) (E : Q → Matrix n n ℂ) : Q → Matrix m m ℂ := fun q => V * E q * Vᴴ

omit [Fintype m] [DecidableEq n] in
include hV' in
theorem answer_inOther [DecidableEq n] (q : Q) (a : Bool) :
    answer (inOther V E) q a = V * answer E q a * Vᴴ := by
  cases a
  · change 1 - V * E q * Vᴴ = V * (1 - E q) * Vᴴ
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV']
  · rfl

omit [DecidableEq m] in
include hV in
theorem trace_inOther (X A : Matrix n n ℂ) :
    (V * X * Vᴴ * (V * A * Vᴴ)).trace = (X * A).trace := by
  calc (V * X * Vᴴ * (V * A * Vᴴ)).trace = (V * (X * (Vᴴ * V) * A) * Vᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (X * A).trace := by
        rw [hV, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

omit [DecidableEq m] in
include hV in
theorem density_inOther {r : Matrix n n ℂ} (hr : Density r) : Density (V * r * Vᴴ) := by
  refine ⟨hr.not_below.mul_mul_conjTranspose_same V, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, hr.trace_one]

include hV hV' in
theorem chances_inOther (r : Matrix n n ℂ) : chances (inOther V E) (V * r * Vᴴ) = chances E r := by
  funext q a
  simp only [chances]
  rw [answer_inOther hV', trace_inOther hV]

omit [Fintype n] [DecidableEq m] in
include hV in
theorem both_unit : (V ⊗ₖ V)ᴴ * (V ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV, Matrix.one_kronecker_one]

omit [DecidableEq n] [Fintype m] in
include hV' in
theorem both_unit' : (V ⊗ₖ V) * (V ⊗ₖ V)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV', Matrix.one_kronecker_one]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem both_mul (A B : Matrix n n ℂ) :
    (V ⊗ₖ V) * (A ⊗ₖ B) * (V ⊗ₖ V)ᴴ = (V * A * Vᴴ) ⊗ₖ (V * B * Vᴴ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

include hV hV' in
theorem table_inOther (R : Matrix (n × n) (n × n) ℂ) :
    table (inOther V E) ((V ⊗ₖ V) * R * (V ⊗ₖ V)ᴴ) = table E R := by
  funext p a q b
  simp only [table]
  rw [answer_inOther hV', answer_inOther hV', ← both_mul, trace_inOther (both_unit hV)]

include hV hV' in
theorem one_inOther : (quantum (inOther V E)).one = (quantum E).one := by
  apply Set.Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    have h1 : Density (Vᴴ * r * Vᴴᴴ) :=
      density_inOther (V := Vᴴ) (by rw [Matrix.conjTranspose_conjTranspose, hV']) hr
    refine ⟨_, h1, ?_⟩
    rw [← chances_inOther hV hV', Matrix.conjTranspose_conjTranspose]
    congr 1
    calc V * (Vᴴ * r * V) * Vᴴ = (V * Vᴴ) * r * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = r := by rw [hV', Matrix.one_mul, Matrix.mul_one]
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, density_inOther hV hr, chances_inOther hV hV' E r⟩

include hV hV' in
theorem two_inOther : (quantum (inOther V E)).two = (quantum E).two := by
  have hU := both_unit hV
  have hU' := both_unit' hV'
  apply Set.Subset.antisymm
  · rintro _ ⟨R, hR, rfl⟩
    have h1 : Density ((V ⊗ₖ V)ᴴ * R * (V ⊗ₖ V)ᴴᴴ) :=
      density_inOther (V := (V ⊗ₖ V)ᴴ) (by rw [Matrix.conjTranspose_conjTranspose, hU']) hR
    refine ⟨_, h1, ?_⟩
    rw [← table_inOther hV hV', Matrix.conjTranspose_conjTranspose]
    congr 1
    calc (V ⊗ₖ V) * ((V ⊗ₖ V)ᴴ * R * (V ⊗ₖ V)) * (V ⊗ₖ V)ᴴ =
          ((V ⊗ₖ V) * (V ⊗ₖ V)ᴴ) * R * ((V ⊗ₖ V) * (V ⊗ₖ V)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = R := by rw [hU', Matrix.one_mul, Matrix.mul_one]
  · rintro _ ⟨R, hR, rfl⟩
    exact ⟨_, density_inOther hU hR, table_inOther hV hV' E R⟩

theorem halfSwap_both (V : Matrix m n ℂ) : halfSwap m * (V ⊗ₖ V) = (V ⊗ₖ V) * halfSwap n := by
  have h : swap m * (V ⊗ₖ V) = (V ⊗ₖ V) * swap n := by
    have h1 := congrArg Matrix.conjTranspose (swap_mul (n := n) (V ⊗ₖ V)ᴴ)
    rw [Matrix.conjTranspose_mul, swap_conj, Matrix.conjTranspose_conjTranspose] at h1
    rw [h1, swap_mul]
    ext ⟨a, b⟩ ⟨i, j⟩
    simp [Matrix.kroneckerMap_apply, mul_comm]
  simp only [halfSwap, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h]

include hV hV' in
/-- In other coordinates half the trade does the same. -/
theorem step_inOther (hE : FullList E) (hF : FullList (inOther V E)) :
    ∀ s ∈ (quantum E).two, (quantum (inOther V E)).step s = (quantum E).step s := by
  rintro _ ⟨R, hR, rfl⟩
  conv_lhs => rw [← table_inOther hV hV' E R]
  rw [step_table hF (density_inOther (both_unit hV) hR), step_table hE hR,
    ← table_inOther hV hV' E]
  congr 1
  have h1 := halfSwap_both V
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h2
  calc halfSwap m * ((V ⊗ₖ V) * R * (V ⊗ₖ V)ᴴ) * (halfSwap m)ᴴ =
        (halfSwap m * (V ⊗ₖ V)) * R * ((V ⊗ₖ V)ᴴ * (halfSwap m)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (V ⊗ₖ V) * (halfSwap n * R * (halfSwap n)ᴴ) * (V ⊗ₖ V)ᴴ := by
        rw [h1, h2]
        simp only [Matrix.mul_assoc]

omit [Fintype m] in
include hV' in
theorem listOfTwo_inOther : listOfTwo (inOther V E) = inOther (V ⊗ₖ V) (listOfTwo E) := by
  funext o
  rcases o with p | q | ⟨p, q⟩
  · change (V * E p * Vᴴ) ⊗ₖ 1 = (V ⊗ₖ V) * (E p ⊗ₖ 1) * (V ⊗ₖ V)ᴴ
    rw [both_mul, Matrix.mul_one, hV']
  · change 1 ⊗ₖ (V * E q * Vᴴ) = (V ⊗ₖ V) * (1 ⊗ₖ E q) * (V ⊗ₖ V)ᴴ
    rw [both_mul, Matrix.mul_one, hV']
  · exact (both_mul _ _).symm

end Coordinates

/-! ## Turned over -/

section Over

variable (E : Q → Matrix n n ℂ)

/-- The list with each matrix turned over: rows and columns change places. -/
def turnedOver (E : Q → Matrix n n ℂ) : Q → Matrix n n ℂ := fun q => (E q)ᵀ

omit [Fintype n] [DecidableEq n] in
theorem turnedOver_twice : turnedOver (turnedOver E) = E := rfl

omit [Fintype n] in
theorem answer_turnedOver (q : Q) (a : Bool) : answer (turnedOver E) q a = (answer E q a)ᵀ := by
  cases a
  · change 1 - (E q)ᵀ = (1 - E q)ᵀ
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  · rfl

omit [DecidableEq n] in
theorem trace_turnedOver (X A : Matrix n n ℂ) : (Xᵀ * Aᵀ).trace = (X * A).trace := by
  rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

omit [DecidableEq n] in
theorem density_turnedOver {r : Matrix n n ℂ} (hr : Density r) : Density rᵀ :=
  ⟨hr.not_below.transpose, by rw [Matrix.trace_transpose, hr.trace_one]⟩

theorem chances_turnedOver (r : Matrix n n ℂ) : chances (turnedOver E) rᵀ = chances E r := by
  funext q a
  simp only [chances]
  rw [answer_turnedOver, trace_turnedOver]

theorem table_turnedOver (R : Matrix (n × n) (n × n) ℂ) :
    table (turnedOver E) Rᵀ = table E R := by
  funext p a q b
  simp only [table]
  rw [answer_turnedOver, answer_turnedOver, Matrix.kroneckerMap_transpose, trace_turnedOver]

theorem one_turnedOver : (quantum (turnedOver E)).one = (quantum E).one := by
  have h : ∀ E : Q → Matrix n n ℂ, (quantum E).one ⊆ (quantum (turnedOver E)).one := by
    rintro E _ ⟨r, hr, rfl⟩
    exact ⟨_, density_turnedOver hr, chances_turnedOver E r⟩
  exact Set.Subset.antisymm (h (turnedOver E)) (h E)

theorem two_turnedOver : (quantum (turnedOver E)).two = (quantum E).two := by
  have h : ∀ E : Q → Matrix n n ℂ, (quantum E).two ⊆ (quantum (turnedOver E)).two := by
    rintro E _ ⟨R, hR, rfl⟩
    exact ⟨_, density_turnedOver hR, table_turnedOver E R⟩
  exact Set.Subset.antisymm (h (turnedOver E)) (h E)

omit [Fintype n] in
theorem swap_transpose : (swap n)ᵀ = swap n := by
  ext i j
  rw [Matrix.transpose_apply, swap_apply, swap_apply]
  have : (j.swap = i) ↔ (i.swap = j) := by
    constructor <;> (rintro rfl; simp)
  simp [this]

omit [Fintype n] in
theorem halfSwap_transpose : (halfSwap n)ᵀ = halfSwap n := by
  rw [halfSwap, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, swap_transpose]

/-- What a step undone does, written with the matrix of the pair. -/
theorem undone_table (hE : FullList E) {R : Matrix (n × n) (n × n) ℂ} (hR : Density R) :
    (undone (quantum E)).step (table E R) = table E ((halfSwap n)ᴴ * R * halfSwap n) := by
  change trade ((quantum E).step (table E R)) = _
  rw [step_table hE hR, ← table_swap]
  congr 1
  calc swap n * (halfSwap n * R * (halfSwap n)ᴴ) * swap n =
        (swap n * halfSwap n) * R * ((halfSwap n)ᴴ * swap n) := by simp only [Matrix.mul_assoc]
    _ = (halfSwap n)ᴴ * R * halfSwap n := by rw [swap_mul_halfSwap, halfSwap_conj_mul_swap]

/-- With each matrix turned over half the trade does what half the trade undone did. -/
theorem step_turnedOver (hE : FullList E) (hF : FullList (turnedOver E)) :
    ∀ s ∈ (quantum E).two, (quantum (turnedOver E)).step s = (undone (quantum E)).step s := by
  rintro _ ⟨R, hR, rfl⟩
  conv_lhs => rw [← table_turnedOver E R]
  rw [step_table hF (density_turnedOver hR), undone_table E hE hR, ← table_turnedOver E]
  congr 1
  have h : ((halfSwap n)ᴴ)ᵀ = (halfSwap n)ᴴ := by
    rw [halfSwap_conj, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, swap_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, h, halfSwap_transpose, Matrix.mul_assoc]

omit [Fintype n] in
theorem listOfTwo_turnedOver : listOfTwo (turnedOver E) = turnedOver (listOfTwo E) := by
  funext o
  rcases o with p | q | ⟨p, q⟩
  · change (E p)ᵀ ⊗ₖ 1 = (E p ⊗ₖ 1)ᵀ
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  · change 1 ⊗ₖ (E q)ᵀ = (1 ⊗ₖ E q)ᵀ
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  · exact Matrix.kroneckerMap_transpose _ _ _

omit [Fintype n] in
/-- A full list turned over is a full list. -/
theorem fullList_turnedOver (hE : FullList E) :
    FullList (turnedOver E) := by
  have e : withOne (turnedOver E) =
      (Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap ∘ withOne E := by
    funext o
    cases o
    · exact Matrix.transpose_one.symm
    · rfl
  refine ⟨fun q a => ?_, ?_, ?_⟩
  · rw [answer_turnedOver]
    exact (hE.not_below q a).transpose
  · rw [e]
    exact hE.apart.map' _ (LinearEquiv.ker _)
  · rw [e, Set.range_comp, Submodule.span_image, top_le_iff.mp hE.enough, Submodule.map_top,
      LinearEquiv.range]

end Over

/-! ## The ways of one settle the ways of two -/

section Same

variable {E : Q → Matrix n n ℂ} {F : Q → Matrix m m ℂ} {V : Matrix m n ℂ}

/-- In other coordinates the ways of two are the same, and half the trade does the same. -/
theorem pairs_inOther (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (hE : FullList E)
    (hF : FullList (inOther V E)) : (quantum E).two = (quantum (inOther V E)).two ∧
      ∀ s ∈ (quantum E).two, (quantum E).step s = (quantum (inOther V E)).step s :=
  ⟨(two_inOther hV hV' E).symm, fun s hs => (step_inOther hV hV' E hE hF s hs).symm⟩

/-- Turned over, and in other coordinates, the ways of two are the same, and half the trade does
what half the trade undone did. -/
theorem pairs_turned (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (hE : FullList E)
    (hF : FullList (inOther V (turnedOver E))) :
    (quantum E).two = (quantum (inOther V (turnedOver E))).two ∧ ∀ s ∈ (quantum E).two,
      (quantum E).step s = (undone (quantum (inOther V (turnedOver E)))).step s := by
  refine ⟨((two_inOther hV hV' _).trans (two_turnedOver E)).symm, fun s hs => ?_⟩
  have hT := fullList_turnedOver E hE
  change _ = trade ((quantum (inOther V (turnedOver E))).step s)
  rw [step_inOther hV hV' _ hT hF s (by rwa [two_turnedOver]), step_turnedOver E hE hT s hs]
  rfl

/-- **When two lists allow the same ways of one.** Two full lists for quantum things, asked the
same finitely many questions, allow the same ways of one thing if and only if the second list is
the first one in other coordinates, or the first one turned over in other coordinates. -/
theorem same_one_iff [Fintype Q] (hE : FullList E) (hF : FullList F) :
    (quantum E).one = (quantum F).one ↔ ∃ V : Matrix m n ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (F = inOther V E ∨ F = inOther V (turnedOver E)) := by
  constructor
  · intro h
    obtain ⟨V, hV, hV', h1 | h1⟩ := list_settled hE hF h
    · exact ⟨V, hV, hV', .inl (funext h1)⟩
    · exact ⟨V, hV, hV', .inr (funext h1)⟩
  · rintro ⟨V, hV, hV', rfl | rfl⟩
    · exact (one_inOther hV hV' E).symm
    · rw [one_inOther hV hV', one_turnedOver]

/-- **The ways of one settle the ways of two, and the step but for the way round.** Let two full
lists for quantum things, asked the same finitely many questions, allow the same ways of one
thing. Then they allow the same ways of two. And half the trade does the same for both, for all
ways of two, or for all ways of two it does for the one list what half the trade undone does for
the other. -/
theorem ways_of_one_settle [Fintype Q] (hE : FullList E) (hF : FullList F)
    (h : (quantum E).one = (quantum F).one) : (quantum E).two = (quantum F).two ∧
      ((∀ s ∈ (quantum E).two, (quantum E).step s = (quantum F).step s) ∨
        ∀ s ∈ (quantum E).two, (quantum E).step s = (undone (quantum F)).step s) := by
  obtain ⟨V, hV, hV', rfl | rfl⟩ := (same_one_iff hE hF).mp h
  · have h1 := pairs_inOther hV hV' hE hF
    exact ⟨h1.1, .inl h1.2⟩
  · have h1 := pairs_turned hV hV' hE hF
    exact ⟨h1.1, .inr h1.2⟩

end Same

/-! ## At every size -/

section Every

variable {Q : Type} {N N' : ℕ}

theorem listFor_inOther {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (E : Q → Matrix (Fin N) (Fin N) ℂ) : ∀ k, ∃ V' : Matrix (RowsFor N' k) (RowsFor N k) ℂ,
      V'ᴴ * V' = 1 ∧ V' * V'ᴴ = 1 ∧ listFor (inOther V E) k = inOther V' (listFor E k)
  | 0 => ⟨V, hV, hV', rfl⟩
  | k + 1 => by
    obtain ⟨V', h1, h2, h3⟩ := listFor_inOther hV hV' E k
    refine ⟨V' ⊗ₖ V', both_unit h1, both_unit' h2, ?_⟩
    change listOfTwo (listFor (inOther V E) k) = inOther (V' ⊗ₖ V') (listOfTwo (listFor E k))
    rw [h3, listOfTwo_inOther h2]

theorem listFor_turnedOver (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    ∀ k, listFor (turnedOver E) k = turnedOver (listFor E k)
  | 0 => rfl
  | k + 1 => by
    change listOfTwo (listFor (turnedOver E) k) = turnedOver (listOfTwo (listFor E k))
    rw [listFor_turnedOver E k, listOfTwo_turnedOver]

/-- **The way round is the same at all sizes, or the other one at all sizes.** Let two full lists
for quantum things, asked the same finitely many questions, allow the same ways of one thing. Then
they allow the same ways of one and of two at every size. And half the trade does the same for
both at every size, or at every size it does for the one list what half the trade undone does for
the other. -/
theorem way_round [Fintype Q] {E : Q → Matrix (Fin N) (Fin N) ℂ}
    {F : Q → Matrix (Fin N') (Fin N') ℂ} (hE : FullList E) (hF : FullList F)
    (h : (quantum E).one = (quantum F).one) :
    (∀ k, (quantum (listFor E k)).one = (quantum (listFor F k)).one ∧
      (quantum (listFor E k)).two = (quantum (listFor F k)).two) ∧
    ((∀ k, ∀ s ∈ (quantum (listFor E k)).two,
        (quantum (listFor E k)).step s = (quantum (listFor F k)).step s) ∨
      ∀ k, ∀ s ∈ (quantum (listFor E k)).two,
        (quantum (listFor E k)).step s = (undone (quantum (listFor F k))).step s) := by
  obtain ⟨V, hV, hV', rfl | rfl⟩ := (same_one_iff hE hF).mp h
  · have h1 : ∀ k, (quantum (listFor E k)).one = (quantum (listFor (inOther V E) k)).one ∧
        (quantum (listFor E k)).two = (quantum (listFor (inOther V E) k)).two ∧
        ∀ s ∈ (quantum (listFor E k)).two,
          (quantum (listFor E k)).step s = (quantum (listFor (inOther V E) k)).step s := by
      intro k
      obtain ⟨V', h1, h2, h3⟩ := listFor_inOther hV hV' E k
      have hk := fullList_listFor hF k
      rw [h3] at hk ⊢
      exact ⟨(one_inOther h1 h2 _).symm, pairs_inOther h1 h2 (fullList_listFor hE k) hk⟩
    exact ⟨fun k => ⟨(h1 k).1, (h1 k).2.1⟩, .inl fun k => (h1 k).2.2⟩
  · have h1 : ∀ k, (quantum (listFor E k)).one =
          (quantum (listFor (inOther V (turnedOver E)) k)).one ∧
        (quantum (listFor E k)).two = (quantum (listFor (inOther V (turnedOver E)) k)).two ∧
        ∀ s ∈ (quantum (listFor E k)).two, (quantum (listFor E k)).step s =
          (undone (quantum (listFor (inOther V (turnedOver E)) k))).step s := by
      intro k
      obtain ⟨V', h1, h2, h3⟩ := listFor_inOther hV hV' (turnedOver E) k
      have hk := fullList_listFor hF k
      rw [h3, listFor_turnedOver] at hk ⊢
      exact ⟨((one_inOther h1 h2 _).trans (one_turnedOver _)).symm,
        pairs_turned h1 h2 (fullList_listFor hE k) hk⟩
    exact ⟨fun k => ⟨(h1 k).1, (h1 k).2.1⟩, .inr fun k => (h1 k).2.2⟩

end Every

end EverySize
end HalfATrade
