import TradingPlaces.Proof.HalfATradeSettled
import TradingPlaces.Proof.JustQuantumSheets

/-!
# Just the quantum things: tools for the way from the sheets to the words of chance (part 2)

*What is proved here.* Four things that `JustQuantumWorld.lean` puts together.

1. A matrix of pairs gives a sheet and a table of chances, and each of the two tells the other
   (`table_of_sheet`). A density matrix gives leanings and chances, and each of the two tells the
   other (`leansBy_of_matrix`).
2. The ways which density matrices give are a closed set (`quantumWays_closed`).
3. The closure of a set of ways is told by the closure of the set of their leanings
   (`closure_of_ways`).
4. In a world that meets all demands but the last, the leanings of one thing, with the rim, and the
   step made linear on all sheets are such a body and such a map as `CoreOfSheets` asks for
   (`body_and_step`).

*The way of 4, in plain words.* `HalfATradeWorld.lean` has nearly all of it. New is that the rule
for the one may be any rule not below nought on the body, whatever it gives for *not asked*. When
the other has answered, the one is in a way in which a thing can be, and there the rule is not
below nought. What the sheet gives is twice the chance of the answer times what the rule gives for
this way. If the answer has the chance nought, this is nought. -/

namespace HalfATrade
namespace JustWorld

open Matrix
open Levels
open World_ hiding answer table
open Worlds hiding table sheet_trade sheet_toss leaning_otherNames
open scoped Kronecker ComplexOrder

/-! ## Matrices of pairs, sheets and tables -/

section Matrices

variable {Q : Type*} {N : ℕ}

theorem sign_eq_sg (a : Bool) : sign a = sg a := by cases a <;> rfl

/-- The matrix of an answer, out of the matrix one and *yes less no*. -/
theorem answer_eq (E : Q → Matrix (Fin N) (Fin N) ℂ) (q : Q) (a : Bool) :
    answer E q a = (1 / 2 : ℂ) • (yesLessNo E none + (sg a : ℂ) • yesLessNo E (some q)) := by
  cases a
  · simp only [answer, yesLessNo, sg]
    push_cast
    module
  · simp only [answer, yesLessNo, sg]
    push_cast
    module

/-- **The table of a matrix of pairs is told by its sheet.** -/
theorem table_of_sheet (E : Q → Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : table E R = unsheet (sheetOf E R) := by
  funext p a q b
  have h : ∀ A B C D : Matrix (Fin N) (Fin N) ℂ, ∀ s t : ℝ,
      (R * (((1 / 2 : ℂ) • (A + (s : ℂ) • B)) ⊗ₖ ((1 / 2 : ℂ) • (C + (t : ℂ) • D)))).trace.re =
      ((R * (A ⊗ₖ C)).trace.re + s * (R * (B ⊗ₖ C)).trace.re + t * (R * (A ⊗ₖ D)).trace.re +
        s * t * (R * (B ⊗ₖ D)).trace.re) / 4 := by
    intro A B C D s t
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.add_kronecker,
      Matrix.kronecker_add, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul]
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    simp only [Complex.re_ofReal_mul, Complex.add_re, mul_add]
    ring
  simp only [table, unsheet, sheetOf]
  rw [answer_eq, answer_eq, h]

/-- The leanings which a matrix with the trace one gives, and the chances which it gives. -/
theorem leansBy_of_matrix (E : Q → Matrix (Fin N) (Fin N) ℂ) {r : Matrix (Fin N) (Fin N) ℂ}
    (hr : r.trace = 1) : leansBy (fun q => (r * yesLessNo E (some q)).trace.re) = chances E r := by
  funext q a
  have h1 : (r * yesLessNo E (some q)).trace.re = 2 * (r * E q).trace.re - 1 := by
    simp only [yesLessNo, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, hr, smul_eq_mul, Complex.sub_re, Complex.one_re]
    have e : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.re_ofReal_mul]
  cases a
  · simp only [leansBy, chances, answer, sg, h1, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      hr, Complex.sub_re, Complex.one_re]
    ring
  · simp only [leansBy, chances, answer, sg, h1]
    ring

end Matrices

/-! ## The ways which density matrices give are a closed set -/

section Closed

variable {Q : Type*} {N : ℕ}

theorem isClosed_density : IsClosed {r : Matrix (Fin N) (Fin N) ℂ | Density r} := by
  have h1 : IsClosed {r : Matrix (Fin N) (Fin N) ℂ | r.trace = 1} :=
    isClosed_eq (continuous_id.matrix_trace) continuous_const
  have h2 : IsClosed {r : Matrix (Fin N) (Fin N) ℂ | r.PosSemidef} := by
    have h3 : {r : Matrix (Fin N) (Fin N) ℂ | r.PosSemidef} =
        ⋂ x : Fin N → ℂ, {r | 0 ≤ star x ⬝ᵥ (r *ᵥ x)} := by
      ext r
      simp only [Set.mem_iInter]
      exact Matrix.posSemidef_iff_dotProduct_mulVec_of_complex
    rw [h3]
    refine isClosed_iInter fun x => ?_
    have h4 : Continuous fun r : Matrix (Fin N) (Fin N) ℂ => star x ⬝ᵥ (r *ᵥ x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact isClosed_le continuous_const h4
  have h5 : {r : Matrix (Fin N) (Fin N) ℂ | Density r} =
      {r | r.PosSemidef} ∩ {r | r.trace = 1} := by
    ext r
    exact ⟨fun h => ⟨h.not_below, h.trace_one⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h5]
  exact h2.inter h1

/-- The traces of a matrix with the matrix one and with those of the questions. -/
noncomputable def traces (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] (Option Q → ℂ) :=
  LinearMap.pi fun i =>
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulRight ℂ (withOne E i))

theorem traces_apply (E : Q → Matrix (Fin N) (Fin N) ℂ) (r : Matrix (Fin N) (Fin N) ℂ)
    (i : Option Q) : traces E r i = (r * withOne E i).trace := rfl

/-- **The ways which the density matrices give are a closed set,** if the list of questions is full
and finite. -/
theorem quantumWays_closed [Fintype Q] {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) :
    IsClosed (quantumWays E) := by
  have h1 : LinearMap.ker (traces E) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro r hr
    exact eq_zero_of_list hE fun i => congrFun hr i
  have h2 := LinearMap.isClosedEmbedding_of_injective h1
  have h3 := h2.isClosedMap _ (isClosed_density (N := N))
  let give : Way Q → Option Q → ℂ := fun x i => i.elim 1 fun q => (x q true : ℂ)
  have hgive : Continuous give := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact continuous_const
    | some q =>
      exact Complex.continuous_ofReal.comp ((continuous_apply true).comp (continuous_apply q))
  have h4 : quantumWays E = give ⁻¹' (traces E '' {r | Density r}) ∩
      {x | ∀ q, x q true + x q false = 1} := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨r, hr, ?_⟩, (chances_of_one hE hr).add_up⟩
      funext i
      cases i with
      | none =>
        rw [traces_apply]
        simp only [withOne, Matrix.mul_one, hr.trace_one]
        rfl
      | some q =>
        rw [traces_apply]
        exact (ofReal_trace_mul hr.not_below.isHermitian (hE.not_below q true).isHermitian).symm
    · rintro ⟨⟨r, hr, h⟩, hx⟩
      refine ⟨r, hr, ?_⟩
      have h5 : ∀ q, chances E r q true = x q true := fun q => by
        have h6 : (r * E q).trace = (x q true : ℂ) := congrFun h (some q)
        change (r * E q).trace.re = _
        rw [h6, Complex.ofReal_re]
      funext q a
      cases a with
      | true => exact h5 q
      | false =>
        have h7 := (chances_of_one hE hr).add_up q
        have h8 : x q true + x q false = 1 := hx q
        have h9 := h5 q
        linarith
  rw [h4]
  refine (h3.preimage hgive).inter ?_
  have h5 : {x : Way Q | ∀ q, x q true + x q false = 1} = ⋂ q, {x | x q true + x q false = 1} := by
    ext x
    simp
  rw [h5]
  have h6 : ∀ q a, Continuous fun x : Way Q => x q a := fun q a =>
    (continuous_apply a).comp (continuous_apply q)
  exact isClosed_iInter fun q => isClosed_eq ((h6 q true).add (h6 q false)) continuous_const

end Closed

/-! ## Ways and leanings, with the rim -/

section Rim

variable {Q : Type*}

theorem continuous_leansBy : Continuous (leansBy : (Q → ℝ) → Way Q) := by
  refine continuous_pi fun q => continuous_pi fun a => ?_
  exact (continuous_const.add (continuous_const.mul (continuous_apply q))).div_const 2

theorem continuous_leaning : Continuous (leaning : Way Q → Q → ℝ) := by
  refine continuous_pi fun q => ?_
  have h : ∀ a, Continuous fun x : Way Q => x q a := fun a =>
    (continuous_apply a).comp (continuous_apply q)
  exact (h true).sub (h false)

/-- **The closure of a set of ways,** in which the chances of yes and of no add up to one, is told
by the closure of the set of their leanings. -/
theorem closure_of_ways {X : Set (Way Q)} (hX : ∀ x ∈ X, ∀ q, x q true + x q false = 1) :
    closure X = leansBy '' closure (leaning '' X) := by
  have h1 : Topology.IsClosedEmbedding (leansBy : (Q → ℝ) → Way Q) :=
    Function.LeftInverse.isClosedEmbedding leaning_leansBy continuous_leaning continuous_leansBy
  rw [← h1.closure_image_eq, Set.image_image]
  congr 1
  ext x
  constructor
  · exact fun hx => ⟨x, hx, leansBy_leaning (hX x hx)⟩
  · rintro ⟨y, hy, rfl⟩
    change leansBy (leaning y) ∈ X
    rw [leansBy_leaning (hX y hy)]
    exact hy

end Rim

/-! ## From a world to a body and a map of sheets -/

section Body

variable {Q : Type*}

/-- What the sheet gives for any rule of the one and an answer of the other, written out. -/
theorem ofSheet_answer [Fintype Q] [DecidableEq Q] {s : Both Q} (hs : ChancesOfTwo s)
    (e : Option Q → ℝ) (q : Q) (b : Bool) :
    ofSheet (sheet s) e (twiceTheChance q (sign b)) =
      2 * otherSays s q b * ofRow e (row (leaning (onceHeard s q b))) := by
  have h : ∀ i, ∑ j, e i * twiceTheChance q (sign b) j * sheet s i j =
      e i * (sheet s i none + sign b * sheet s i (some q)) := by
    intro i
    rw [Fintype.sum_option]
    simp only [twiceTheChance, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  simp only [ofSheet, h, ofRow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | none =>
    rw [show sheet s none none = 1 from rfl, told_otherSays hs]
    simp only [row]
    ring
  | some p =>
    rw [told_onceHeard hs]
    simp only [row]
    ring

/-- **After an answer.** Let a rule be not below nought on the ways of one thing, whatever it gives
for *not asked*, and let the one still be a thing once the other has answered. Then the rule does
not go below nought for the one when the other has answered. -/
theorem not_below_answer [Fintype Q] [DecidableEq Q] {W : World Q} {s : Both Q}
    (hc : ChancesOfTwo s) (h4 : ∀ q b, otherSays s q b ≠ 0 → onceHeard s q b ∈ W.one)
    {e : Option Q → ℝ} (he : ∀ Z ∈ leanings W, 0 ≤ ofRow e (row Z)) (q : Q) (b : Bool) :
    0 ≤ ofSheet (sheet s) e (twiceTheChance q (sign b)) := by
  rw [ofSheet_answer hc]
  have h5 : 0 ≤ otherSays s q b := add_nonneg (hc.not_below _ _ _ _) (hc.not_below _ _ _ _)
  rcases h5.eq_or_lt with h6 | h6
  · simp [← h6]
  · exact mul_nonneg (by linarith) (he _ ⟨_, h4 q b h6.ne', rfl⟩)

/-- What two rules give after the map `T` of two that are each on their own. -/
def after [Fintype Q] (T : Sheet Q →ₗ[ℝ] Sheet Q) (e f : Option Q → ℝ)
    (z : (Q → ℝ) × (Q → ℝ)) : ℝ := ofSheet (T (pair (row z.1) (row z.2))) e f

theorem continuous_after [Fintype Q] (T : Sheet Q →ₗ[ℝ] Sheet Q) (e f : Option Q → ℝ) :
    Continuous (after T e f) := by
  have h1 : ∀ i, Continuous fun z : (Q → ℝ) × (Q → ℝ) => row z.1 i := fun i =>
    (continuous_apply i).comp (continuous_row.comp continuous_fst)
  have h2 : ∀ i, Continuous fun z : (Q → ℝ) × (Q → ℝ) => row z.2 i := fun i =>
    (continuous_apply i).comp (continuous_row.comp continuous_snd)
  have ha : Continuous fun z : (Q → ℝ) × (Q → ℝ) => pair (row z.1) (row z.2) :=
    continuous_pi fun i => continuous_pi fun j => (h1 i).mul (h2 j)
  have hs : Continuous fun F : Sheet Q => ofSheet F e f := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ?_
    exact (continuous_apply j).comp (continuous_apply i)
  have hT : Continuous T := T.continuous_of_finiteDimensional
  exact hs.comp (hT.comp ha)

/-- What does not go below nought after the map for two members of a set does not go below nought
for two members of its closure. -/
theorem after_on_closure [Fintype Q] (T : Sheet Q →ₗ[ℝ] Sheet Q) (e f : Option Q → ℝ)
    {S : Set (Q → ℝ)} (h : ∀ X ∈ S, ∀ Y ∈ S, 0 ≤ after T e f (X, Y)) {X Y : Q → ℝ}
    (hX : X ∈ closure S) (hY : Y ∈ closure S) : 0 ≤ after T e f (X, Y) := by
  have h1 : IsClosed {z | 0 ≤ after T e f z} :=
    isClosed_le continuous_const (continuous_after T e f)
  have h2 : closure (S ×ˢ S) ⊆ {z | 0 ≤ after T e f z} :=
    closure_minimal (fun z hz => h z.1 hz.1 z.2 hz.2) h1
  rw [closure_prod_eq] at h2
  exact h2 (Set.mk_mem_prod hX hY)
/-- **From a world to a body and a map of sheets.** Let a world with a finite list of questions,
not empty, meet all demands but the names of yes and no, where *still a thing* need be met only
after one step of two that were each on its own. Then the leanings of the ways of one thing, with
the rim, are a convex and compact body with inner points, and none is above one. And one linear
map of all sheets does what the step does. Done twice, it makes the two things change places. It
leaves two that are alike as they are. And no rule that is not below nought on the body goes below
nought for the one when the other has answered. -/
theorem body_and_step [Fintype Q] [DecidableEq Q] [Nonempty Q] {W : World Q}
    (h : ∀ i, i ≠ 4 → i ≠ 8 → Demand W i) (h4 : StillAfterOneStep W) :
    Convex ℝ (closure (leanings W)) ∧ IsCompact (closure (leanings W)) ∧
      (interior (closure (leanings W))).Nonempty ∧
      (∀ X ∈ closure (leanings W), ∀ q, |X q| ≤ 1) ∧
      ∃ T : Sheet Q →ₗ[ℝ] Sheet Q, (∀ s ∈ W.two, T (sheet s) = sheet (W.step s)) ∧
        (∀ F i j, T (T F) i j = F j i) ∧
        (∀ X ∈ closure (leanings W), T (fun i j => row X i * row X j) =
          fun i j => row X i * row X j) ∧
        ∀ X ∈ closure (leanings W), ∀ Y ∈ closure (leanings W), ∀ e : Option Q → ℝ,
          (∀ Z ∈ closure (leanings W), 0 ≤ ofRow e (row Z)) → ∀ q, ∀ b : ℝ, b = 1 ∨ b = -1 →
          0 ≤ ofSheet (T (fun i j => row X i * row Y j)) e (twiceTheChance q b) := by
  obtain ⟨h1, h2, h3, T, hT, htwice, hE, -, -, -⟩ := body_and_map h h4
  have d0 := h 0 (by decide) (by decide)
  have d3 := h 3 (by decide) (by decide)
  have d5 := h 5 (by decide) (by decide)
  have hbox : closure (leanings W) ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun q => (leaning_box (d0.1 x hx) q).1, fun q => (leaning_box (d0.1 x hx) q).2⟩
  refine ⟨h1, h2, h3, fun X hX q => abs_le.2 ⟨(hbox hX).1 q, (hbox hX).2 q⟩, T, hT,
    fun F i j => congrFun (congrFun (htwice F) i) j, fun X _ => ?_, fun X hX Y hY e he q b hb => ?_⟩
  · have h5 := hE (pair (row X) (row X))
    rw [turn_pair, map_add] at h5
    funext i j
    have h6 : T (pair (row X) (row X)) i j + T (pair (row X) (row X)) i j =
        pair (row X) (row X) i j + pair (row X) (row X) i j := congrFun (congrFun h5 i) j
    change T (pair (row X) (row X)) i j = pair (row X) (row X) i j
    linarith
  · have key : ∀ b, 0 ≤ after T e (twiceTheChance q (sign b)) (X, Y) := by
      refine fun b => after_on_closure T _ _ ?_ hX hY
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h7 := d3 x hx y hy
      have h8 := not_below_answer (d0.2 _ (d5 _ h7)) (h4 x hx y hy)
        (fun Z hZ => he Z (subset_closure hZ)) q b
      rwa [← hT _ h7, sheet_onTheirOwn (d0.1 x hx) (d0.1 y hy)] at h8
    rcases hb with rfl | rfl
    · exact key true
    · exact key false

end Body

end JustWorld
end HalfATrade
