import TradingPlaces.Proof.JustQuantumWorld

/-!
# Just the quantum things: the list of questions may be endless (part 2)

*What is proved,* given the third joint (`CoreOfSheets`).

* `quantum_endless_list`: the list of questions may be finite or not, and *each question asks for
  something of its own* is not demanded. It is enough that one thing can be in more than one way,
  and that finitely many questions tell apart all ways in which one thing can be. Then one thing
  is a quantum thing with `N` levels for some `N` from two on. Each question has a matrix. Some
  `N` times `N` less one of the questions are a full list. The ways of one thing, with the rim,
  are those which the density matrices give for the whole list, and a step is half a trade.

*The way, in plain words.* Take a shortest list of questions that tells all (`shortest_list` in
`HalfATradeWorld.lean`). The world seen through these questions alone meets all demands but the
last, so claim F holds for it. The leaning on any other question is told by one rule from the
leanings on the short list (`told_by_rule`). The same rule makes the matrix of this question out
of the matrices of the short list. Neither this matrix nor what is missing to one is below nought,
since the chances are not. And the same rule tells the sheet of two on the whole list from the
sheet on the short one. -/

namespace HalfATrade
namespace JustWorld

open Matrix
open Levels
open World_ hiding answer table
open Worlds hiding table sheet_trade sheet_toss leaning_otherNames
open scoped Kronecker ComplexOrder

section Matrices

variable {N : ℕ}

/-- A Hermitian matrix with which no density matrix has a trace below nought is not below nought. -/
theorem posSemidef_of_densities {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (h : ∀ r, Density r → 0 ≤ (r * A).trace.re) : A.PosSemidef := by
  have h1 : ∀ P : Matrix (Fin N) (Fin N) ℂ, P.PosSemidef → 0 ≤ (P * A).trace := by
    intro P hP
    rw [← ofReal_trace_mul hP.isHermitian hA]
    refine Complex.zero_le_real.2 ?_
    by_cases h0 : P.trace = 0
    · rw [hP.trace_eq_zero_iff.mp h0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    · have h2 := h _ (density_of hP h0)
      have h3 : P.trace = ((P.trace.re : ℝ) : ℂ) := by
        have h4 := ofReal_trace_mul hP.isHermitian (Matrix.isHermitian_one (n := Fin N) (α := ℂ))
        rw [Matrix.mul_one] at h4
        exact h4.symm
      have h5 : 0 ≤ P.trace.re := (Complex.nonneg_iff.mp hP.trace_nonneg).1
      have h6 : (P * A).trace = (P.trace.re : ℂ) * (P.trace⁻¹ • P * A).trace := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← h3, ← mul_assoc,
          mul_inv_cancel₀ h0, one_mul]
      rw [h6, Complex.re_ofReal_mul]
      exact mul_nonneg h5 h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have h2 := h1 _ (Matrix.posSemidef_vecMulVec_self_star x)
  rwa [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h2

/-- Two Hermitian matrices that give the same trace with each density matrix are the same. -/
theorem same_of_densities {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ r, Density r → (r * A).trace.re = (r * B).trace.re) : A = B := by
  have h1 : (A - B).PosSemidef := posSemidef_of_densities (hA.sub hB) fun r hr => by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h r hr, sub_self]
  have h2 : (B - A).PosSemidef := posSemidef_of_densities (hB.sub hA) fun r hr => by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h r hr, sub_self]
  have h3 : (A - B).trace = 0 := by
    refine le_antisymm ?_ h1.trace_nonneg
    have h4 := h2.trace_nonneg
    have h5 : (B - A).trace = -(A - B).trace := by rw [← Matrix.trace_neg, neg_sub]
    rw [h5] at h4
    exact neg_nonneg.mp h4
  exact sub_eq_zero.mp (h1.trace_eq_zero_iff.mp h3)

/-- The ways which density matrices give for a full and finite list are a compact set. -/
theorem quantumWays_compact {Q : Type*} [Fintype Q] {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (hE : FullList E) : IsCompact (quantumWays E) := by
  refine (isCompact_Icc (a := (fun _ _ => 0 : Way Q)) (b := fun _ _ => 1)).of_isClosed_subset
    (quantumWays_closed hE) ?_
  rintro _ ⟨r, hr, rfl⟩
  have h := chances_of_one hE hr
  refine ⟨fun q a => h.not_below q a, fun q a => ?_⟩
  have h1 := h.add_up q
  have h2 := h.not_below q true
  have h3 := h.not_below q false
  change chances E r q a ≤ 1
  cases a <;> linarith

end Matrices

theorem continuous_entry {Q : Type*} (q : Q) (a : Bool) : Continuous fun x : Way Q => x q a :=
  (continuous_apply a).comp (continuous_apply q)

/-! ## A long list, told by a short one -/

section Told

variable {Q P : Type*} [Fintype P] [DecidableEq P] {N : ℕ}

/-- With which weights a question of the long list, or *not asked*, is told by the short list. -/
def weights (c : Q → Option P → ℝ) : Option Q → Option P → ℝ
  | none => Pi.single none 1
  | some q => c q

/-- The matrices of the long list, made of those of the short list with the weights `c`. -/
noncomputable def told (c : Q → Option P → ℝ) (E : P → Matrix (Fin N) (Fin N) ℂ) (q : Q) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (1 + ∑ k, (c q k : ℂ) • yesLessNo E k)

theorem yesLessNo_told (c : Q → Option P → ℝ) (E : P → Matrix (Fin N) (Fin N) ℂ) (i : Option Q) :
    yesLessNo (told c E) i = ∑ k, (weights c i k : ℂ) • yesLessNo E k := by
  cases i with
  | none =>
    simp only [weights]
    rw [Finset.sum_eq_single none (fun k _ hk => by simp [hk]) (by simp)]
    simp [yesLessNo]
  | some q =>
    simp only [weights, yesLessNo, told, smul_smul]
    norm_num

theorem trace_told (c : Q → Option P → ℝ) (E : P → Matrix (Fin N) (Fin N) ℂ)
    (r : Matrix (Fin N) (Fin N) ℂ) (i : Option Q) :
    (r * yesLessNo (told c E) i).trace.re =
      ∑ k, weights c i k * (r * yesLessNo E k).trace.re := by
  rw [yesLessNo_told, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem sheetOf_told (c : Q → Option P → ℝ) (E : P → Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (i j : Option Q) :
    sheetOf (told c E) R i j =
      ∑ k, ∑ l, weights c i k * (weights c j l * sheetOf E R k l) := by
  have h : yesLessNo (told c E) i ⊗ₖ yesLessNo (told c E) j =
      ∑ k, ∑ l, (weights c i k : ℂ) • ((weights c j l : ℂ) • (yesLessNo E k ⊗ₖ yesLessNo E l)) := by
    rw [yesLessNo_told, yesLessNo_told]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [sheetOf]
  rw [h, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

omit [DecidableEq P] in
theorem told_isHermitian (c : Q → Option P → ℝ) {E : P → Matrix (Fin N) (Fin N) ℂ}
    (hE : ∀ q, (E q).IsHermitian) (q : Q) : (told c E q).IsHermitian := by
  have h1 : ∀ k, (yesLessNo E k)ᴴ = yesLessNo E k := by
    intro k
    cases k with
    | none => exact Matrix.conjTranspose_one
    | some q =>
      simp only [yesLessNo, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (hE q).eq]
      norm_num
  rw [Matrix.IsHermitian, told, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, h1]
  norm_num

/-- A rule that holds for all ways of one thing holds for all rows made of them. -/
theorem rows_told {W : World Q} {f : P → Q} {c : Q → Option P → ℝ}
    (hc : ∀ q, ∀ x ∈ W.one, leaning x q = c q none + ∑ i, c q (some i) * leaning x (f i))
    {v : Option Q → ℝ} (hv : v ∈ rows W) (i : Option Q) :
    v i = ∑ k, weights c i k * v (k.map f) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hv
    cases i with
    | none =>
      rw [Finset.sum_eq_single none (fun k _ hk => by simp [weights, hk]) (by simp)]
      simp [weights, row]
    | some q =>
      rw [Fintype.sum_option]
      simp only [weights, Option.map_none, Option.map_some, row, mul_one]
      exact hc q x hx
  | zero => simp
  | add v w _ _ hv hw =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [← hv, ← hw]
  | smul a v _ hv =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- The sheet of two on the long list is told by the sheet on the short one. -/
theorem sheet_told [Nonempty Q] {W : World Q} (h0 : Demand W 0) (h4 : Demand W 4) (h5 : Demand W 5)
    (h6 : Demand W 6) {f : P → Q} {c : Q → Option P → ℝ}
    (hc : ∀ q, ∀ x ∈ W.one, leaning x q = c q none + ∑ i, c q (some i) * leaning x (f i))
    {s : Both Q} (hs : s ∈ W.two) (i j : Option Q) :
    sheet s i j = ∑ k, ∑ l, weights c i k * (weights c j l * sheet s (k.map f) (l.map f)) := by
  have h1 : trade s ∈ W.two := by
    rw [← h6 s hs]
    exact h5 _ (h5 s hs)
  have h2 : ∀ i, (fun j => sheet s i j) ∈ rows W := fun i => by
    have h3 := columns_in_rows h0 h4 h1 i
    rwa [World_.sheet_trade] at h3
  rw [show sheet s i j = _ from rows_told hc (columns_in_rows h0 h4 hs j) i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show sheet s (k.map f) j = _ from rows_told hc (h2 (k.map f)) j, Finset.mul_sum]

end Told

/-- If a world meets all demands but the second and the last, then the world seen through some of
the questions meets all but the last, if these questions tell all of two and no rule binds the
leanings on them. (`seenWorld_demands` in `HalfATradeWorld.lean` says the same with the last
demand.) -/
theorem seen_demands {Q : Type*} {W : World Q} (h : ∀ i, i ≠ 2 → i ≠ 8 → Demand W i) {P : Type*}
    [Fintype P] {f : P → Q} (hinj : Set.InjOn (seenTwo f) W.two) (hne : (leanings W).Nonempty)
    (hno : NoRule ((fun (X : Q → ℝ) i => X (f i)) '' leanings W)) :
    ∀ i, i ≠ 8 → Demand (seenWorld W f) i := by
  have h0 := h 0 (by decide) (by decide)
  have h1 := h 1 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  have hone : ∀ x ∈ W.one, ChancesOfOne (seenOne f x) := fun x hx =>
    ⟨fun q a => (h0.1 x hx).not_below (f q) a, fun q => (h0.1 x hx).add_up (f q)⟩
  intro i hi
  match i with
  | 0 =>
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hone x hx
    · rintro _ ⟨s, hs, rfl⟩
      have h9 := h0.2 s hs
      exact ⟨fun p a q b => h9.not_below (f p) a (f q) b, fun p q => h9.add_up (f p) (f q),
        fun p a q r => h9.one_by_itself (f p) a (f q) (f r),
        fun q b p r => h9.other_by_itself (f q) b (f p) (f r)⟩
  | 1 =>
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c hc hc'
      exact ⟨tossOne c x y, h1.1 x hx y hy c hc hc', rfl⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ c hc hc'
      obtain ⟨h9, h10⟩ := h1.2 s hs t ht c hc hc'
      refine ⟨⟨toss c s t, h9, rfl⟩, ?_⟩
      have h11 : toss c (seenTwo f s) (seenTwo f t) = seenTwo f (toss c s t) := rfl
      rw [h11, step_seen hinj h9, step_seen hinj hs, step_seen hinj ht, h10]
      rfl
  | 2 =>
    have h9 : EachItsOwn ((fun (X : Q → ℝ) i => X (f i)) '' leanings W) := by
      refine own_of_noRule ?_ (hne.image _) hno
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab
      exact ⟨a • X + b • Y, leanings_convex h1 hX hY ha hb hab, rfl⟩
    intro q
    obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, h10, h11⟩ := h9 q
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, fun h12 => h10 ?_, fun p hp => ?_⟩
    · change leaning x (f q) = leaning y (f q)
      have h13 : x (f q) = y (f q) := h12
      simp only [leaning, h13]
    · exact same_of_leaning (hone x hx) (hone y hy) (h11 p hp)
  | 3 =>
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨onTheirOwn x y, h3 x hx y hy, rfl⟩
  | 4 =>
    rintro _ ⟨s, hs, rfl⟩ q b hb
    exact ⟨onceHeard s (f q) b, h4 s hs (f q) b hb, rfl⟩
  | 5 =>
    rintro _ ⟨s, hs, rfl⟩
    rw [step_seen hinj hs]
    exact ⟨W.step s, h5 s hs, rfl⟩
  | 6 =>
    rintro _ ⟨s, hs, rfl⟩
    rw [step_seen hinj hs, step_seen hinj (h5 s hs), h6 s hs]
    rfl
  | 7 =>
    rintro _ ⟨x, hx, rfl⟩
    have h9 : onTheirOwn (seenOne f x) (seenOne f x) = seenTwo f (onTheirOwn x x) := rfl
    rw [h9, step_seen hinj (h3 x hx x hx), h7 x hx]
  | 8 => exact absurd rfl hi

end JustWorld

open Matrix Levels
open World_ hiding answer table
open Worlds hiding table sheet_trade sheet_toss leaning_otherNames
open JustWorld
open scoped ComplexOrder

/-- **The list of questions may be endless, given the joint.** Let the joint (`CoreOfSheets`)
hold. The list of questions may be finite or not, and *each question asks for something of its
own* is not demanded. Let one thing be able to be in more than one way, and let there be finitely
many questions such that two ways of one thing that answer these alike are the same way. Let the
answers of two things come by chance, let tosses of two be ways of two, let the step go along with
these tosses, and let the other five demands be met, without the names of yes and no: each thing
can be in any way whatever the other is; once the other has answered, the one is still a thing; a
step leads from a way in which the two can be to such a way; two steps are the trade; and two that
are alike, each on its own, are left as they are. Then for some `N` from two on each question has
a matrix with `N` rows, neither the matrix of yes nor that of no is below nought, and `N` times
`N` less one different questions are a full list. The ways of one thing, with the rim, are those
which the density matrices give for the whole list. And a step turns the matrix of pairs by half
the trade. -/
theorem quantum_endless_list (core : CoreOfSheets) {Q : Type*} (W : World Q)
    (hvary : ∃ x ∈ W.one, ∃ y ∈ W.one, x ≠ y)
    (hfin : ∃ (n : ℕ) (e : Fin n → Q), ∀ x ∈ W.one, ∀ y ∈ W.one,
      (∀ i, x (e i) = y (e i)) → x = y)
    (h0 : ∀ s ∈ W.two, ChancesOfTwo s)
    (h1 : ∀ s ∈ W.two, ∀ t ∈ W.two, ∀ c, 0 ≤ c → c ≤ 1 →
      toss c s t ∈ W.two ∧ W.step (toss c s t) = toss c (W.step s) (W.step t))
    (h : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → Demand W i) :
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, (∀ q a, (answer E q a).PosSemidef) ∧
      (∃ f : Fin (N ^ 2 - 1) → Q, Function.Injective f ∧ FullList fun i => E (f i)) ∧
      closure W.one = quantumWays E ∧
      ∀ s ∈ W.two, ∃ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian ∧ table E R = s ∧
        table E (halfSwap (Fin N) * R * (halfSwap (Fin N))ᴴ) = W.step s := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hvary
  have : Nonempty Q := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    exact hxy (funext fun q => (hno.false q).elim)
  have h' : ∀ i, i ≠ 2 → i ≠ 8 → Demand W i := by
    obtain ⟨h5, h6⟩ := one_thing_follows W h0
      (fun s hs t ht c hc hc' => (h1 s hs t ht c hc hc').1)
      (h 3 (by decide) (by decide) (by decide) (by decide))
      (h 4 (by decide) (by decide) (by decide) (by decide))
    intro i hi hi8
    by_cases hi0 : i = 0
    · subst hi0
      exact ⟨h5, h0⟩
    · by_cases hi1 : i = 1
      · subst hi1
        exact ⟨h6, h1⟩
      · exact h i hi0 hi1 hi hi8
  have d0 := h' 0 (by decide) (by decide)
  have d4 := h' 4 (by decide) (by decide)
  have d5 := h' 5 (by decide) (by decide)
  have d6 := h' 6 (by decide) (by decide)
  have hne : (leanings W).Nonempty := ⟨_, x, hx, rfl⟩
  obtain ⟨m, e, he⟩ := hfin
  obtain ⟨n, f, hinj, hf, hno⟩ :=
    shortest_list hne ⟨m, e, tellAll_of_apart d0.1 (h' 1 (by decide) (by decide)) he⟩
  have hinj2 := tell_all_of_two d0 d4 d5 d6 hf
  have hW := seen_demands h' hinj2 hne hno
  have : Nonempty (Fin n) := by
    by_contra hno'
    rw [not_nonempty_iff] at hno'
    have h2 := hf (row (leaning x) - row (leaning y))
      (Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
        (Submodule.subset_span ⟨_, ⟨y, hy, rfl⟩, rfl⟩)) (sub_self 1)
      fun i => (hno'.false i).elim
    refine hxy (funext fun q => same_of_leaning (d0.1 x hx) (d0.1 y hy) ?_)
    exact sub_eq_zero.1 (congrFun h2 (some q))
  -- claim F for the world seen through the short list
  obtain ⟨N, hN, hcard, E, hE, hone, T, hT, hR⟩ :=
    what_the_joint_gives core (fun i _ hi => hW i hi)
      (still_after_one_step (hW 3 (by decide)) (hW 4 (by decide)) (hW 5 (by decide)))
  rw [Fintype.card_fin] at hcard
  obtain rfl : n = N ^ 2 - 1 := by omega
  choose c hc using told_by_rule hf
  -- the ways on the whole list, made from the ways on the short one
  let g : Way (Fin (N ^ 2 - 1)) → Way Q := fun y =>
    leansBy fun q => c q none + ∑ i, c q (some i) * leaning y i
  have hg : Continuous g := by
    have h2 : ∀ q, Continuous fun y : Way (Fin (N ^ 2 - 1)) =>
        ∑ i, c q (some i) * leaning y i := by
      refine fun q => continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      exact (continuous_apply i).comp continuous_leaning
    exact continuous_leansBy.comp (continuous_pi fun q => continuous_const.add (h2 q))
  have hgx : ∀ x ∈ W.one, g (seenOne f x) = x := by
    intro x hx
    have h2 : (fun q => c q none + ∑ i, c q (some i) * leaning (seenOne f x) i) = leaning x :=
      funext fun q => (hc q x hx).symm
    change leansBy (fun q => c q none + ∑ i, c q (some i) * leaning (seenOne f x) i) = x
    rw [h2]
    exact leansBy_leaning (d0.1 x hx).add_up
  have hgr : ∀ r, Density r → g (chances E r) = chances (told c E) r := by
    intro r hr
    rw [← leansBy_of_matrix (told c E) hr.trace_one, ← leansBy_of_matrix E hr.trace_one]
    change leansBy (fun q => c q none + ∑ i, c q (some i) * leaning (leansBy _) i) = _
    rw [leaning_leansBy]
    congr 1
    funext q
    rw [trace_told, Fintype.sum_option]
    simp [weights, yesLessNo, hr.trace_one]
  have himage : g '' (seenWorld W f).one = W.one := by
    change g '' (seenOne f '' W.one) = W.one
    rw [Set.image_image]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change g (seenOne f x) ∈ W.one
      rw [hgx x hx]
      exact hx
    · exact fun hz => ⟨z, hz, hgx z hz⟩
  have hclosure : closure W.one = quantumWays (told c E) := by
    have h2 : IsCompact (closure (seenWorld W f).one) := by
      rw [hone]
      exact quantumWays_compact hE
    rw [← himage, ← image_closure_of_isCompact h2 hg.continuousOn, hone]
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, (hgr r hr).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, ⟨r, hr, rfl⟩, hgr r hr⟩
  have hherm : ∀ q, (told c E q).IsHermitian :=
    told_isHermitian c fun q => (hE.not_below q true).isHermitian
  -- neither yes nor no is below nought
  have hpos : ∀ q a, (answer (told c E) q a).PosSemidef := by
    intro q a
    have h2 : (answer (told c E) q a).IsHermitian := by
      cases a
      · exact Matrix.isHermitian_one.sub (hherm q)
      · exact hherm q
    refine posSemidef_of_densities h2 fun r hr => ?_
    have h3 : closure W.one ⊆ {z | 0 ≤ z q a} := by
      refine closure_minimal (fun z hz => (d0.1 z hz).not_below q a) ?_
      exact isClosed_le continuous_const (continuous_entry q a)
    exact h3 (hclosure ▸ ⟨r, hr, rfl⟩ : chances (told c E) r ∈ closure W.one)
  -- on the short list the matrices are the old ones
  have hsame : ∀ i, told c E (f i) = E i := by
    intro i
    refine same_of_densities (hherm _) (hE.not_below i true).isHermitian fun r hr => ?_
    have h3 : closure (seenWorld W f).one ⊆ {y | g y (f i) true = y i true} := by
      refine closure_minimal ?_ (isClosed_eq ((continuous_entry (f i) true).comp hg)
        (continuous_entry i true))
      rintro _ ⟨x, hx, rfl⟩
      change g (seenOne f x) (f i) true = seenOne f x i true
      rw [hgx x hx]
      rfl
    have h4 : g (chances E r) (f i) true = chances E r i true :=
      h3 (hone ▸ ⟨r, hr, rfl⟩ : chances E r ∈ closure (seenWorld W f).one)
    rw [hgr r hr] at h4
    exact h4
  -- the sheet on the short list tells the table on the whole one
  have key : ∀ s ∈ W.two, ∀ R, sheetOf E R = sheet (seenTwo f s) → table (told c E) R = s := by
    intro s hs R hR
    have h2 : sheetOf (told c E) R = sheet s := by
      funext i j
      rw [sheetOf_told, sheet_told d0 d4 d5 d6 hc hs i j]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hR, sheet_seenTwo]
    rw [table_of_sheet, h2, unsheet_sheet (tells_of (h0 s hs))]
  refine ⟨N, hN, told c E, hpos, ⟨f, hinj, ?_⟩, hclosure, fun s hs => ?_⟩
  · simpa only [hsame] using hE
  · obtain ⟨R, hR1, hR2, hR3⟩ := hR (sheet (seenTwo f s))
    refine ⟨R, hR1, key s hs R hR2, key _ (d5 s hs) _ ?_⟩
    rw [hR3, hT _ ⟨s, hs, rfl⟩, step_seen hinj2 hs]

end HalfATrade
