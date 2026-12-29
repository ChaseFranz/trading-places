import TradingPlaces.Proof.ThingsEverySizeGroups

/-!
# Any number of things: some of a group, the others not asked (part 3, beside claim M)

**What is proved here.**

* `EverySize.some_of_a_group`: if some of a group of quantum things are asked and the others not,
  what is told is told by a density matrix for those that are asked, and each such density matrix
  comes up.
* `EverySize.fullList_listOfMany`: the questions to a group of any number of quantum things are a
  full list, if those to one thing are.
* `EverySize.all_other_answers`: the chances that each one who is asked says yes, for each choice
  of who is asked, tell the chance of each combination of answers, by sums and differences.

**The way, in plain words.** The rows of the matrices for the group fall into a row for the things
that are asked and a row for the others. What is left for the first is a partial trace. The other
way round, put any density matrix for the others beside. And the questions to some of the things
are questions to a group of two, four, eight and so on that is big enough, so they lie between
nought and one and none is made of the others; and there are just as many as are needed.
-/

namespace HalfATrade
namespace EverySize

open Matrix Levels
open scoped Kronecker ComplexOrder

/-! ## Some of a group -/

section Rest

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- What is left for the one part of a group if the other part is not asked. -/
def restOf (R : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∑ k, R (i, k) (j, k)

omit [DecidableEq a] in
theorem trace_restOf (R : Matrix (a × b) (a × b) ℂ) (A : Matrix a a ℂ) :
    (restOf R * A).trace = (R * (A ⊗ₖ (1 : Matrix b b ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, restOf,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [DecidableEq a] [DecidableEq b] in
theorem density_restOf {R : Matrix (a × b) (a × b) ℂ} (hR : Density R) : Density (restOf R) := by
  refine ⟨?_, ?_⟩
  · have h : restOf R = ∑ k, R.submatrix (fun i => (i, k)) fun i => (i, k) := by
      ext i j
      rw [Matrix.sum_apply]
      rfl
    rw [h]
    exact Matrix.posSemidef_sum _ fun k _ => hR.not_below.submatrix _
  · rw [← hR.trace_one, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
    rfl

omit [DecidableEq a] [DecidableEq b] in
theorem density_kron {r : Matrix a a ℂ} {s : Matrix b b ℂ} (hr : Density r) (hs : Density s) :
    Density (r ⊗ₖ s) :=
  ⟨hr.not_below.kronecker hs.not_below, by
    rw [Matrix.trace_kronecker, hr.trace_one, hs.trace_one, one_mul]⟩

theorem density_single (i : a) : Density (Matrix.single i i (1 : ℂ)) := by
  refine ⟨?_, by simp⟩
  have h := Matrix.posSemidef_vecMulVec_self_star (Pi.single i 1 : a → ℂ)
  rwa [← Pi.single_star, star_one, ← Matrix.single_eq_single_vecMulVec_single] at h

end Rest

section Some

variable {Q n : Type*} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [DecidableEq n]

omit [DecidableEq ι] in
theorem prod_one (z z' : ι → n) :
    ∏ p, (1 : Matrix n n ℂ) (z p) (z' p) = (1 : Matrix (ι → n) (ι → n) ℂ) z z' := by
  simp only [Matrix.one_apply, funext_iff]
  rw [Fintype.prod_ite_zero]
  simp

omit [DecidableEq ι] in
/-- The rows of the matrices for a group fall into those for the things that are asked and those
for the others. -/
theorem exists_split {f : ι → κ} (hf : Function.Injective f) :
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (g : (ι → n) × (κ' → n) ≃ (κ → n)),
      ∀ (E : Q → Matrix n n ℂ) (o : ι → Option Q),
        (sideBySide E (Function.extend f o fun _ => none)).submatrix g g =
          sideBySide E o ⊗ₖ (1 : Matrix (κ' → n) (κ' → n) ℂ) := by
  classical
  let s : ι ⊕ ↥(Set.range f)ᶜ ≃ κ :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  let g : (ι → n) × (↥(Set.range f)ᶜ → n) ≃ (κ → n) :=
    (Equiv.sumArrowEquivProdArrow ι ↥(Set.range f)ᶜ n).symm.trans (s.arrowCongr (Equiv.refl n))
  refine ⟨↥(Set.range f)ᶜ, inferInstance, inferInstance, g, fun E o => ?_⟩
  have hl : ∀ x z i, g (x, z) (s (.inl i)) = x i := by
    intro x z i
    change Sum.elim x z (s.symm (s (.inl i))) = x i
    rw [s.symm_apply_apply]
    rfl
  have hr : ∀ x z p, g (x, z) (s (.inr p)) = z p := by
    intro x z p
    change Sum.elim x z (s.symm (s (.inr p))) = z p
    rw [s.symm_apply_apply]
    rfl
  have sl : ∀ i, s (.inl i) = f i := fun i => rfl
  have sr : ∀ p, s (.inr p) = p.1 := fun p => rfl
  ext ⟨x, z⟩ ⟨x', z'⟩
  change ∏ p, withOne E (Function.extend f o (fun _ => none) p) (g (x, z) p) (g (x', z') p) =
    (∏ i, withOne E (o i) (x i) (x' i)) * (1 : Matrix _ _ ℂ) z z'
  rw [← s.prod_comp, Fintype.prod_sum_type, ← prod_one]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hl, hl, sl, hf.extend_apply]
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [hr, hr, sr, Function.extend_apply' _ _ _ p.2]
    rfl

/-- Take a group of quantum things with at least one level, and some of them, at different places.
What a density matrix for the group tells of these if the others are not asked is told by a density
matrix for these alone, and each density matrix for these alone comes up in this way. -/
theorem some_of_a_group [Fintype n] [Nonempty n] {f : ι → κ} (hf : Function.Injective f)
    (E : Q → Matrix n n ℂ) :
    (∀ R : Matrix (κ → n) (κ → n) ℂ, Density R → ∃ r : Matrix (ι → n) (ι → n) ℂ, Density r ∧
      ∀ o, chances (sideBySide E) r o =
        chances (sideBySide E) R (Function.extend f o fun _ => none)) ∧
    ∀ r : Matrix (ι → n) (ι → n) ℂ, Density r → ∃ R : Matrix (κ → n) (κ → n) ℂ, Density R ∧
      ∀ o, chances (sideBySide E) r o =
        chances (sideBySide E) R (Function.extend f o fun _ => none) := by
  obtain ⟨κ', _, _, g, hg⟩ := exists_split (n := n) hf
  -- the chances are told by the trace and by the traces with the matrices for the group
  have key : ∀ (r : Matrix (ι → n) (ι → n) ℂ) (R : Matrix (κ → n) (κ → n) ℂ), Density r →
      Density R → (∀ A, (r * A).trace =
        (R.submatrix g g * (A ⊗ₖ (1 : Matrix (κ' → n) (κ' → n) ℂ))).trace) →
      ∀ o, chances (sideBySide E) r o =
        chances (sideBySide E) R (Function.extend f o fun _ => none) := by
    intro r R hr hR h o
    have h1 : (r * sideBySide E o).trace =
        (R * sideBySide E (Function.extend f o fun _ => none)).trace := by
      rw [h, ← hg, trace_submatrix]
    funext a
    cases a
    · change (r * (1 - sideBySide E o)).trace.re =
        (R * (1 - sideBySide E (Function.extend f o fun _ => none))).trace.re
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, h1, Matrix.mul_one,
        Matrix.mul_one, hr.trace_one, hR.trace_one]
    · exact congrArg Complex.re h1
  constructor
  · intro R hR
    have hr := density_restOf (density_submatrix g hR)
    exact ⟨_, hr, key _ R hr hR fun A => trace_restOf _ A⟩
  · intro r hr
    obtain ⟨i⟩ := ‹Nonempty n›
    have hR := density_submatrix g.symm (density_kron hr (density_single fun _ : κ' => i))
    refine ⟨_, hR, key r _ hr hR fun A => ?_⟩
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_one,
      (density_single fun _ : κ' => i).trace_one, mul_one]

end Some

/-! ## The questions to a group are a full list -/

section Full

variable {Q ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

omit [DecidableEq ι] in
theorem sideBySide_none {Q n : Type*} [DecidableEq n] (E : Q → Matrix n n ℂ) :
    sideBySide E (fun _ : ι => none) = 1 := by
  ext x y
  exact prod_one x y

/-- There are places enough for any number of things. -/
theorem exists_places (ι : Type) [Fintype ι] :
    ∃ (k : ℕ) (f : ι → Places k), Function.Injective f := by
  have h : Fintype.card ι ≤ Fintype.card (Places (Fintype.card ι)) := by
    rw [card_places]
    exact Nat.lt_two_pow_self.le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨_, f, f.injective⟩

/-- **The questions to a group of any number of things are a full list**, if the questions to one
thing are a full list. -/
theorem fullList_listOfMany [Fintype Q] (hE : FullList E) : FullList (listOfMany (ι := ι) E) := by
  have hN := hE.nonempty
  obtain ⟨k, f, hf⟩ := exists_places ι
  obtain ⟨κ', _, _, g, hg⟩ := exists_split (Q := Q) (n := Fin N) hf
  have hF := fullList_listFor hE k
  let e : (ι → Fin N) × (κ' → Fin N) ≃ RowsFor N k := g.trans (levels N k).symm
  let w : (ι → Option Q) → Option (QuestionsFor Q k) :=
    fun o => wholeQuestion k (Function.extend f o fun _ => none)
  -- each question to some is a question to the whole group
  have whole : ∀ o : ι → Option Q, sideBySide E o ⊗ₖ (1 : Matrix (κ' → Fin N) (κ' → Fin N) ℂ) =
      (withOne (listFor E k) (w o)).submatrix e e := by
    intro o
    rw [whole_matrix, Matrix.submatrix_submatrix, ← hg]
    congr 1 <;> (funext x; exact ((levels N k).apply_symm_apply (g x)).symm)
  -- so it lies between nought and one
  have pos : ∀ o : ι → Option Q, (sideBySide E o).PosSemidef ∧
      (1 - sideBySide E o).PosSemidef := by
    intro o
    have h1 : (withOne (listFor E k) (w o)).PosSemidef ∧
        (1 - withOne (listFor E k) (w o)).PosSemidef := by
      rcases w o with _ | q
      · refine ⟨.one, ?_⟩
        change (1 - 1 : Matrix (RowsFor N k) (RowsFor N k) ℂ).PosSemidef
        rw [sub_self]
        exact .zero
      · exact ⟨hF.not_below q true, hF.not_below q false⟩
    obtain ⟨i⟩ := hN
    let c : (ι → Fin N) → RowsFor N k := fun x => e (x, fun _ => i)
    have hc : Function.Injective c := fun x y h => congrArg Prod.fst (e.injective h)
    have h2 : sideBySide E o = (withOne (listFor E k) (w o)).submatrix c c := by
      ext x y
      have h3 := congrFun (congrFun (whole o) (x, fun _ => i)) (y, fun _ => i)
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one] at h3
      exact h3
    have h4 : 1 - sideBySide E o = (1 - withOne (listFor E k) (w o)).submatrix c c := by
      rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, ← h2, Matrix.submatrix_one c hc]
    exact ⟨h2 ▸ h1.1.submatrix c, h4 ▸ h1.2.submatrix c⟩
  -- and none is made of the others
  have ind : LinearIndependent ℂ
      (sideBySide E : (ι → Option Q) → Matrix (ι → Fin N) (ι → Fin N) ℂ) := by
    let T : Matrix (ι → Fin N) (ι → Fin N) ℂ →ₗ[ℂ] Matrix (RowsFor N k) (RowsFor N k) ℂ :=
      { toFun := fun A => (A ⊗ₖ (1 : Matrix (κ' → Fin N) (κ' → Fin N) ℂ)).submatrix e.symm e.symm
        map_add' := fun A B => by
          ext i j
          simp [add_mul]
        map_smul' := fun c A => by
          ext i j
          simp [mul_assoc] }
    have hT : T ∘ sideBySide E = withOne (listFor E k) ∘ w := by
      funext o
      change (sideBySide E o ⊗ₖ (1 : Matrix (κ' → Fin N) (κ' → Fin N) ℂ)).submatrix
        e.symm e.symm = _
      rw [whole, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
      rfl
    refine LinearIndependent.of_comp T ?_
    rw [hT]
    exact hF.apart.comp w ((wholeQuestion_injective k).comp (Function.extend_injective hf _))
  -- nobody asked stands for the matrix one
  let φ : Option (OfMany ι Q) → ι → Option Q := fun u => u.elim (fun _ => none) Subtype.val
  have hφ : withOne (listOfMany E) = sideBySide E ∘ φ := by
    funext u
    rcases u with _ | o
    · exact (sideBySide_none E).symm
    · rfl
  have hinj : Function.Injective φ := by
    rintro (_ | o) (_ | o') h
    · rfl
    · obtain ⟨i, hi⟩ := o'.2
      exact absurd (congrFun h i).symm hi
    · obtain ⟨i, hi⟩ := o.2
      exact absurd (congrFun h i) hi
    · exact congrArg some (Subtype.ext h)
  have hsurj : Function.Surjective φ := by
    intro o
    by_cases h : ∃ i, o i ≠ none
    · exact ⟨some ⟨o, h⟩, rfl⟩
    · push Not at h
      exact ⟨none, funext fun i => (h i).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro o (_ | _)
    · exact (pos o.1).2
    · exact (pos o.1).1
  · rw [hφ]
    exact ind.comp φ hinj
  · rw [hφ, hsurj.range_comp]
    refine (ind.span_eq_top_of_card_eq_finrank' ?_).ge
    have h := hE.card_add_one
    rw [Module.finrank_matrix]
    simp only [Fintype.card_fun, Fintype.card_option, Module.finrank_self, mul_one, h,
      Fintype.card_fin]
    ring

end Full

/-! ## All other answers -/

section Combination

variable {Q n ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq n]

/-- The matrix of one combination of answers: the thing at the place `i` is asked `q i` and says
`a i`, for all places at once. -/
def combination (E : Q → Matrix n n ℂ) (q : ι → Q) (a : ι → Bool) : Matrix (ι → n) (ι → n) ℂ :=
  Matrix.of fun x y => ∏ i, answer E (q i) (a i) (x i) (y i)

/-- Those that say yes, and some more, are asked, and the others are not. -/
def askedAt (q : ι → Q) (a : ι → Bool) (t : Finset ι) : ι → Option Q :=
  fun i => if a i = true ∨ i ∈ t then some (q i) else none

theorem combination_eq (E : Q → Matrix n n ℂ) (q : ι → Q) (a : ι → Bool) :
    combination E q a = ∑ t ∈ (Finset.univ.filter fun i => ¬a i = true).powerset,
      (-1 : ℂ) ^ t.card • sideBySide E (askedAt q a t) := by
  ext x y
  rw [Matrix.sum_apply]
  change ∏ i, answer E (q i) (a i) (x i) (y i) = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i = true)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => ¬a i = true), answer E (q i) (a i) (x i) (y i) =
      ∏ i ∈ Finset.univ.filter (fun i => ¬a i = true),
        ((1 : Matrix n n ℂ) (x i) (y i) - E (q i) (x i) (y i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have h2 : a i = false := by simpa using hi
    rw [h2]
    rfl
  rw [h1, Finset.prod_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hts := Finset.mem_powerset.mp ht
  change _ = (-1 : ℂ) ^ t.card * ∏ i, withOne E (askedAt q a t i) (x i) (y i)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i = true)
    (fun i => withOne E (askedAt q a t i) (x i) (y i)), ← Finset.prod_sdiff hts]
  have h3 : ∏ i ∈ Finset.univ.filter (fun i => a i = true),
      withOne E (askedAt q a t i) (x i) (y i) =
      ∏ i ∈ Finset.univ.filter (fun i => a i = true), answer E (q i) (a i) (x i) (y i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have h2 : a i = true := by simpa using hi
    simp only [askedAt, h2, true_or, ite_true]
    rfl
  have h4 : ∏ i ∈ t, withOne E (askedAt q a t i) (x i) (y i) = ∏ i ∈ t, E (q i) (x i) (y i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [askedAt, hi, or_true, ite_true]
    rfl
  have h5 : ∏ i ∈ Finset.univ.filter (fun i => ¬a i = true) \ t,
      withOne E (askedAt q a t i) (x i) (y i) =
        ∏ i ∈ Finset.univ.filter (fun i => ¬a i = true) \ t, (1 : Matrix n n ℂ) (x i) (y i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at hi
    have h6 : ¬(a i = true ∨ i ∈ t) := by
      rintro (h | h)
      · exact hi.1.2 h
      · exact hi.2 h
    simp only [askedAt, h6, ite_false]
    rfl
  rw [h3, h4, h5]
  ring

/-- **All other answers follow by sums and differences.** For a group of any number of quantum
things the chance of each combination of answers is a sum of chances that each one who is asked
says yes, some of them taken away: run through all choices `t` of things among those that say no,
let those that say yes and those in `t` be asked, and count the chance that all of these say yes
with a plus if `t` has an even number of things, and with a minus if not. -/
theorem all_other_answers [Fintype n] (E : Q → Matrix n n ℂ) (R : Matrix (ι → n) (ι → n) ℂ)
    (q : ι → Q) (a : ι → Bool) : (R * combination E q a).trace.re =
      ∑ t ∈ (Finset.univ.filter fun i => ¬a i = true).powerset,
        (-1) ^ t.card * chances (sideBySide E) R (askedAt q a t) true := by
  rw [combination_eq, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h : ((-1 : ℂ) ^ t.card) = (((-1 : ℝ) ^ t.card : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.re_ofReal_mul]
  rfl

end Combination

end EverySize
end HalfATrade
