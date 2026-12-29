import TradingPlaces.Proof.FourDemandsSeveralMixed
import TradingPlaces.Proof.FourDemandsSeveralPairs

/-!
# Four demands: the step of a whole is its own (part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

By claim W wholes of several things have a step *of their own*. Is it perhaps made of steps of the
single things?

What is proved here, in plain words:

* `step_of_pairs_is_its_own`: no, not for wholes of two things. Whatever row of steps of two of the
  four single things one takes, there is a way of the four that can come about, of which these steps
  make something else than a step of the two pairs does. (This speaks of the four things among
  themselves. With the help of further things it may be otherwise.) **Nothing is taken as given
  here.**
* `Several.rows_enough`: the density matrices whose tables come about for `n` things make up all
  matrices by sums and multiples.

The way: what comes about makes up everything by sums and multiples. So if a row of steps did the
same as a step of the two pairs to all that comes about, it would do so to all matrices, and then
the two matrices would be the same, for both leave the row alone in which all are in the first
level. But by `Pairs.no_product` they are not.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several Pairs
open scoped ComplexOrder

namespace Several

/-! ## What comes about makes up all matrices -/

section Enough

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {K : KindOfThing Q}

theorem product_update_smul (B : Fin n → Matrix (Fin N) (Fin N) ℂ) (i : Fin n) (c : ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : product (Function.update B i (c • A)) =
      c • product (Function.update B i A) := by
  have h : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (k l : Fin n → Fin N),
      product (Function.update B i X) k l =
        X (k i) (l i) * ∏ m ∈ Finset.univ.erase i, B m (k m) (l m) := by
    intro X k l
    rw [product_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  ext k l
  rw [Matrix.smul_apply, h, h, Matrix.smul_apply, smul_mul_assoc]

/-- If some matrices make up all matrices for one thing by sums and multiples, then a set that holds
all products of these for `n` things makes up all matrices for `n` things. -/
theorem products_make_all {S : Set (Matrix (Fin N) (Fin N) ℂ)} (hS : Submodule.span ℂ S = ⊤)
    {W : Set (Mat N n)} (h : ∀ r : Fin n → Matrix (Fin N) (Fin N) ℂ, (∀ i, r i ∈ S) →
      product r ∈ W) : Submodule.span ℂ W = ⊤ := by
  have key : ∀ t : Finset (Fin n), ∀ r : Fin n → Matrix (Fin N) (Fin N) ℂ,
      (∀ i, i ∉ t → r i ∈ S) → product r ∈ Submodule.span ℂ W := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun r hr => Submodule.subset_span (h r fun i => hr i (Finset.notMem_empty i))
    | insert j t _ ih =>
      intro r hr
      suffices h1 : ∀ g ∈ Submodule.span ℂ S,
          product (Function.update r j g) ∈ Submodule.span ℂ W by
        have h2 := h1 (r j) (hS ▸ Submodule.mem_top)
        rwa [Function.update_eq_self] at h2
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        refine ih _ fun i hi => ?_
        rcases eq_or_ne i j with rfl | hij
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hij]
          exact hr i (by simp [hij, hi])
      | zero =>
        have h1 := product_update_smul r j 0 0
        rw [zero_smul, zero_smul] at h1
        rw [h1]
        exact Submodule.zero_mem _
      | add g g' _ _ hg hg' =>
        rw [product_update_add]
        exact Submodule.add_mem _ hg hg'
      | smul c g _ hg =>
        rw [product_update_smul]
        exact Submodule.smul_mem _ _ hg
  rw [eq_top_iff]
  intro R _
  rw [Matrix.matrix_eq_sum_single R]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  have h1 : Matrix.single k l (R k l) =
      R k l • product fun i => Matrix.single (k i) (l i) (1 : ℂ) := by
    ext k' l'
    rw [Matrix.smul_apply, product_apply]
    simp only [Matrix.single_apply]
    rw [Fintype.prod_ite_zero]
    by_cases h2 : k = k' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := h2
      simp
    · rw [ite_eq_right h2, ite_eq_right, smul_zero]
      exact fun h3 => h2 ⟨funext fun i => (h3 i).1, funext fun i => (h3 i).2⟩
  rw [h1]
  exact Submodule.smul_mem _ _ (key Finset.univ _ fun i hi => absurd (Finset.mem_univ i) hi)

/-- **The ways of one thing make up all matrices.** The list is full and finite, one question at
least, the things are quantum things, half traded, and each question asks for something of its own.
-/
theorem ways_enough [Fintype Q] [Nonempty Q] (hE : FullList E) (hK : HalfTradedAs E K)
    (h1 : Asks K 1) :
    Submodule.span ℂ {r : Matrix (Fin N) (Fin N) ℂ | Density r ∧ chances E r ∈ K.ways} = ⊤ := by
  have hc : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1 := by
    intro x hx q
    obtain ⟨r, hr, rfl⟩ := hK.1 hx
    exact (chances_of_one hE hr).add_up q
  -- each list of real numbers is told by a matrix that they make up
  have key : ∀ v ∈ Submodule.span ℝ (yesOrOne '' K.ways), ∃ r ∈ Submodule.span ℂ
      {r : Matrix (Fin N) (Fin N) ℂ | Density r ∧ chances E r ∈ K.ways},
        ∀ o, (r * withOne E o).trace = (v o : ℂ) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨r, hr, rfl⟩ := hK.1 hx
      refine ⟨r, Submodule.subset_span ⟨hr, hx⟩, ?_⟩
      rintro (_ | q)
      · change (r * 1).trace = ((1 : ℝ) : ℂ)
        rw [Matrix.mul_one, hr.trace_one, Complex.ofReal_one]
      · exact (ofReal_trace_mul hr.not_below.isHermitian (hE.not_below q true).isHermitian).symm
    | zero => exact ⟨0, Submodule.zero_mem _, fun o => by simp⟩
    | add v v' _ _ h h' =>
      obtain ⟨r, hr, h2⟩ := h
      obtain ⟨r', hr', h2'⟩ := h'
      refine ⟨r + r', Submodule.add_mem _ hr hr', fun o => ?_⟩
      rw [Matrix.add_mul, Matrix.trace_add, h2, h2', Pi.add_apply, Complex.ofReal_add]
    | smul c v _ h =>
      obtain ⟨r, hr, h2⟩ := h
      refine ⟨(c : ℂ) • r, Submodule.smul_mem _ _ hr, fun o => ?_⟩
      rw [Matrix.smul_mul, Matrix.trace_smul, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_mul]
  rw [eq_top_iff]
  intro Z _
  obtain ⟨r, hr, h2⟩ := key (fun o => (Z * withOne E o).trace.re)
    (lists_enough hc h1 ▸ Submodule.mem_top)
  obtain ⟨s, hs, h3⟩ := key (fun o => (Z * withOne E o).trace.im)
    (lists_enough hc h1 ▸ Submodule.mem_top)
  have h4 : Z = r + Complex.I • s := by
    refine list_tells hE fun o => ?_
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, h2, h3, smul_eq_mul,
      mul_comm]
    exact (Complex.re_add_im _).symm
  rw [h4]
  exact Submodule.add_mem _ hr (Submodule.smul_mem _ _ hs)

/-- **What comes about makes up all matrices.** The list is full and finite, one question at least,
the things are quantum things, half traded, and each question asks for something of its own. Then
the density matrices whose tables come about for `n` things make up all matrices for `n` things by
sums and multiples. -/
theorem rows_enough [Fintype Q] [Nonempty Q] (hE : FullList E) (hK : HalfTradedAs E K)
    (h1 : Asks K 1) (n : ℕ) :
    Submodule.span ℂ {R : Mat N n | Density R ∧ ComesAbout K n (tableOfRow E R)} = ⊤ := by
  refine products_make_all (ways_enough hE hK h1) fun r hr => ⟨⟨?_, ?_⟩, ?_⟩
  · exact product_posSemidef fun i => (hr i).1.not_below
  · rw [trace_product]
    exact Finset.prod_eq_one fun i _ => (hr i).1.trace_one
  · rw [← allApart_table hE fun i => (hr i).1.not_below.isHermitian]
    exact .apart _ fun i => (hr i).2

end Enough

end Several

/-! ## A row of steps of single things, and a step of two pairs -/

section Steps

variable {Q : Type*} {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- Steps of two of the things, one after the other, those at the end of the list first. -/
def stepsInRow (K : KindOfThing Q) (l : List (Fin n × Fin n)) (w : Row Q n) : Row Q n :=
  l.foldr (fun p v => stepAmong K.step p.1 p.2 v) w

/-- A row of steps of two of four things turns the matrix by the product of the half trades. -/
theorem stepsInRow_table (hE : FullList E) {K : KindOfThing Q} (hK : HalfTradedAs E K)
    (l : List (Fin 4 × Fin 4)) (hl : ∀ p ∈ l, p.1 ≠ p.2) {R : Mat N 4} (hR : R.IsHermitian) :
    (inRow N l * R * (inRow N l)ᴴ).IsHermitian ∧
      stepsInRow K l (tableOfRow E R) = tableOfRow E (inRow N l * R * (inRow N l)ᴴ) := by
  induction l with
  | nil =>
    have h : inRow N [] = 1 := rfl
    rw [h, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨hR, rfl⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have h3 : inRow N (p :: l) = halfAt p.1 p.2 * inRow N l := by
      rw [inRow, List.map_cons, List.prod_cons, inRow]
    have h4 : inRow N (p :: l) * R * (inRow N (p :: l))ᴴ =
        halfAt p.1 p.2 * (inRow N l * R * (inRow N l)ᴴ) * (halfAt p.1 p.2)ᴴ := by
      rw [h3, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h4]
    refine ⟨halfAt_turn_isHermitian _ _ h1, ?_⟩
    change stepAmong K.step p.1 p.2 (stepsInRow K l (tableOfRow E R)) = _
    rw [h2, stepAmong_table hE hK h1 (hl p List.mem_cons_self)]

/-- Half the trade of the first two of four things with the last two is half the trade of the two
wholes, the rows read as rows for wholes. -/
theorem halfOfPairs_wholes (N : ℕ) :
    (halfOfPairs N).submatrix (wholesRows N 2 2).symm (wholesRows N 2 2).symm =
      (halfAt 0 1 : Mat (N ^ 2) 2) := by
  have h1 : ((swapAt 0 2 * swapAt 1 3 : Mat N 4)).submatrix (wholesRows N 2 2).symm
      (wholesRows N 2 2).symm = (swapAt 0 1 : Mat (N ^ 2) 2) := by
    ext k l
    obtain ⟨k, rfl⟩ := (wholesRows N 2 2).surjective k
    obtain ⟨l, rfl⟩ := (wholesRows N 2 2).surjective l
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, swapAt_mul]
    simp only [swapAt, Matrix.of_apply]
    have h2 : ((fun m => k (Equiv.swap (0 : Fin 4) 2 m)) =
          fun m => l (Equiv.swap (1 : Fin 4) 3 m)) ↔
        wholesRows N 2 2 k = fun m => wholesRows N 2 2 l (Equiv.swap 0 1 m) := by
      have h3 : (wholesRows N 2 2 k = fun m => wholesRows N 2 2 l (Equiv.swap 0 1 m)) ↔
          ∀ j : Fin 2, ∀ i : Fin 2, k (finProdFinEquiv (j, i)) =
            l (finProdFinEquiv (Equiv.swap 0 1 j, i)) := by
        constructor
        · intro h j i
          have h4 := congrFun (congrArg (rowsOf N 2) (congrFun h j)) i
          rwa [wholesRows_apply, wholesRows_apply] at h4
        · intro h
          refine funext fun j => (rowsOf N 2).injective ?_
          rw [wholesRows_apply, wholesRows_apply]
          exact funext (h j)
      rw [h3, funext_iff]
      constructor
      · intro h j i
        have a0 := h 0
        have a1 := h 1
        have a2 := h 2
        have a3 := h 3
        fin_cases j <;> fin_cases i
        · exact a2
        · exact a1
        · exact a0
        · exact a3
      · intro h m
        have a0 := h 0 0
        have a1 := h 0 1
        have a2 := h 1 0
        have a3 := h 1 1
        fin_cases m
        · exact a2
        · exact a1
        · exact a0
        · exact a3
    simp only [h2]
  rw [halfOfPairs, halfAt, ← h1]
  ext k l
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq]

end Steps

/-! ## The step of two pairs is not made of steps of single things -/

/-- Two matrices for four things that leave alone the row in which all are in the first level, and
that turn each matrix in the same way, are the same. -/
theorem same_of_same_turn {N : ℕ} {U G : Mat N 4} {z : Fin 4 → Fin N} (hU : U z z = 1)
    (hG : G z z = 1) (h : ∀ R, U * R * Uᴴ = G * R * Gᴴ) : U = G := by
  ext p k
  have h1 := congrFun (congrFun (h (Matrix.single k z 1)) p) z
  rw [turn_single, turn_single, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply] at h1
  change U p k * star (U z z) = G p k * star (G z z) at h1
  rwa [hU, hG, star_one, mul_one, mul_one] at h1

/-- A row of half trades leaves alone the row in which all are in the same level. -/
theorem inRow_same {N : ℕ} (l : List (Fin 4 × Fin 4)) (e : Fin N) :
    (inRow N l) (fun _ => e) (fun _ => e) = 1 := by
  have h : ∀ l : List (Fin 4 × Fin 4), ∀ q : Fin 4 → Fin N,
      (inRow N l) (fun _ => e) q = (1 : Mat N 4) (fun _ => e) q := by
    intro l
    induction l with
    | nil => exact fun q => rfl
    | cons p l ih =>
      intro q
      rw [inRow, List.map_cons, List.prod_cons, halfAt, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        swapAt_mul]
      change _ • inRow N l (fun _ => e) q + _ • inRow N l (fun _ => e) q = _
      rw [ih, smul_eq_mul, smul_eq_mul]
      ring
  rw [h, Matrix.one_apply_eq]

theorem halfOfPairs_same {N : ℕ} (e : Fin N) :
    (halfOfPairs N) (fun _ => e) (fun _ => e) = 1 := by
  rw [halfOfPairs, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, swapAt_mul,
    Matrix.one_apply_eq]
  have h : (swapAt 1 3 : Mat N 4) (fun _ => e) (fun _ => e) = 1 := by
    simp [swapAt]
  rw [h, smul_eq_mul, smul_eq_mul]
  ring

section Pairs

variable {Q : Type} [Fintype Q] [Nonempty Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

omit [Fintype Q] in
/-- What the four single things of two wholes of two tell of the wholes, for quantum things. -/
theorem read_pairs (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Mat N 4) :
    readWholes 2 2 (tableOfRow E R) = tableOfRow (severalList E 2)
      (R.submatrix (wholesRows N 2 2).symm (wholesRows N 2 2).symm) :=
  readWholes_table (m := 2) (n := 2) E R

/-- Nothing is lost by this reading. -/
theorem read_pairs_tells (hE : FullList E) {R S : Mat N 4} (hR : R.IsHermitian)
    (hS : S.IsHermitian)
    (h : readWholes 2 2 (tableOfRow E R) = readWholes 2 2 (tableOfRow E S)) : R = S :=
  readWholes_tells (m := 2) (n := 1) hE hR hS h

/-- A step of two wholes of two things turns the matrix of the four single things by half the trade
of the two pairs. -/
theorem step_of_wholes_table (hE : FullList E) {K' : KindOfThing (OfSeveral Q 2)}
    (hK' : HalfTradedAs (severalList E 2) K') {R : Mat N 4} (hR : R.IsHermitian) :
    stepAmong K'.step 0 1 (readWholes 2 2 (tableOfRow E R)) =
      readWholes 2 2 (tableOfRow E (halfOfPairs N * R * (halfOfPairs N)ᴴ)) := by
  have a4 : (R.submatrix (wholesRows N 2 2).symm (wholesRows N 2 2).symm).IsHermitian :=
    hR.submatrix _
  have a5 : (halfOfPairs N * R * (halfOfPairs N)ᴴ).submatrix (wholesRows N 2 2).symm
      (wholesRows N 2 2).symm = halfAt 0 1 *
        R.submatrix (wholesRows N 2 2).symm (wholesRows N 2 2).symm * (halfAt 0 1)ᴴ := by
    rw [← halfOfPairs_wholes, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
  rw [read_pairs, read_pairs, a5]
  exact stepAmong_table (fullList_severalList hE 2) hK' a4 (by decide)

/-- `R` turned by `U`, as a rule that goes along with sums and multiples. -/
noncomputable def turnBy (U : Mat N 4) : Mat N 4 →ₗ[ℂ] Mat N 4 where
  toFun R := U * R * Uᴴ
  map_add' R S := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c R := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- If a row of steps of single things tells the same of the two wholes as a step of the wholes, for
all that can come about, then the two matrices turn each matrix in the same way. -/
theorem same_turn (hE : FullList E) {K : KindOfThing Q} (h1 : Asks K 1) (hK : HalfTradedAs E K)
    {K' : KindOfThing (OfSeveral Q 2)} (hK' : HalfTradedAs (severalList E 2) K')
    {l : List (Fin 4 × Fin 4)} (hl : ∀ p ∈ l, p.1 ≠ p.2)
    (h : ∀ w : Row Q 4, ComesAbout K 4 w →
      readWholes 2 2 (stepsInRow K l w) = stepAmong K'.step 0 1 (readWholes 2 2 w)) (R : Mat N 4) :
    inRow N l * R * (inRow N l)ᴴ = halfOfPairs N * R * (halfOfPairs N)ᴴ := by
  have h2 : turnBy (inRow N l) = turnBy (halfOfPairs N) := by
    refine LinearMap.ext_on (rows_enough hE hK h1 4) fun R hR => ?_
    have hR1 : R.IsHermitian := hR.1.not_below.isHermitian
    obtain ⟨a1, a2⟩ := stepsInRow_table hE hK l hl hR1
    have a3 := h _ hR.2
    rw [a2, step_of_wholes_table hE hK' hR1] at a3
    exact read_pairs_tells hE a1 (isHermitian_mul_mul_conjTranspose _ hR1) a3
  exact LinearMap.congr_fun h2 R

end Pairs

/-- No row of half trades turns each matrix as half the trade of the two pairs does. There are two
levels at least. -/
theorem no_same_turn {N : ℕ} (hN : 2 ≤ N) (l : List (Fin 4 × Fin 4))
    (hl : ∀ p ∈ l, p.1 ≠ p.2) (key : ∀ R : Mat N 4, inRow N l * R * (inRow N l)ᴴ =
      halfOfPairs N * R * (halfOfPairs N)ᴴ) : False := by
  have hz : 0 < N := by omega
  have h1 := inRow_same l (⟨0, hz⟩ : Fin N)
  have h2 := halfOfPairs_same (⟨0, hz⟩ : Fin N)
  exact Pairs.no_product hN l hl (same_of_same_turn h1 h2 key)

/-- If there is a question, a full list is one for two levels at least. -/
theorem two_levels_at_least {Q : Type} [Fintype Q] [Nonempty Q] {N : ℕ}
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) : 2 ≤ N := by
  have h2 := hE.card_add_one
  have h3 : 0 < Fintype.card Q := Fintype.card_pos
  rw [Fintype.card_fin] at h2
  by_contra h4
  have h5 : N ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- **The step of two pairs is not made of steps of single things.** Take a kind of thing with a
finite list of questions, one at least, each of which asks for something of its own, that is half
traded as quantum things are that are asked the full list `E`. Take a kind of wholes of two things
that is half traded with the list for several, as those in claim W are. Then for each row of steps,
each of two different ones of four single things, there is a way of the four that can come about, of
which these steps make something else, in what is told of the two wholes, than a step of the two
wholes does. (Only the four things take part. Nothing is said of what could be done with the help of
further things, or by asking.) -/
theorem step_of_pairs_is_its_own {Q : Type} [Fintype Q] [Nonempty Q] {K : KindOfThing Q}
    (h1 : Asks K 1) {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E)
    (hK : HalfTradedAs E K) {K' : KindOfThing (OfSeveral Q 2)}
    (hK' : HalfTradedAs (severalList E 2) K') (l : List (Fin 4 × Fin 4))
    (hl : ∀ p ∈ l, p.1 ≠ p.2) : ∃ w : Row Q 4, ComesAbout K 4 w ∧
      readWholes 2 2 (stepsInRow K l w) ≠ stepAmong K'.step 0 1 (readWholes 2 2 w) := by
  by_contra hno
  have h5 : ∀ w : Row Q 4, ComesAbout K 4 w →
      readWholes 2 2 (stepsInRow K l w) = stepAmong K'.step 0 1 (readWholes 2 2 w) :=
    fun w hw => by_contra fun h6 => hno ⟨w, hw, h6⟩
  exact no_same_turn (two_levels_at_least hE) l hl (same_turn hE h1 hK hK' hl h5)

/-- **A step of its own.** Take any kind of thing with a finite list of questions, one at least,
that meets the four demands, and wholes of two of the things, in the ways that can come about for
them. There is a step for these wholes with which they meet the four demands, and which is not made
of steps of the single things: whatever row of steps one takes, each of two of the four single
things of two wholes, there is a way of the four that can come about, of which these steps make
something else, in what is told of the two wholes, than the step of the two wholes does. Nothing is
taken as given here. -/
theorem wholes_have_a_step_of_their_own :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ K' : KindOfThing (OfSeveral Q 2), K'.ways = severalAsOne '' {w | ComesAbout K 2 w} ∧
        (∀ i, Asks K' i) ∧ ∀ l : List (Fin 4 × Fin 4), (∀ p ∈ l, p.1 ≠ p.2) →
          ∃ w : Row Q 4, ComesAbout K 4 w ∧
            readWholes 2 2 (stepsInRow K l w) ≠ stepAmong K'.step 0 1 (readWholes 2 2 w) := by
  intro Q _ _ K hK
  obtain ⟨N, -, E, hE, hKE, h1⟩ := several_half_traded_free Q K hK
  obtain ⟨-, K', h2, h3, h4⟩ := h1 2
  exact ⟨K', h2, h4, step_of_pairs_is_its_own (hK 1) hE hKE h3⟩

end HalfATrade
