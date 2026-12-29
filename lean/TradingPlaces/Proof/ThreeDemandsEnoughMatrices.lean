import TradingPlaces.Proof.ThreeDemandsEnoughEight

/-!
# Three demands are enough: matrices for all questions (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is a part of step 11 (g) of the argument by hand (a note that is not here). Let a full list of
matrices `E` be given for the questions of the short list `S`. The chance of yes to any question `q`
is a sum of the chances for `S`, with the fixed numbers `k`. `longList k E` gives to `q` the same
sum of matrices.

What is proved here, in plain words, for a full list of matrices for the short list:

* `chances_longList`, `answer_longList`: the chances of any matrix with the long list are the sums
  of those with the short list, for yes and for no.
* `longList_short`: for a question of the short list the matrix is the one that was given.
* `table_longList`: and the table of any matrix of `n` things with the long list is the sum of the
  table with the short list, done at each place.

The condition is `KeepsOne`: the sums with the numbers `k` keep the sum of yes and no, and give back
what they are made of. This holds if the ways of one thing that come about, read with the short
list, make up all lists with steady sums (`keepsOne_of_short`).
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels
open scoped ComplexOrder

namespace Three

variable {Q : Type*} {S : Finset Q} {k : Q → Bool → S → Bool → ℝ} {N n : ℕ}
  {E : S → Matrix (Fin N) (Fin N) ℂ}

/-! ## Sums that keep the sum of yes and no -/

/-- The sum of yes and no for the question `q`, as a rule that goes along with sums. -/
def bothOf {P : Type*} (q : P) : Way P →ₗ[ℝ] ℝ where
  toFun x := x q true + x q false
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **The sums with the numbers `k` keep the sum of yes and no** for each list with steady sums, and
they give back the answers to the questions of the short list. -/
structure KeepsOne (S : Finset Q) (k : Q → Bool → S → Bool → ℝ) : Prop where
  sum : ∀ x ∈ steadySums S, ∀ q p, spreadWay k x q true + spreadWay k x q false =
    x p true + x p false
  back : ∀ x ∈ steadySums S, readWay (Subtype.val : S → Q) (spreadWay k x) = x

/-- Under the three demands the sums for a short list are of this kind. -/
theorem keepsOne_of_short {W : Beginning Q} (d : ∀ i, AsksOfAny W i) (hk : ShortList W S k) :
    KeepsOne S k := by
  obtain ⟨hsteady, h1, -, -⟩ := shortKind_asks d hk
  have : Nonempty S := hk.nonempty.to_subtype
  have h2 := ways_enough hsteady h1
  constructor
  · intro x hx q p
    refine LinearMap.eqOn_span' (f := bothOf q ∘ₗ spreadWay k) (g := bothOf p)
      (s := (shortKind W S k).ways) ?_ (h2 hx)
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hy
    change spreadWay k (readWay _ v) q true + spreadWay k (readWay _ v) q false =
      v p true + v p false
    rw [hk.told v (Submodule.subset_span hv), (chances_oneWays (d 0) hv).add_up,
      (chances_oneWays (d 0) hv).add_up]
  · intro x hx
    refine LinearMap.eqOn_span' (f := readWay (Subtype.val : S → Q) ∘ₗ spreadWay k)
      (g := LinearMap.id) (s := (shortKind W S k).ways) ?_ (h2 hx)
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_read_one.mp hy
    rw [LinearMap.comp_apply, hk.told v (Submodule.subset_span hv)]
    rfl

/-! ## The matrices for all questions -/

/-- **The matrix of any question:** the same sum of the matrices of the short list as its yes is of
the chances. -/
noncomputable def longList (k : Q → Bool → S → Bool → ℝ) (E : S → Matrix (Fin N) (Fin N) ℂ) :
    Q → Matrix (Fin N) (Fin N) ℂ := fun q => ∑ p, ∑ c, k q true p c • answer E p c

/-- If two matrices give the same chances with each matrix, they are the same. -/
theorem eq_of_all_traces {m : Type*} [Fintype m] {X Y : Matrix m m ℂ}
    (h : ∀ M : Matrix m m ℂ, (M * X).trace.re = (M * Y).trace.re) : X = Y := by
  have h1 := h (X - Y)ᴴ
  have h2 : ((X - Y)ᴴ * (X - Y)).trace.re = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h1, sub_self]
  have h3 := (Matrix.posSemidef_conjTranspose_mul_self (X - Y)).trace_nonneg
  have h4 : ((X - Y)ᴴ * (X - Y)).trace = 0 :=
    Complex.ext h2 (Complex.nonneg_iff.mp h3).2.symm
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h4)

/-- The chances of any matrix have steady sums. -/
theorem chances_steady {P : Type*} (E : P → Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (p : P) :
    chances E M p true + chances E M p false = M.trace.re := by
  simp only [chances]
  rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, answer_sum, Matrix.mul_one]

theorem chances_mem_steady {P : Type*} (E : P → Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) : chances E M ∈ steadySums P := fun p q => by
  rw [chances_steady, chances_steady]

/-- The trace with a sum of matrices of answers is the sum of the chances. -/
theorem trace_sums (E : S → Matrix (Fin N) (Fin N) ℂ) (r : S → Bool → ℝ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    (M * ∑ p, ∑ c, r p c • answer E p c).trace.re = ∑ p, ∑ c, r p c * chances E M p c := by
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul, chances]

/-- **The chances of any matrix with the long list** are the sums of those with the short list, for
yes and for no. Condition: the sums keep the sum of yes and no, and the short list has a
question. -/
theorem chances_longList [Nonempty S] (hk : KeepsOne S k) (E : S → Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) : chances (longList k E) M = spreadWay k (chances E M) := by
  obtain ⟨p⟩ := ‹Nonempty S›
  have h1 : ∀ q, chances (longList k E) M q true = spreadWay k (chances E M) q true := fun q =>
    trace_sums E (k q true) M
  funext q b
  cases b
  · have h2 := hk.sum _ (chances_mem_steady E M) q p
    have h3 := chances_steady (longList k E) M q
    rw [chances_steady, ← h3, h1] at h2
    linarith
  · exact h1 q

/-- **The matrix of any answer,** for yes and for no, is the sum of the matrices of the short list
with the same numbers as for the chances. -/
theorem answer_longList [Nonempty S] (hk : KeepsOne S k) (E : S → Matrix (Fin N) (Fin N) ℂ) (q : Q)
    (b : Bool) : answer (longList k E) q b = ∑ p, ∑ c, k q b p c • answer E p c := by
  refine eq_of_all_traces fun M => ?_
  rw [trace_sums]
  exact congrFun (congrFun (chances_longList hk E M) q) b

/-- For a question of the short list the matrix is the one that was given. -/
theorem longList_short [Nonempty S] (hk : KeepsOne S k) (E : S → Matrix (Fin N) (Fin N) ℂ) (p : S) :
    longList k E p.1 = E p := by
  refine eq_of_all_traces fun M => ?_
  have h1 := hk.back _ (chances_mem_steady E M)
  rw [← chances_longList hk E M] at h1
  exact congrFun (congrFun h1 p) true

/-- A product over all places of sums is the sum over all rows of the products. -/
theorem prod_sums {R : Type*} [CommSemiring R] (f : Fin n → S → Bool → R) :
    ∏ i, ∑ p, ∑ c, f i p c = ∑ z : Fin n → S, ∑ c : Fin n → Bool, ∏ i, f i (z i) (c i) := by
  have h1 : ∀ i, ∑ p, ∑ c, f i p c = ∑ pc : S × Bool, f i pc.1 pc.2 := fun i =>
    (Fintype.sum_prod_type' (f i)).symm
  simp only [h1]
  rw [Fintype.prod_sum, ← Fintype.sum_prod_type',
    ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => S) fun _ => Bool).sum_comp]
  rfl

/-- **The table of any matrix of `n` things with the long list** is made of the table with the short
list by the same sums at each place. -/
theorem table_longList [Nonempty S] (hk : KeepsOne S k) (E : S → Matrix (Fin N) (Fin N) ℂ)
    (R : Mat N n) : tableOfRow (longList k E) R = spread k (tableOfRow E R) := by
  funext y a
  have h1 : answerOfRow (longList k E) y a = ∑ z : Fin n → S, ∑ c : Fin n → Bool,
      (∏ i, k (y i) (a i) (z i) (c i)) • answerOfRow E z c := by
    ext u v
    rw [answerOfRow_eq, product_apply]
    simp only [answer_longList hk, Matrix.sum_apply, Matrix.smul_apply]
    rw [prod_sums fun i p c => k (y i) (a i) p c • answer E p c (u i) (v i)]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => ?_
    rw [answerOfRow_eq, product_apply]
    simp only [Complex.real_smul, Finset.prod_mul_distrib, Complex.ofReal_prod]
  rw [tableOfRow, h1, spread_apply]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul, tableOfRow]

/-- The same for a table of two. -/
theorem pair_longList [Nonempty S] (hk : KeepsOne S k) (E : S → Matrix (Fin N) (Fin N) ℂ)
    (R : PairMat N) : table (longList k E) R = spreadPair k (table E R) := by
  refine rowOfTwo_injective ?_
  rw [rowOfTwo_spreadPair, ← table_ofTwo, ← table_ofTwo, table_longList hk]

end Three

end HalfATrade
