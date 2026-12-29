import TradingPlaces.Proof.ThreeDemandsJustLevels

/-!
# Three demands: levels within levels, for any number of things (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

A part of the question *can anything else be let in?*

What is proved here, in plain words. Let `V` take `N` levels one to one into `N'` levels and keep
all lengths and angles (`Vᴴ V = 1`). Let `E'` be a list of questions for things with `N'` levels,
and `E` the same list seen from the `N` levels (`E q = Vᴴ * E' q * V`).

* `rows_of_levels`: then each way in which `n` things with `N` levels can be together is a way in
  which `n` things with `N'` levels can be together.
* `tellsAll_of_levels`, `half_of_levels`: if `E'` tells all, so does `E`; and a step that is half
  the trade for the second is half the trade for the first.
* `all_levels`: if each way of one thing with `N'` levels is made of ways of a thing with `N` levels
  by sums and factors, then no level is left out (`V Vᴴ = 1`).
* `same_rows`: and then the ways of any number of things are the same.
* `fixed_up_to_a_turn`: **the matrices of the questions are fixed up to a turn.** If two lists that
  tell all give one thing the same ways, and one and the same step is half the trade with both, then
  the numbers of levels are the same, and the one list is the other one turned. (No mirror image
  comes up, for it would turn a step into the step undone.)
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N N' n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
  {E' : Q → Matrix (Fin N') (Fin N') ℂ}

namespace Three

/-! ## Matrices side by side that need not be square -/

/-- Matrices side by side, one for each place. They need not be square. -/
def sides {a b : ℕ} (A : Fin n → Matrix (Fin a) (Fin b) ℂ) :
    Matrix (Fin n → Fin a) (Fin n → Fin b) ℂ := Matrix.of fun k l => ∏ i, A i (k i) (l i)

theorem sides_mul {a b c : ℕ} (A : Fin n → Matrix (Fin a) (Fin b) ℂ)
    (B : Fin n → Matrix (Fin b) (Fin c) ℂ) : sides A * sides B = sides fun i => A i * B i := by
  ext k l
  simp only [Matrix.mul_apply, sides, Matrix.of_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.prod_mul_distrib.symm

theorem sides_star {a b : ℕ} (A : Fin n → Matrix (Fin a) (Fin b) ℂ) :
    (sides A)ᴴ = sides fun i => (A i)ᴴ := by
  ext k l
  simp only [Matrix.conjTranspose_apply, sides, Matrix.of_apply, star_prod]

theorem sides_square {a : ℕ} (A : Fin n → Matrix (Fin a) (Fin a) ℂ) : sides A = product A := rfl

/-! ## Rows of things with fewer levels -/

theorem answer_of_levels {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) (q : Q) (b : Bool) :
    answer E q b = Vᴴ * answer E' q b * V := by
  cases b
  · simp only [answer]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV, hE]
  · exact hE q

theorem answerOfRow_of_levels {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) (x : Fin n → Q) (a : Fin n → Bool) :
    answerOfRow E x a = (sides fun _ => V)ᴴ * answerOfRow E' x a * sides fun _ => V := by
  rw [answerOfRow_eq, answerOfRow_eq, ← sides_square, ← sides_square, sides_star, sides_mul,
    sides_mul]
  exact congrArg sides (funext fun i => answer_of_levels hV hE (x i) (a i))

/-- The table of a matrix of `n` things with fewer levels is that of the same matrix put into the
more levels. -/
theorem table_of_levels {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) (R : Mat N n) : tableOfRow E R =
      tableOfRow E' ((sides fun _ => V) * R * (sides fun _ => V)ᴴ) := by
  funext x a
  rw [tableOfRow, tableOfRow, answerOfRow_of_levels hV hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Fewer levels within more.** Condition: `Vᴴ V = 1`, and the list `E` is the list `E'` seen from
the fewer levels. Then each way in which `n` things with the fewer levels can be together is one of
`n` things with the more levels. -/
theorem rows_of_levels {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) (n : ℕ) : quantumRows E n ⊆ quantumRows E' n := by
  rintro _ ⟨R, hR, rfl⟩
  refine ⟨_, ⟨hR.not_below.mul_mul_conjTranspose_same _, ?_⟩, (table_of_levels hV hE R).symm⟩
  have h : (sides fun _ : Fin n => V)ᴴ * (sides fun _ : Fin n => V) = 1 := by
    rw [sides_star, sides_mul]
    simp only [hV]
    rw [sides_square, product_one]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, hR.trace_one]

/-- If `E'` tells all, so does the list seen from fewer levels. -/
theorem tellsAll_of_levels (hE' : TellsAll E') {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) : TellsAll E := by
  constructor
  · intro q b
    rw [answer_of_levels hV hE]
    exact (hE'.not_below q b).conjTranspose_mul_mul_same V
  · let f : Matrix (Fin N') (Fin N') ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
      { toFun := fun X => Vᴴ * X * V
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have h1 : withOne E = f ∘ withOne E' := by
      funext o
      cases o with
      | none =>
        change (1 : Matrix (Fin N) (Fin N) ℂ) = Vᴴ * (1 : Matrix (Fin N') (Fin N') ℂ) * V
        rw [Matrix.mul_one, hV]
      | some q => exact hE q
    rw [h1, Set.range_comp, Submodule.span_image, top_le_iff.mp hE'.enough, Submodule.map_top]
    intro a _
    refine ⟨V * a * Vᴴ, ?_⟩
    change Vᴴ * (V * a * Vᴴ) * V = a
    calc Vᴴ * (V * a * Vᴴ) * V = (Vᴴ * V) * a * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = a := by rw [hV, Matrix.one_mul, Matrix.mul_one]

/-- The table of a pair with fewer levels. -/
theorem pair_of_levels {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) (R : PairMat N) :
    table E R = table E' ((V ⊗ₖ V) * R * (V ⊗ₖ V)ᴴ) := by
  funext p a q b
  simp only [table]
  rw [answer_of_levels hV hE, answer_of_levels hV hE, Matrix.mul_kronecker_mul,
    Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The trade goes along with putting fewer levels into more. -/
theorem swap_levels (V : Matrix (Fin N') (Fin N) ℂ) :
    swap (Fin N') * (V ⊗ₖ V) = (V ⊗ₖ V) * swap (Fin N) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, swap_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Prod.swap_prod_mk, Prod.mk.injEq]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i, Finset.sum_eq_single l,
    Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro x _ hx
    simp [hx]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hx]
  · simp
  · intro x _ hx
    simp [hx.symm]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hx.symm]
  · simp

/-- **The same step.** If a step is half the trade for the things with more levels, it is so for the
things with fewer levels, too. -/
theorem half_of_levels {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) {T : Both Q →ₗ[ℝ] Both Q} (hT : StepIsHalfTheTrade E' T) :
    StepIsHalfTheTrade E T := by
  intro R hR
  have h1 : halfSwap (Fin N') * (V ⊗ₖ V) = (V ⊗ₖ V) * halfSwap (Fin N) := by
    rw [halfSwap, halfSwap, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, swap_levels]
  have h2 : (V ⊗ₖ V)ᴴ * (halfSwap (Fin N'))ᴴ = (halfSwap (Fin N))ᴴ * (V ⊗ₖ V)ᴴ := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_mul]
  rw [pair_of_levels hV hE, hT _ (Matrix.isHermitian_mul_mul_conjTranspose _ hR),
    pair_of_levels hV hE]
  congr 1
  calc halfSwap (Fin N') * ((V ⊗ₖ V) * R * (V ⊗ₖ V)ᴴ) * (halfSwap (Fin N'))ᴴ
      = (halfSwap (Fin N') * (V ⊗ₖ V)) * R * ((V ⊗ₖ V)ᴴ * (halfSwap (Fin N'))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

/-! ## No level is left out -/

/-- A list that tells all, for two levels or more, has a question. -/
theorem question_of_tells (hE : TellsAll E) (hN : 2 ≤ N) : Nonempty Q := by
  obtain ⟨S, hS⟩ := exists_full_part hE (by omega)
  obtain ⟨q⟩ := part_nonempty hS hN
  exact ⟨q.1⟩

/-- The chances of one thing tell the matrix, if the list tells all, the matrices are Hermitian and
there is a question. -/
theorem chances_tell [Nonempty Q] (hE : TellsAll E) {a b : Matrix (Fin N) (Fin N) ℂ}
    (ha : a.IsHermitian) (hb : b.IsHermitian) (h : chances E a = chances E b) : a = b := by
  obtain ⟨p⟩ := ‹Nonempty Q›
  have h1 : ∀ {c : Matrix (Fin N) (Fin N) ℂ}, c.IsHermitian → c.trace =
      ((chances E c p true + chances E c p false : ℝ) : ℂ) := by
    intro c hc
    simp only [chances]
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, answer_sum, Matrix.mul_one]
    exact (trace_ofReal hc).symm
  refine eq_of_list hE (by rw [h1 ha, h1 hb, h]) fun q => ?_
  have h2 : (a * E q).trace.re = (b * E q).trace.re := congrFun (congrFun h q) true
  have e1 : ((a * E q).trace.re : ℂ) = (a * E q).trace :=
    ofReal_trace_mul ha (hE.not_below q true).isHermitian
  have e2 : ((b * E q).trace.re : ℂ) = (b * E q).trace :=
    ofReal_trace_mul hb (hE.not_below q true).isHermitian
  rw [← e1, ← e2, h2]

/-- What sums and factors make of the ways of a quantum thing are the chances of Hermitian
matrices. -/
theorem hermitian_of_span {x : Way Q} (hx : x ∈ Submodule.span ℝ (quantumWays E)) :
    ∃ a : Matrix (Fin N) (Fin N) ℂ, a.IsHermitian ∧ chances E a = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨r, hr.not_below.isHermitian, rfl⟩
  | zero =>
    refine ⟨0, Matrix.isHermitian_zero, ?_⟩
    funext q b
    simp [chances]
  | add x y _ _ h h' =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨b, hb, rfl⟩ := h'
    refine ⟨a + b, ha.add hb, ?_⟩
    funext q c
    simp only [chances, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Pi.add_apply]
  | smul c x _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    refine ⟨c • a, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ha.eq, star_trivial]
    · funext q b
      simp only [chances, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, Pi.smul_apply]

/-- **No level is left out.** Conditions: `E'` tells all, there is a question, `Vᴴ V = 1`, `E` is
the list seen from the fewer levels, and each way of one thing with the more levels is made of ways
of one with the fewer levels by sums and factors. Then `V Vᴴ = 1`. -/
theorem all_levels [Nonempty Q] (hE' : TellsAll E') {V : Matrix (Fin N') (Fin N) ℂ}
    (hV : Vᴴ * V = 1) (hE : ∀ q, E q = Vᴴ * E' q * V)
    (h : quantumWays E' ⊆ Submodule.span ℝ (quantumWays E)) : V * Vᴴ = 1 := by
  rcases Nat.eq_zero_or_pos N' with h0 | h0
  · subst h0
    exact Subsingleton.elim _ _
  have : Nonempty (Fin N') := ⟨⟨0, h0⟩⟩
  have hne : (1 : Matrix (Fin N') (Fin N') ℂ).trace ≠ 0 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast h0.ne'
  have h1 := density_of Matrix.PosSemidef.one hne
  obtain ⟨a, ha, h2⟩ := hermitian_of_span (h ⟨_, h1, rfl⟩)
  have h3 : chances E a = chances E' (V * a * Vᴴ) := by
    funext q b
    simp only [chances]
    rw [answer_of_levels hV hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h4 := chances_tell hE' h1.not_below.isHermitian
    (Matrix.isHermitian_mul_mul_conjTranspose V ha) (h2.symm.trans h3)
  have h5 : V * Vᴴ * ((1 : Matrix (Fin N') (Fin N') ℂ).trace⁻¹ • 1) =
      (1 : Matrix (Fin N') (Fin N') ℂ).trace⁻¹ • 1 := by
    rw [h4]
    calc V * Vᴴ * (V * a * Vᴴ) = V * (Vᴴ * V) * a * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * a * Vᴴ := by rw [hV, Matrix.mul_one]
  rw [Matrix.mul_smul, Matrix.mul_one] at h5
  exact smul_right_injective _ (inv_ne_zero hne) h5

/-- If no level is left out, the two kinds of thing can be together in the same ways, any number of
them. -/
theorem same_rows {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hE : ∀ q, E q = Vᴴ * E' q * V) (n : ℕ) : quantumRows E n = quantumRows E' n := by
  refine (rows_of_levels hV hE n).antisymm (rows_of_levels (V := Vᴴ) ?_ (fun q => ?_) n)
  · rw [Matrix.conjTranspose_conjTranspose, hV']
  · rw [Matrix.conjTranspose_conjTranspose, hE]
    calc E' q = (V * Vᴴ) * E' q * (V * Vᴴ) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * E' q * V) * Vᴴ := by simp only [Matrix.mul_assoc]

end Three

open Three

/-- **The matrices of the questions are fixed up to a turn.** Conditions: `E` is a list of questions
for quantum things with `N` levels, two or more, and `E'` one for quantum things with `N'` levels,
for the same questions; both tell all; one thing can be in the same ways with both; and one and the
same step is half the trade with both. Then `N'` is `N`, and there is a matrix `V` with `Vᴴ V = 1`
and `V Vᴴ = 1`, a turn, such that `E q = Vᴴ * E' q * V` for each question. (No mirror image comes
up.) -/
theorem fixed_up_to_a_turn (hE : TellsAll E) (hE' : TellsAll E') (hN : 2 ≤ N)
    {T : Both Q →ₗ[ℝ] Both Q} (hT : StepIsHalfTheTrade E T) (hT' : StepIsHalfTheTrade E' T)
    (h : quantumWays E = quantumWays E') :
    N' = N ∧ ∃ V : Matrix (Fin N') (Fin N) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ q, E q = Vᴴ * E' q * V := by
  have := question_of_tells hE hN
  obtain ⟨V, hV, h1⟩ := levels_in_levels hE hE' hN hT hT' h.subset
  have hV' := all_levels hE' hV h1 (h.symm.subset.trans Submodule.subset_span)
  refine ⟨?_, V, hV, hV', h1⟩
  have h2 := Matrix.trace_mul_comm Vᴴ V
  rw [hV, hV', Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at h2
  exact_mod_cast h2.symm

end HalfATrade
