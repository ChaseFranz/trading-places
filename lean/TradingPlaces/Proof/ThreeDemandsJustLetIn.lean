import TradingPlaces.Proof.ThreeDemandsEnough
import TradingPlaces.Proof.ThreeDemandsJustRows

/-!
# Three demands: can anything else be let in? (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Let some groups be there at the beginning, and let the three demands be met. Now let some more
groups be there at the beginning, with the same step, and let the three demands still be met. Does
more come about than before?

What is proved here, in plain words:

* `just_one_list`: the number of levels and the list of questions are no choice: two lists that do
  what the claim `ThreeAreEnough` says, for the same beginning and for one thing, have the same
  number of levels, and the one is the other one turned.
* `more_levels_can_be_let_in`, `something_else_can_be_let_in`: **it can.** For any two numbers of
  levels, from two on, the things with fewer levels can be there first and those with more levels
  can be let in, with one and the same step, and all demands are met before and after. So the
  sentence *nothing else can be let in* is false as it stands.
* `only_more_levels_of`: **but nothing else than more levels.** The things as they were are the
  things as they are now, kept to some of their levels.
* `nothing_else_of`: so if each way of one thing that comes about now is made, by sums and factors,
  of ways that came about before, then what can come about is the same as before, the rim counted
  in, for any number of things. `nothing_else_for_one` is this for one thing.
* `nothing_else_if_tidy_of`: this is so whenever each question asked for something of its own
  before.

`only_more_levels_of`, `nothing_else_of` and `nothing_else_if_tidy_of` take the claim
`ThreeAreEnough` as given. The others take nothing as given.
-/

namespace HalfATrade

open Matrix Levels AnyNumber Three
open scoped Kronecker ComplexOrder

namespace Three

variable {Q : Type*} {N N' n : ℕ} {W W' : Beginning Q} {E : Q → Matrix (Fin N) (Fin N) ℂ}
  {E' : Q → Matrix (Fin N') (Fin N') ℂ}

/-! ## More groups at the beginning -/

/-- With more groups at the beginning and the same step, what came about still comes about. -/
theorem still_comes_about (hs : W'.step = W.step) (hG : ∀ n, W.groups n ⊆ W'.groups n) {n : ℕ}
    {w : Row Q n} (h : CanComeAbout W n w) : CanComeAbout W' n w := by
  induction h with
  | there h => exact .there (hG _ h)
  | beside _ _ ihw ihv => exact .beside ihw ihv
  | step i j hij _ ih =>
    rw [← hs]
    exact .step i j hij ih
  | toss c h0 h1 _ _ ihw ihv => exact .toss c h0 h1 ihw ihv
  | heard i q b m hm _ hsum ih => exact .heard i q b m hm ih hsum

/-- If the three demands are met with more groups at the beginning, they were met before. -/
theorem asks_of_fewer (hs : W'.step = W.step) (hG : ∀ n, W.groups n ⊆ W'.groups n)
    (d : ∀ i, AsksOfAny W' i) : ∀ i, AsksOfAny W i := by
  intro i
  fin_cases i
  · exact fun n w hw => d 0 n w (still_comes_about hs hG hw)
  · intro v w hv hw
    have h := d 1 v w (still_comes_about hs hG hv) (still_comes_about hs hG hw)
    rwa [hs] at h
  · intro v w hv hw
    have h := d 2 v w (still_comes_about hs hG hv) (still_comes_about hs hG hw)
    rwa [hs] at h

/-! ## From rows of one to ways of one -/

theorem row_of_way {r : Matrix (Fin N) (Fin N) ℂ} (hr : Density r) :
    rowOfOne (chances E r) ∈ quantumRows E 1 :=
  ⟨ofOne r, ofOne_density.mpr hr, table_ofOne E r⟩

theorem ways_of_rows (h : quantumRows E 1 ⊆ quantumRows E' 1) : quantumWays E ⊆ quantumWays E' := by
  rintro _ ⟨r, hr, rfl⟩
  exact byItself_quantum (h (row_of_way hr))

/-- A row of one, as a rule that goes along with sums, as a way of one. -/
def wayMap (Q : Type*) : Row Q 1 →ₗ[ℝ] Way Q where
  toFun := byItself
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If each way of one thing that comes about now is made of those that came about before, then this
holds for the quantum ways, too. -/
theorem span_of_closures [Finite Q]
    (h1 : closure {w : Row Q 1 | CanComeAbout W 1 w} = quantumRows E 1)
    (h2 : closure {w : Row Q 1 | CanComeAbout W' 1 w} = quantumRows E' 1)
    (h : ∀ v, CanComeAbout W' 1 v → v ∈ Submodule.span ℝ {w | CanComeAbout W 1 w}) :
    quantumWays E' ⊆ Submodule.span ℝ (quantumWays E) := by
  rintro _ ⟨r, hr, rfl⟩
  have h3 : rowOfOne (chances E' r) ∈ closure {w : Row Q 1 | CanComeAbout W' 1 w} := by
    rw [h2]
    exact row_of_way hr
  have h4 : closure {w : Row Q 1 | CanComeAbout W' 1 w} ⊆
      Submodule.span ℝ {w : Row Q 1 | CanComeAbout W 1 w} :=
    closure_minimal h (Submodule.isClosed_of_finiteDimensional _)
  have h5 : {w : Row Q 1 | CanComeAbout W 1 w} ⊆ quantumRows E 1 := by
    rw [← h1]
    exact subset_closure
  have h6 : wayMap Q (rowOfOne (chances E' r)) ∈
      (Submodule.span ℝ (quantumRows E 1)).map (wayMap Q) :=
    ⟨_, Submodule.span_mono h5 (h4 h3), rfl⟩
  rw [← Submodule.span_image] at h6
  refine Submodule.span_mono ?_ h6
  rintro _ ⟨w, hw, rfl⟩
  exact byItself_quantum hw

/-- A matrix with `Vᴴ V = 1` leads from fewer levels into more, or into as many. -/
theorem levels_le {V : Matrix (Fin N') (Fin N) ℂ} (hV : Vᴴ * V = 1) : N ≤ N' := by
  have h1 : (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
    have h2 : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
      calc V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, h2, sub_self, sub_zero]
  have h3 := (Matrix.posSemidef_conjTranspose_mul_self (1 - V * Vᴴ)).trace_nonneg
  rw [h1, Matrix.trace_sub, Matrix.trace_mul_comm, hV, Matrix.trace_one, Matrix.trace_one,
    Fintype.card_fin, Fintype.card_fin, sub_nonneg] at h3
  exact_mod_cast h3

/-- **The same rows.** Conditions: two lists that tell all, for two levels or more in the first; one
and the same step is half the trade with both; each way of one thing with the first is a way with
the second; and each way with the second is made of ways with the first by sums and factors. Then
any number of things can be together in the same ways. -/
theorem rows_agree (hE : TellsAll E) (hE' : TellsAll E') (hN : 2 ≤ N) {T : Both Q →ₗ[ℝ] Both Q}
    (hT : StepIsHalfTheTrade E T) (hT' : StepIsHalfTheTrade E' T)
    (h1 : quantumWays E ⊆ quantumWays E')
    (h2 : quantumWays E' ⊆ Submodule.span ℝ (quantumWays E)) (n : ℕ) :
    quantumRows E n = quantumRows E' n := by
  have := question_of_tells hE hN
  obtain ⟨V, hV, h3⟩ := levels_in_levels hE hE' hN hT hT' h1
  exact same_rows hV (all_levels hE' hV h3 h2) h3 n

/-- The first `N` of `N'` levels. -/
def firstLevels {N N' : ℕ} (h : N ≤ N') : Matrix (Fin N') (Fin N) ℂ :=
  (1 : Matrix (Fin N') (Fin N') ℂ).submatrix id (Fin.castLE h)

theorem firstLevels_star_mul {N N' : ℕ} (h : N ≤ N') :
    (firstLevels h)ᴴ * firstLevels h = 1 := by
  rw [firstLevels, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  have h1 := Matrix.submatrix_mul (1 : Matrix (Fin N') (Fin N') ℂ) (1 : Matrix (Fin N') (Fin N') ℂ)
    (Fin.castLE h) id (Fin.castLE h) Function.bijective_id
  rw [← h1, Matrix.one_mul]
  exact Matrix.submatrix_one _ (Fin.castLE_injective h)

end Three

/-! ## The number of levels is no choice -/

/-- **Just one list, up to a turn.** Conditions: a beginning with a step of two; a list `E` for
quantum things with `N` levels, two or more, and a list `E'` for quantum things with `N'` levels,
for the same questions; both tell all; the step is half the trade with both; and what can come about
for one thing comes as near as one likes to each way of one such quantum thing and to no other, with
both. Then `N'` is `N`, and there is a matrix `V` with `Vᴴ V = 1` and `V Vᴴ = 1`, a turn, such that
`E q = Vᴴ * E' q * V` for each question. -/
theorem just_one_list {Q : Type*} {W : Beginning Q} {N N' : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
    {E' : Q → Matrix (Fin N') (Fin N') ℂ} (hN : 2 ≤ N) (hE : TellsAll E) (hE' : TellsAll E')
    (hT : StepIsHalfTheTrade E W.step) (hT' : StepIsHalfTheTrade E' W.step)
    (hc : closure {w : Row Q 1 | CanComeAbout W 1 w} = quantumRows E 1)
    (hc' : closure {w : Row Q 1 | CanComeAbout W 1 w} = quantumRows E' 1) :
    N' = N ∧ ∃ V : Matrix (Fin N') (Fin N) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ q, E q = Vᴴ * E' q * V :=
  fixed_up_to_a_turn hE hE' hN hT hT' ((ways_of_rows (hc.symm.trans hc').subset).antisymm
    (ways_of_rows (hc'.symm.trans hc).subset))

/-! ## Something else can be let in -/

/-- **More levels can be let in.** Take any two numbers of levels, two or more, the second greater
than the first. There are a list of questions that tells all about quantum things with the fewer
levels and is a full list for those with the more levels, two beginnings with the same step, the
second with all groups of the first and more, such that the three demands are met with each of the
two, one thing can be in more than one way already with the first, what can come about is just all
ways of any number of quantum things with the fewer levels for the first and with the more levels
for the second, and what can come about for one thing is not the same, not even with the rim counted
in. -/
theorem more_levels_can_be_let_in (N N' : ℕ) (hN : 2 ≤ N) (hNN : N < N') :
    ∃ (E : Fin (N' * N' - 1) → Matrix (Fin N) (Fin N) ℂ)
      (E' : Fin (N' * N' - 1) → Matrix (Fin N') (Fin N') ℂ) (W W' : Beginning (Fin (N' * N' - 1))),
      TellsAll E ∧ FullList E' ∧ W'.step = W.step ∧ (∀ n, W.groups n ⊆ W'.groups n) ∧
        (∀ i, AsksOfAny W i) ∧ (∀ i, AsksOfAny W' i) ∧ MoreThanOneWay W ∧
          (∀ n, {w | CanComeAbout W n w} = quantumRows E n) ∧
            (∀ n, {w | CanComeAbout W' n w} = quantumRows E' n) ∧
              closure {w : Row (Fin (N' * N' - 1)) 1 | CanComeAbout W' 1 w} ≠
                closure {w | CanComeAbout W 1 w} := by
  have h0 := exists_fullList N' (by omega)
  rw [sq] at h0
  obtain ⟨E', hE', -⟩ := h0
  have hE'' := tellsAll_of_full hE'
  obtain ⟨T, hT'⟩ := exists_step_of_tells hE'' (by omega)
  let V := firstLevels hNN.le
  have hV : Vᴴ * V = 1 := firstLevels_star_mul hNN.le
  let E : Fin (N' * N' - 1) → Matrix (Fin N) (Fin N) ℂ := fun q => Vᴴ * E' q * V
  have hE : TellsAll E := tellsAll_of_levels hE'' hV fun _ => rfl
  have hT : StepIsHalfTheTrade E T := half_of_levels hV (fun _ => rfl) hT'
  let W : Beginning (Fin (N' * N' - 1)) := ⟨quantumRows E, T⟩
  let W' : Beginning (Fin (N' * N' - 1)) := ⟨quantumRows E', T⟩
  have hW : ∀ n, {w | CanComeAbout W n w} = quantumRows E n := fun n =>
    (show {w | CanComeAbout W n w} ⊆ quantumRows E n from fun w hw =>
      quantum_of_what_can_come (W := W) hE.not_below hT (fun _ => subset_rfl) hw).antisymm
        fun w hw => .there hw
  have hW' : ∀ n, {w | CanComeAbout W' n w} = quantumRows E' n := fun n =>
    (show {w | CanComeAbout W' n w} ⊆ quantumRows E' n from fun w hw =>
      quantum_of_what_can_come (W := W') hE'.not_below hT' (fun _ => subset_rfl) hw).antisymm
        fun w hw => .there hw
  refine ⟨E, E', W, W', hE, hE', rfl, rows_of_levels hV fun _ => rfl, ?_, ?_, ?_, hW, hW', ?_⟩
  · exact quantum_beginnings_meet_the_three (W := W) hE.not_below hT fun _ => subset_rfl
  · exact quantum_beginnings_meet_the_three (W := W') hE'.not_below hT' fun _ => subset_rfl
  · obtain ⟨r, s, hr, hs, hrs⟩ := two_ways hE hN
    exact ⟨rowOfOne (chances E r), rowOfOne (chances E s), .there (row_of_way hr),
      .there (row_of_way hs), fun h => hrs (rowOfOne_injective h)⟩
  · intro h
    rw [hW, hW', (closed_quantumRows E' 1).closure_eq, (closed_quantumRows E 1).closure_eq] at h
    have h1 := fixed_up_to_a_turn hE hE'' hN hT hT'
      ((ways_of_rows h.symm.subset).antisymm (ways_of_rows h.subset))
    omega

/-- **Something else can be let in.** It is not so that for each finite list of questions and any
two beginnings with the same step, the second with all groups of the first, if the three demands are
met with each of the two and one thing can be in more than one way already with the first, what can
come about is the same with both, the rim counted in, for any number of things. (Two levels first,
and three levels then, will do.) -/
theorem something_else_can_be_let_in : ¬∀ (Q : Type) [Fintype Q] (W W' : Beginning Q),
    W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) → MoreThanOneWay W →
      (∀ i, AsksOfAny W i) → (∀ i, AsksOfAny W' i) →
        ∀ n, closure {w | CanComeAbout W' n w} = closure {w | CanComeAbout W n w} := by
  intro h
  obtain ⟨-, -, W, W', -, -, hs, hG, d, d', hm, -, -, hne⟩ :=
    more_levels_can_be_let_in 2 3 le_rfl (by norm_num)
  exact hne (h _ W W' hs hG hm d d' 1)

/-! ## Nothing else but more levels -/

/-- **Only more levels, if three demands are enough.** Given is the claim `ThreeAreEnough`.
Conditions: a finite list of questions; two beginnings with the same step, the second with all
groups of the first; the three demands are met with the second; and one thing can be in more than
one way already with the first. Then there are two numbers of levels, two or more, the second not
less than the first, and for each of the two a list of questions that tells all, such that the step
is half the trade with both; what can come about comes as near as one likes to all ways of any
number of such quantum things and to no other, with the first list for the first beginning and with
the second list for the second; and the first things are the second, kept to some of their levels:
there is a matrix `V` with `Vᴴ V = 1`, and `E q = Vᴴ * E' q * V` for each question. -/
theorem only_more_levels_of (h : ThreeAreEnough) : ∀ (Q : Type) [Fintype Q] (W W' : Beginning Q),
    W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) → MoreThanOneWay W →
      (∀ i, AsksOfAny W' i) → ∃ N N', 2 ≤ N ∧ N ≤ N' ∧ ∃ (E : Q → Matrix (Fin N) (Fin N) ℂ)
        (E' : Q → Matrix (Fin N') (Fin N') ℂ) (V : Matrix (Fin N') (Fin N) ℂ),
          TellsAll E ∧ TellsAll E' ∧ StepIsHalfTheTrade E W.step ∧ StepIsHalfTheTrade E' W.step ∧
            Vᴴ * V = 1 ∧ (∀ q, E q = Vᴴ * E' q * V) ∧
              (∀ n, closure {w | CanComeAbout W n w} = quantumRows E n) ∧
                ∀ n, closure {w | CanComeAbout W' n w} = quantumRows E' n := by
  intro Q _ W W' hs hG hm d'
  have hsub : ∀ n, {w : Row Q n | CanComeAbout W n w} ⊆ {w | CanComeAbout W' n w} :=
    fun n w hw => still_comes_about hs hG hw
  obtain ⟨N, hN, E, hE, hT, hc⟩ := h Q W (asks_of_fewer hs hG d') hm
  obtain ⟨v, w, hv, hw, hvw⟩ := hm
  obtain ⟨N', -, E', hE', hT', hc'⟩ := h Q W' d' ⟨v, w, hsub 1 hv, hsub 1 hw, hvw⟩
  rw [hs] at hT'
  have h1 : quantumWays E ⊆ quantumWays E' := ways_of_rows (by
    rw [← hc, ← hc']
    exact closure_mono (hsub 1))
  obtain ⟨V, hV, h2⟩ := levels_in_levels hE hE' hN hT hT' h1
  exact ⟨N, N', hN, levels_le hV, E, E', V, hE, hE', hT, hT', hV, h2, hc, hc'⟩

/-- **Nothing else for one thing.** Conditions: a finite list of questions; two beginnings with the
same step, the second with all groups of the first; the three demands are met with the second; one
thing can be in more than one way already with the first; and each way of one thing that can come
about with the second is made, by sums and factors, of ways that can come about with the first. Then
what can come about for one thing is the same with both, the rim counted in. (This does not need the
claim `ThreeAreEnough`.) -/
theorem nothing_else_for_one : ∀ (Q : Type) [Fintype Q] (W W' : Beginning Q),
    W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) → MoreThanOneWay W →
      (∀ i, AsksOfAny W' i) →
        (∀ v, CanComeAbout W' 1 v → v ∈ Submodule.span ℝ {w | CanComeAbout W 1 w}) →
          closure {w : Row Q 1 | CanComeAbout W' 1 w} = closure {w | CanComeAbout W 1 w} := by
  intro Q _ W W' hs hG hm d' hspan
  have hsub : ∀ n, {w : Row Q n | CanComeAbout W n w} ⊆ {w | CanComeAbout W' n w} :=
    fun n w hw => still_comes_about hs hG hw
  obtain ⟨N, hN, E, hE, hT, hc⟩ := three_are_enough_for_one Q W (asks_of_fewer hs hG d') hm
  obtain ⟨v, w, hv, hw, hvw⟩ := hm
  obtain ⟨N', -, E', hE', hT', hc'⟩ :=
    three_are_enough_for_one Q W' d' ⟨v, w, hsub 1 hv, hsub 1 hw, hvw⟩
  rw [hs] at hT'
  have h1 : quantumWays E ⊆ quantumWays E' := ways_of_rows (by
    rw [← hc, ← hc']
    exact closure_mono (hsub 1))
  rw [hc, hc']
  exact (rows_agree hE hE' hN hT hT' h1 (span_of_closures hc hc' hspan) 1).symm

/-- **Nothing else can be let in, if no more is told, and if three demands are enough.** Given is
the claim `ThreeAreEnough`. Conditions: a finite list of questions; two beginnings with the same
step, the second with all groups of the first; the three demands are met with the second; one thing
can be in more than one way already with the first; and each way of one thing that can come about
with the second is made, by sums and factors, of ways that can come about with the first. Then for
any number of things what can come about is the same with both, the rim counted in. -/
theorem nothing_else_of (h : ThreeAreEnough) : ∀ (Q : Type) [Fintype Q] (W W' : Beginning Q),
    W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) → MoreThanOneWay W →
      (∀ i, AsksOfAny W' i) →
        (∀ v, CanComeAbout W' 1 v → v ∈ Submodule.span ℝ {w | CanComeAbout W 1 w}) →
          ∀ n, closure {w | CanComeAbout W' n w} = closure {w | CanComeAbout W n w} := by
  intro Q _ W W' hs hG hm d' hspan n
  have hsub : ∀ n, {w : Row Q n | CanComeAbout W n w} ⊆ {w | CanComeAbout W' n w} :=
    fun n w hw => still_comes_about hs hG hw
  obtain ⟨N, hN, E, hE, hT, hc⟩ := h Q W (asks_of_fewer hs hG d') hm
  obtain ⟨v, w, hv, hw, hvw⟩ := hm
  obtain ⟨N', -, E', hE', hT', hc'⟩ := h Q W' d' ⟨v, w, hsub 1 hv, hsub 1 hw, hvw⟩
  rw [hs] at hT'
  have h1 : quantumWays E ⊆ quantumWays E' := ways_of_rows (by
    rw [← hc, ← hc']
    exact closure_mono (hsub 1))
  rw [hc, hc']
  exact (rows_agree hE hE' hN hT hT' h1 (span_of_closures (hc 1) (hc' 1) hspan) n).symm

/-- **Nothing else can be let in, if the list was tidy, and if three demands are enough.** Given is
the claim `ThreeAreEnough`. Conditions: a finite list of questions, one at least; two beginnings
with the same step, the second with all groups of the first; the three demands are met with the
second; and each question asks for something of its own already with the first, that is, two ways of
one thing that can come about with the first differ in this question alone. Then for any number of
things what can come about is the same with both, the rim counted in. -/
theorem nothing_else_if_tidy_of (h : ThreeAreEnough) : ∀ (Q : Type) [Fintype Q] [Nonempty Q]
    (W W' : Beginning Q), W'.step = W.step → (∀ n, W.groups n ⊆ W'.groups n) →
      (∀ i, AsksOfAny W' i) →
        (∀ q, ∃ v w, CanComeAbout W 1 v ∧ CanComeAbout W 1 w ∧ byItself v q ≠ byItself w q ∧
          ∀ p, p ≠ q → byItself v p = byItself w p) →
            ∀ n, closure {w | CanComeAbout W' n w} = closure {w | CanComeAbout W n w} := by
  intro Q _ hQ W W' hs hG d' htidy
  have d := asks_of_fewer hs hG d'
  obtain ⟨q⟩ := hQ
  have : Nonempty Q := ⟨q⟩
  obtain ⟨v, w, hv, hw, hne, -⟩ := htidy q
  refine nothing_else_of h Q W W' hs hG ⟨v, w, hv, hw, fun e => hne (by rw [e])⟩ d' fun x hx => ?_
  have h1 : steadySums Q ≤ Submodule.span ℝ (oneWays W) :=
    Gather.ways_span (fun x hx => (chances_oneWays (d 0) hx).add_up) fun q => by
      obtain ⟨v, w, hv, hw, h2, h3⟩ := htidy q
      exact ⟨_, byItself_mem hv, _, byItself_mem hw, h2, h3⟩
  have h2 : byItself x ∈ steadySums Q := waySpan_steady (d' 0)
    (Submodule.subset_span (byItself_mem hx))
  have h3 : Submodule.span ℝ (oneWays W) ≤
      (Submodule.span ℝ {w : Row Q 1 | CanComeAbout W 1 w}).comap
        ({ toFun := rowOfOne, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          Way Q →ₗ[ℝ] Row Q 1) :=
    Submodule.span_le.mpr fun y hy => Submodule.subset_span hy
  have h4 := h3 (h1 h2)
  change rowOfOne (byItself x) ∈ Submodule.span ℝ {w : Row Q 1 | CanComeAbout W 1 w} at h4
  rwa [row_byItself] at h4

end HalfATrade
