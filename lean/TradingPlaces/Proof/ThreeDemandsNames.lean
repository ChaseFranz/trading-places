import TradingPlaces.Proof.ThreeDemandsNoneTells

/-!
# Three demands: if yes and no are only names, two levels are left (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The words are in `ThreeDemandsWords.lean` and were saved before any proof was begun. This is the
last point of step 12 of the argument by hand (a note that is not here).

**What is proved here.** `names_leave_two_levels` (`NamesLeaveTwoLevels`): let the three demands be
met, let a thing be in more than one way, and whatever can come about for one thing, let the same
with yes and no changed over come about as well, or something as near to it as one likes. Then the
quantum things that come out have two levels. `two_levels_of_names` says the same with less given:
neither the three demands nor that the list is finite is needed, and what can come about for more
than one thing does not matter.

**The way, in plain words.** Take the density matrix `r` in which the thing is in the level `i` for
sure. By assumption there is a density matrix `r'` that says yes as often as `r` says no. So
`r + r'` says yes and no to each question with the sum one. The list tells all, so `r + r'` is the
same matrix for each level `i`. At its place `i, i` this matrix has the number one of `r` and a
number of `r'` that is not below nought. So each of the `N` numbers on its diagonal is one or more,
and their sum is two. So `N` is two at most. And with one level there would be only one way.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels
open scoped ComplexOrder

namespace Three.LeftOut

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- If a list tells all, then a matrix with the trace nought whose product with the matrix of each
question has the trace nought is nought. -/
theorem eq_zero_of_tells (hE : TellsAll E) {D : Matrix (Fin N) (Fin N) ℂ} (h0 : D.trace = 0)
    (h : ∀ q, (D * E q).trace = 0) : D = 0 := by
  refine eq_of_trace_mul fun M => ?_
  have h1 : Submodule.span ℂ (Set.range (withOne E)) ≤ LinearMap.ker
      ((Matrix.traceLinearMap (Fin N) ℂ ℂ).comp (LinearMap.mulLeft ℂ D)) := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    cases o with
    | none =>
      change (D * 1).trace = 0
      rw [Matrix.mul_one, h0]
    | some q => exact h q
  have h2 : (D * M).trace = 0 := h1 (hE.enough trivial)
  rw [h2, Matrix.zero_mul, Matrix.trace_zero]

/-- One level for sure: this is a density matrix. -/
theorem density_level (i : Fin N) :
    Density (Matrix.diagonal (Pi.single i 1 : Fin N → ℂ)) := by
  refine ⟨Matrix.PosSemidef.diagonal fun j => ?_, by simp [Matrix.trace_diagonal]⟩
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- For the trace with the matrix of a question it is enough to know how likely yes is. -/
theorem trace_yes (hE : TellsAll E) {r : Matrix (Fin N) (Fin N) ℂ} (hr : Density r) (q : Q) :
    (r * E q).trace = (chances E r q true : ℂ) :=
  (ofReal_trace_mul hr.not_below.isHermitian (hE.not_below q true).isHermitian).symm

/-- **The sum of the two is always the same.** Let a list of questions tell all. Let `r'` give the
same chances as `r` with yes and no changed over, and `s'` the same as `s`, all four density
matrices. Then `r + r'` is `s + s'`. -/
theorem same_sum (hE : TellsAll E) {r r' s s' : Matrix (Fin N) (Fin N) ℂ} (hr : Density r)
    (hr' : Density r') (hs : Density s) (hs' : Density s')
    (h : ∀ q a, chances E r' q a = chances E r q !a)
    (h' : ∀ q a, chances E s' q a = chances E s q !a) : r + r' = s + s' := by
  have h1 : ∀ {r r' : Matrix (Fin N) (Fin N) ℂ}, Density r → Density r' →
      (∀ q a, chances E r' q a = chances E r q !a) → ∀ q, ((r + r') * E q).trace = 1 := by
    intro r r' hr hr' h q
    have h2 := (told_by_chance hE hr).add_up q
    rw [Matrix.add_mul, Matrix.trace_add, trace_yes hE hr, trace_yes hE hr', h]
    exact_mod_cast h2
  refine sub_eq_zero.mp (eq_zero_of_tells hE ?_ fun q => ?_)
  · rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, hr.trace_one, hr'.trace_one,
      hs.trace_one, hs'.trace_one, sub_self]
  · rw [Matrix.sub_mul, Matrix.trace_sub, h1 hr hr' h, h1 hs hs' h', sub_self]

/-- **Two levels at most.** Let a list of questions for quantum things with `N` levels tell all, and
for each density matrix let there be one that gives the same chances with yes and no changed over.
Then `N` is two at most. -/
theorem at_most_two (hE : TellsAll E) (h : ∀ r, Density r → ∃ r', Density r' ∧
    ∀ q a, chances E r' q a = chances E r q !a) : N ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  let e : Fin N → Matrix (Fin N) (Fin N) ℂ := fun i => Matrix.diagonal (Pi.single i 1)
  have he : ∀ i, Density (e i) := density_level
  choose r hr hyes using fun i => h (e i) (he i)
  -- the sum of the two is the same for all levels
  have key : ∀ i j, e i + r i = e j + r j := fun i j =>
    same_sum hE (he i) (hr i) (he j) (hr j) (hyes i) (hyes j)
  -- each number on the diagonal is one at least
  have h1 : ∀ i, 1 ≤ ((e ⟨0, hN⟩ + r ⟨0, hN⟩) i i).re := by
    intro i
    rw [key ⟨0, hN⟩ i, Matrix.add_apply, Complex.add_re]
    have h2 : (e i i i).re = 1 := by simp [e]
    have h3 := (Complex.nonneg_iff.mp ((hr i).not_below.diag_nonneg (i := i))).1
    linarith
  have h2 : (e ⟨0, hN⟩ + r ⟨0, hN⟩).trace.re = 2 := by
    rw [Matrix.trace_add, (he _).trace_one, (hr _).trace_one]
    norm_num
  have h3 : (N : ℝ) ≤ 2 := by
    calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
      _ ≤ ∑ i, ((e ⟨0, hN⟩ + r ⟨0, hN⟩) i i).re := Finset.sum_le_sum fun i _ => h1 i
      _ = 2 := by rw [← h2, Matrix.trace, Complex.re_sum]; rfl
  exact_mod_cast h3

/-- With one level, or none, there is one way at most. -/
theorem one_way_only (hN : N < 2) {n : ℕ} {w v : Row Q n} (hw : w ∈ quantumRows E n)
    (hv : v ∈ quantumRows E n) : w = v := by
  obtain ⟨R, hR, rfl⟩ := hw
  obtain ⟨S, hS, rfl⟩ := hv
  have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
  have h1 : ∀ {T : Mat N n}, T.trace = 1 → ∀ k l, T k l = 1 := by
    intro T hT k l
    rw [Subsingleton.elim l k, ← hT, Matrix.trace, Fintype.sum_subsingleton _ k]
    rfl
  congr 1
  ext k l
  rw [h1 hR.trace_one, h1 hS.trace_one]

/-- Yes and no changed over in all answers of one thing. -/
def changedOver (w : Row Q 1) : Row Q 1 := fun x a => w x fun i => !a i

theorem continuous_changedOver : Continuous (changedOver (Q := Q)) :=
  continuous_pi fun x => continuous_pi fun a =>
    (continuous_apply fun i => !a i).comp (continuous_apply x)

/-- If yes and no are only names for one thing, and what can come about for one thing comes as near
as one likes to each way of one quantum thing and to no other, then for each density matrix there is
one that gives the same chances with yes and no changed over. (Nothing is asked of the list.) -/
theorem other_of_names {W : Beginning Q} (hnames : ∀ w : Row Q 1, CanComeAbout W 1 w →
      (fun x a => w x fun i => !a i) ∈ closure {v : Row Q 1 | CanComeAbout W 1 v})
    (h1 : closure {w | CanComeAbout W 1 w} = quantumRows E 1) : ∀ r, Density r → ∃ r', Density r' ∧
      ∀ q a, chances E r' q a = chances E r q !a := by
  intro r hr
  have h2 : Set.MapsTo changedOver (closure {w : Row Q 1 | CanComeAbout W 1 w})
      (closure {w : Row Q 1 | CanComeAbout W 1 w}) := by
    have h3 : Set.MapsTo changedOver {w : Row Q 1 | CanComeAbout W 1 w}
      (closure {w : Row Q 1 | CanComeAbout W 1 w}) := hnames
    have h4 := h3.closure continuous_changedOver
    rwa [closure_closure] at h4
  rw [h1] at h2
  obtain ⟨R, hR, h3⟩ := h2 ⟨ofOne r, ofOne_density.mpr hr, table_ofOne E r⟩
  refine ⟨toOne R, toOne_density.mpr hR, fun q a => ?_⟩
  rw [← table_toOne] at h3
  exact congrFun (congrFun h3 fun _ => q) fun _ => a

/-- **If yes and no are only names, there are two levels,** with less given than in the claim. Let a
thing be in more than one way. Whatever can come about for one thing, let the same with yes and no
changed over come about as well, or something as near to it as one likes. And let what can come
about for one thing come as near as one likes to each way of one quantum thing with `N` levels,
asked a list that tells all, and to no other. Then `N` is two. (The three demands are not needed for
this, nor that the list is finite.) -/
theorem two_levels_of_names {W : Beginning Q} (hmore : MoreThanOneWay W)
    (hnames : ∀ w : Row Q 1, CanComeAbout W 1 w →
      (fun x a => w x fun i => !a i) ∈ closure {v : Row Q 1 | CanComeAbout W 1 v})
    (hE : TellsAll E) (h1 : closure {w | CanComeAbout W 1 w} = quantumRows E 1) : N = 2 := by
  refine le_antisymm (at_most_two hE (other_of_names hnames h1)) ?_
  obtain ⟨v, w, hv, hw, hne⟩ := hmore
  by_contra hN
  refine hne (one_way_only (E := E) (by omega) ?_ ?_)
  · rw [← h1]
    exact subset_closure hv
  · rw [← h1]
    exact subset_closure hw

end Three.LeftOut

/-- **If yes and no are only names, two levels are left.** Let the three demands be met, for a
finite list of questions, and let a thing be in more than one way. Whatever can come about for one
thing, let the same with yes and no changed over come about as well, or something as near to it as
one likes. Take any number `N` of levels and any list of questions for quantum things with `N`
levels that tells all, such that for each `n` what can come about for `n` of the things comes as
near as one likes to each way of `n` such quantum things and to no other. Then `N` is two. -/
theorem names_leave_two_levels : NamesLeaveTwoLevels := fun _ _ _ _ hmore hnames _ _ hE h =>
  Three.LeftOut.two_levels_of_names hmore hnames hE (h 1)

end HalfATrade
