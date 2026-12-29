import TradingPlaces.Proof.ThreeDemandsNames
import TradingPlaces.Proof.ThreeDemandsNoneEach
import TradingPlaces.Proof.AnyNumberSettled

/-!
# Three demands: just when yes and no are only names (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

**What is proved here,** beyond the claim in `ThreeDemandsNames.lean`:

* `names_iff_two_even`: let what can come about for one thing be just what one quantum thing can be,
  asked a list that tells all, the rim counted in, and let a thing be in more than one way. Then yes
  and no are only names if and only if there are two levels and yes and no share each question
  evenly (the matrix of each question has half the number of levels for its trace).
* `three_questions_at_least`: there are three questions at least then.
* `names_can_be_only_names`: there is a beginning with three questions for which all that the claim
  takes for granted holds: the three demands are met, a thing can be in more than one way, yes and
  no are only names, and what can come about is what quantum bits can be. So the claim is not empty.

**The way, in plain words.** The matrix `r + r'` of `ThreeDemandsNames.lean` has with two levels
just ones on its diagonal, for they are one at least and their sum is two. So `r'` has nought at the
place of the level in which `r` is, and as it is not below nought, it has noughts in this whole row.
So `r + r'` is the matrix one, and its trace with the matrix of a question is the trace of this
matrix.
-/

namespace HalfATrade

open AnyNumber Gather Matrix Levels
open scoped ComplexOrder

/-- **Yes and no are only names.** Whatever can come about for one thing, the same with yes and no
changed over in all answers can come about as well, or something as near to it as one likes. (These
are the words that stand in `NamesLeaveTwoLevels`.) -/
def OnlyNamesFor {Q : Type*} (W : Beginning Q) : Prop :=
  ∀ w : Row Q 1, CanComeAbout W 1 w →
    (fun x a => w x fun i => !a i) ∈ closure {v : Row Q 1 | CanComeAbout W 1 v}

namespace Three.LeftOut

variable {Q : Type*} {N : ℕ}

/-- **With two levels the two add up to the matrix one.** Let a list of questions for quantum things
with two levels tell all, and for each density matrix let there be one that gives the same chances
with yes and no changed over. Then the matrix of each question has the trace one. -/
theorem shared_evenly {E : Q → Matrix (Fin 2) (Fin 2) ℂ} (hE : TellsAll E) (h : ∀ r, Density r →
    ∃ r', Density r' ∧ ∀ q a, chances E r' q a = chances E r q !a) (q : Q) : (E q).trace = 1 := by
  let e : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i => Matrix.diagonal (Pi.single i 1)
  have he : ∀ i, Density (e i) := density_level
  choose r hr hyes using fun i => h (e i) (he i)
  have key : e 0 + r 0 = e 1 + r 1 := same_sum hE (he 0) (hr 0) (he 1) (hr 1) (hyes 0) (hyes 1)
  -- the numbers on the diagonal
  have k0 := congrFun (congrFun key 0) 0
  have k1 := congrFun (congrFun key 1) 1
  have t0 := (hr 0).trace_one
  have t1 := (hr 1).trace_one
  rw [Matrix.trace_fin_two] at t0 t1
  simp only [e, Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.single_eq_same, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, zero_add] at k0 k1
  have n0 := (hr 0).not_below.diag_nonneg (i := 0)
  have n1 := (hr 1).not_below.diag_nonneg (i := 1)
  have z0 : r 0 0 0 = 0 := by
    have a1 : r 0 0 0 + r 1 1 1 = 0 := by linear_combination (t0 + t1 + k0 - k1) / 2
    exact ((add_eq_zero_iff_of_nonneg n0 n1).mp a1).1
  -- so what is missing to the level is the other level
  have z : r 0 * e 0 = 0 := by
    refine PairsCanBe.mul_eq_zero_of_trace (hr 0).not_below (he 0).not_below ?_
    simp [e, Matrix.trace_fin_two, z0]
  have z1 : r 0 1 0 = 0 := by
    have a1 := congrFun (congrFun z 1) 0
    simpa [e, Matrix.mul_diagonal] using a1
  have z2 : r 0 0 1 = 0 := by
    have a1 := (hr 0).not_below.isHermitian.apply 0 1
    rw [z1, star_zero] at a1
    exact a1.symm
  have z3 : r 0 1 1 = 1 := by rw [z0, zero_add] at t0; exact t0
  have h1 : e 0 + r 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, z0, z1, z2, z3]
  have h2 := (told_by_chance hE (he 0)).add_up q
  rw [← Matrix.one_mul (E q), ← h1, Matrix.add_mul, Matrix.trace_add, trace_yes hE (he 0),
    trace_yes hE (hr 0), hyes]
  exact_mod_cast h2

/-- **With two levels and even questions** the density matrix that is missing to the matrix one
gives the same chances with yes and no changed over. -/
theorem other_of_even {E : Q → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ q, (E q).trace = 1)
    {r : Matrix (Fin 2) (Fin 2) ℂ} (hr : Density r) : Density (1 - r) ∧
      ∀ q a, chances E (1 - r) q a = chances E r q !a := by
  refine ⟨⟨hr.one_sub, ?_⟩, fun q a => ?_⟩
  · rw [Matrix.trace_sub, Matrix.trace_one, hr.trace_one, Fintype.card_fin]
    norm_num
  · have h1 : (answer E q a).trace = 1 := by
      cases a
      · simp only [answer]
        rw [Matrix.trace_sub, Matrix.trace_one, ht, Fintype.card_fin]
        norm_num
      · exact ht q
    have h2 : r * answer E q (!a) = r - r * answer E q a := by
      cases a <;> simp [answer, Matrix.mul_sub]
    simp only [chances]
    rw [h2, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, h1, hr.trace_one]

/-- **At least as many questions as a full list has.** A finite list of questions for quantum things
with `N` levels that tells all has `N` times `N` less one questions, or more. -/
theorem questions_at_least [Fintype Q] {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : TellsAll E) :
    N ^ 2 ≤ Fintype.card Q + 1 := by
  have h1 := finrank_range_le_card (R := ℂ) (withOne E)
  rw [Set.finrank, eq_top_iff.mpr hE.enough, finrank_top, Module.finrank_matrix,
    Fintype.card_option] at h1
  simpa [sq] using h1

end Three.LeftOut

open Three.LeftOut

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}

/-- **Just when yes and no are only names.** Let a thing be in more than one way, and let what can
come about for one thing come as near as one likes to each way of one quantum thing with `N` levels,
asked a list that tells all, and to no other. Then yes and no are only names if and only if there
are two levels and the matrix of each question has the trace one, that is, if yes and no share each
question evenly. (The three demands are not needed for this.) -/
theorem names_iff_two_even (hmore : MoreThanOneWay W) (hE : TellsAll E)
    (h1 : closure {w | CanComeAbout W 1 w} = quantumRows E 1) :
    OnlyNamesFor W ↔ N = 2 ∧ ∀ q, (E q).trace = 1 := by
  constructor
  · intro h
    obtain rfl := two_levels_of_names hmore h hE h1
    exact ⟨rfl, shared_evenly hE (other_of_names h h1)⟩
  · rintro ⟨rfl, ht⟩ w hw
    rw [h1]
    have h2 : w ∈ quantumRows E 1 := by
      rw [← h1]
      exact subset_closure hw
    obtain ⟨R, hR, rfl⟩ := h2
    obtain ⟨h3, h4⟩ := other_of_even ht (toOne_density.mpr hR)
    refine ⟨ofOne (1 - toOne R), ofOne_density.mpr h3, ?_⟩
    rw [table_ofOne, ← table_toOne]
    funext x a
    exact h4 (x 0) (a 0)

/-- **Three questions at least.** Let a thing be in more than one way, let yes and no be only names,
and let what can come about for one thing come as near as one likes to each way of one quantum thing
with some number of levels, asked a finite list that tells all, and to no other. Then there are
three questions or more. (There can be more, for some may be told by the others.) -/
theorem three_questions_at_least [Fintype Q] (hmore : MoreThanOneWay W) (hnames : OnlyNamesFor W)
    (hE : TellsAll E) (h1 : closure {w | CanComeAbout W 1 w} = quantumRows E 1) :
    3 ≤ Fintype.card Q := by
  obtain rfl := two_levels_of_names hmore hnames hE h1
  have h2 := questions_at_least hE
  omega

/-- **Single quantum things at the beginning.** Take a full and finite list of questions, one at
least, for quantum things with `N` levels. Let there be single things only at the beginning, in all
ways of such a quantum thing, and let a step be half the trade. Then the three demands are met, one
thing can be in more than one way, and what can come about for one thing is just what one quantum
thing can be. -/
theorem single_quantum_things [Fintype Q] [Nonempty Q] (hE : FullList E) :
    (∀ i, AsksOfAny (singles (quantumKind hE)) i) ∧ MoreThanOneWay (singles (quantumKind hE)) ∧
      StepIsHalfTheTrade E (singles (quantumKind hE)).step ∧
        {w | CanComeAbout (singles (quantumKind hE)) 1 w} = quantumRows E 1 := by
  have hK := quantumKind_meets hE
  have hh := quantumKind_half hE
  have h0 : ∀ (n : ℕ) (w : Row Q n), CanComeAbout (singles (quantumKind hE)) n w →
      ComesAbout (quantumKind hE) n w := fun n w hw =>
    comes_about_of_singles (fun m v hv => (chances_of_what_comes_about hE hh hv).add_up) hw
  have h1 : ∀ x ∈ quantumWays E, ChancesOfOne x := by
    rintro _ ⟨r, hr, rfl⟩
    exact chances_of_one hE hr
  have h2 := trade_demands_of_kind (W := singles (quantumKind hE)) (steady_at_first (hK 0)) (hK 1)
    (hK 2) (hK 3) rfl (singles_all fun x hx => steady_of_chances (chances_rowOfOne (h1 x hx)))
  refine ⟨fun i => ?_, ?_, hh.2, ?_⟩
  · fin_cases i
    · exact fun n w hw => chances_of_what_comes_about hE hh (h0 n w hw)
    · exact h2.1
    · exact h2.2
  · obtain ⟨q⟩ := ‹Nonempty Q›
    obtain ⟨x, hx, y, hy, h, -⟩ := quantumWays_differ hE q
    exact ⟨_, _, single_comes_about (K := quantumKind hE) hx,
      single_comes_about (K := quantumKind hE) hy, fun e => h (congrFun (congrArg byItself e) q)⟩
  · refine Set.Subset.antisymm (fun w hw => quantum_of_what_comes_about hE hh (h0 1 w hw)) ?_
    rintro w ⟨R, hR, rfl⟩
    rw [← table_toOne]
    exact single_comes_about (K := quantumKind hE) ⟨toOne R, toOne_density.mpr hR, rfl⟩

/-- **It can be so.** There is a beginning with three questions that meets the three demands, in
which a thing can be in more than one way and yes and no are only names. And there is a full list of
three questions for quantum things with two levels, each shared evenly by yes and no, such that a
step is half the trade, and for each `n` what can come about for `n` of the things comes as near as
one likes to each way of `n` such quantum things and to no other. (The things at the beginning are
single quantum bits. The last part rests on the theorem of part 2 and on claim O of
part 4, which are proved there.) So all that is taken for granted in `NamesLeaveTwoLevels`
can be met. -/
theorem names_can_be_only_names : ∃ W : Beginning (Fin 3), (∀ i, AsksOfAny W i) ∧ MoreThanOneWay W ∧
    OnlyNamesFor W ∧ ∃ E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, FullList E ∧ (∀ q, (E q).trace = 1) ∧
      StepIsHalfTheTrade E W.step ∧ ∀ n, closure {w | CanComeAbout W n w} = quantumRows E n := by
  obtain ⟨E, hE, ht⟩ :
      ∃ E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, FullList E ∧ ∀ q, (E q).trace = 1 := by
    obtain ⟨E, hE, ht⟩ := exists_fullList 2 (by norm_num)
    exact ⟨E, hE, fun q => (ht q).trans (by norm_num)⟩
  obtain ⟨h1, h2, -, h4⟩ := single_quantum_things hE
  have h5 : OnlyNamesFor (singles (quantumKind hE)) := by
    refine (names_iff_two_even h2 ⟨hE.not_below, hE.enough⟩ ?_).mpr ⟨rfl, ht⟩
    rw [h4]
    exact (closed_quantumRows E 1).closure_eq
  obtain ⟨N, -, E', hE', h6, h7⟩ := everything_comes_about_of whatever_else_there_is _
    (quantumKind hE) (quantumKind_meets hE)
  obtain rfl : N = 2 := by
    have h8 := hE'.card_add_one
    simp only [Fintype.card_fin] at h8
    nlinarith
  have h8 : ∀ n, closure {w | CanComeAbout (singles (quantumKind hE)) n w} = quantumRows E' n := by
    intro n
    rw [← h7 n]
    congr 1
    ext w
    have hne : (quantumKind hE).ways.Nonempty := ⟨chances E _, _, density_level 0, rfl⟩
    refine singles_iff hne fun n w hw => ?_
    exact (chances_of_what_comes_about hE (quantumKind_half hE) hw).add_up
  have h9 := (names_iff_two_even h2 ⟨hE'.not_below, hE'.enough⟩ (h8 1)).mp h5
  exact ⟨_, h1, h2, h5, E', hE', h9.2, h6.2, h8⟩

end HalfATrade
