import TradingPlaces.Proof.ThreeDemandsGroups
import TradingPlaces.Proof.FourDemandsSeveralRead

/-!
# Three demands: however the things are grouped (part 5, beside *things of things*)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Take `m` groups of `n` things each. One can let the groups take steps, or the `m * n` single things.
And one can ask the groups, or the single things.

What is proved here, in plain words:

* `however_grouped_with_three_of`: **with the claim `ThreeAreEnough` taken as given,** the groups in
  *things of things* can be taken such that for each `m` this holds: what can come about for `m`
  groups, by steps of groups, by tosses and by asking groups, is the same as what the `m * n` single
  things tell of the groups, if only single things take steps, are tossed and are asked, the rim
  counted in each time. At the beginning the groups are there one by one, so nothing is put in of
  how several groups can be together.

The way: the three demands are met for the groups, so `ThreeAreEnough` can be used once more, now
for the groups. It gives some list of questions for some number of levels. But this list allows the
same ways of one group as the questions side by side do, and the same step is half the trade with
both. So it is the same list, but for a turn (`fixed_up_to_a_turn`).
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped ComplexOrder

namespace Three

section Read

variable {Q : Type} [Nonempty Q] {N m n : ℕ}

/-- What `m * n` quantum things tell of `m` groups of `n` things each are just the ways of `m`
quantum things with `N ^ n` levels that are asked the list for groups. -/
theorem read_quantumRows (E : Q → Matrix (Fin N) (Fin N) ℂ) (m n : ℕ) :
    readWholes m n '' quantumRows E (m * n) = quantumRows (severalList E n) m := by
  ext v
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
    exact ⟨_, density_submatrix _ hR, (readWholes_table E R).symm⟩
  · rintro ⟨R, hR, rfl⟩
    refine ⟨_, ⟨_, density_submatrix (wholesRows N m n) hR, rfl⟩, ?_⟩
    rw [readWholes_table, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

end Read

section OneThing

variable {Q : Type*} {N N' : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
  {E' : Q → Matrix (Fin N') (Fin N') ℂ}

/-- If one thing can be in the same ways with two lists, as a group of one, then the ways of one
quantum thing are the same with both. -/
theorem same_ways_of_rows (h : quantumRows E 1 = quantumRows E' 1) :
    quantumWays E = quantumWays E' := by
  have key : ∀ {N N' : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {E' : Q → Matrix (Fin N') (Fin N') ℂ},
      quantumRows E 1 ⊆ quantumRows E' 1 → quantumWays E ⊆ quantumWays E' := by
    rintro N N' E E' h _ ⟨r, hr, rfl⟩
    have h1 : tableOfRow E (ofOne r) ∈ quantumRows E' 1 := h ⟨_, ofOne_density.mpr hr, rfl⟩
    obtain ⟨s, hs, h2⟩ := byItself_quantum h1
    refine ⟨s, hs, h2.trans ?_⟩
    rw [table_ofOne]
    rfl
  exact (key h.subset).antisymm (key h.symm.subset)

end OneThing

section Grouped

variable {Q : Type} [Nonempty Q] {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {W : Beginning Q}
  {T : Both (OfSeveral Q n) →ₗ[ℝ] Both (OfSeveral Q n)}

/-- What can come about for groups that are there one by one at the beginning, if a step is half the
trade of two groups, is quantum. Conditions: the list tells all about one thing, and what can come
about for `n` of the things are ways of `n` quantum things. -/
theorem quantum_of_groups (hE : TellsAll E) (hT : StepIsHalfTheTrade (severalList E n) T)
    (hc : {w | CanComeAbout W n w} ⊆ quantumRows E n) {m : ℕ} {v : Row (OfSeveral Q n) m}
    (hv : CanComeAbout (groupsOneByOne W n T) m v) : v ∈ quantumRows (severalList E n) m := by
  refine quantum_of_what_can_come (tellsAll_severalList hE n).not_below hT (fun k v hv => ?_) hv
  rcases k with _ | _ | k
  · exact absurd hv (Set.notMem_empty v)
  · obtain ⟨w, hw, h1⟩ := hv
    exact one_group_mem (hc hw) h1
  · exact absurd hv (Set.notMem_empty v)

/-- What can come about for one of these groups, the rim counted in, are all the ways of one quantum
thing with `N ^ n` levels. Conditions: the list tells all about one thing, a step is half the trade
of two groups, and what can come about for `n` of the things, the rim counted in, are all the ways
of `n` quantum things. -/
theorem one_group_closure (hE : TellsAll E) (hT : StepIsHalfTheTrade (severalList E n) T)
    (hc : closure {w | CanComeAbout W n w} = quantumRows E n) :
    closure {v | CanComeAbout (groupsOneByOne W n T) 1 v} = quantumRows (severalList E n) 1 := by
  refine (closure_minimal (fun v hv => quantum_of_groups hE hT (subset_closure.trans hc.subset) hv)
    (closed_quantumRows _ 1)).antisymm fun v hv => ?_
  obtain ⟨w, hw, h1⟩ := mem_of_one_group hv
  have h2 : rowOfOne (severalAsOne w) = v := by
    rw [← h1]
    exact rowOfOne_back v
  have h3 : Continuous fun w : Row Q n => rowOfOne (severalAsOne w) := by
    refine continuous_pi fun x => continuous_pi fun a => ?_
    exact (continuous_apply (a 0)).comp ((continuous_apply (x 0)).comp continuous_severalAsOne)
  have h4 : (fun w : Row Q n => rowOfOne (severalAsOne w)) '' {w | CanComeAbout W n w} ⊆
      {v | CanComeAbout (groupsOneByOne W n T) 1 v} := by
    rintro _ ⟨w, hw, rfl⟩
    exact one_group_there W T hw
  rw [← hc] at hw
  rw [← h2]
  exact closure_mono h4 (image_closure_subset_closure_image h3 ⟨w, hw, rfl⟩)

end Grouped

end Three

open Three

/-- **However they are grouped, the same comes about, if three demands are enough.** Given is the
claim `ThreeAreEnough`. Let the three demands be met, for a finite list of questions, one at least,
and let a thing be in more than one way. Take groups of `n` of the things, `n` one or more. Then
there are a beginning and a step for such groups with this: at the beginning they are there one by
one, in the ways that can come about for `n` of the things; the three demands are met, and a group
can be in more than one way; and for each number `m` what can come about for `m` of the groups by
steps of groups, by tosses and by asking groups, the rim counted in, is just what is told of the
groups by what can come about for the `m * n` single things by steps of single things, by tosses and
by asking single things, the rim counted in. -/
theorem however_grouped_with_three_of (h : ThreeAreEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (W : Beginning Q), (∀ i, AsksOfAny W i) →
      MoreThanOneWay W → ∀ n, 1 ≤ n → ∃ V : Beginning (OfSeveral Q n),
        V.groups 1 = {v | ∃ w, CanComeAbout W n w ∧ byItself v = severalAsOne w} ∧
          (∀ m, m ≠ 1 → V.groups m = ∅) ∧ (∀ i, AsksOfAny V i) ∧ MoreThanOneWay V ∧
            ∀ m, closure {v | CanComeAbout V m v} =
              readWholes m n '' closure {w | CanComeAbout W (m * n) w} := by
  intro Q _ _ W hW hm n hn
  obtain ⟨N, hN, E, hE, -, hc, h1⟩ := groups_are_quantum_of h Q W hW hm
  obtain ⟨hF, ⟨T, hT⟩, h2⟩ := h1 n hn
  obtain ⟨h3, h4⟩ := h2 T hT
  refine ⟨groupsOneByOne W n T, rfl, fun m hm1 => ?_, h3, h4, fun m => ?_⟩
  · rcases m with _ | _ | m
    · rfl
    · exact absurd rfl hm1
    · rfl
  · rw [hc, read_quantumRows]
    obtain ⟨N', hN', E', hE', hT', hc'⟩ := h (OfSeveral Q n) (groupsOneByOne W n T) h3 h4
    have h5 : quantumRows E' 1 = quantumRows (severalList E n) 1 :=
      (hc' 1).symm.trans (one_group_closure hE hT (hc n))
    obtain ⟨-, V, hV, hV', h6⟩ := fixed_up_to_a_turn hE' hF hN' hT' hT (same_ways_of_rows h5)
    rw [hc' m, same_rows hV hV' h6 m]

end HalfATrade
