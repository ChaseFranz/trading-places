import TradingPlaces.Proof.ThreeDemandsJustBack

/-!
# Three demands: just these beginnings (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is *just these* in step 12 of the argument by hand (a note that is not here).

What is proved here, in plain words:

* `exists_full_part`: a list of questions that tells all holds a full list: some of its questions
  are enough, and none of these is told by the others.
* `each_list_has_its_things`: for each list of questions that tells all, for quantum things with two
  levels or more, there are things that can be together in all the ways of so many quantum things
  and in no other, for which a step is half the trade, and which meet the three demands.
* `each_number_of_levels_begins`: so there are such things for each number of levels from two on,
  with a full list of questions. This is the second half of the claim `JustTheseBeginnings`.
* `just_these_beginnings_of`: the claim `JustTheseBeginnings`, **if the claim `ThreeAreEnough` is
  given.**
-/

namespace HalfATrade

open Matrix Levels AnyNumber
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

namespace Three

/-- A full list tells all. -/
theorem tellsAll_of_full (hE : FullList E) : TellsAll E := ⟨hE.not_below, hE.enough⟩

/-- **A list that tells all holds a full list.** Conditions: the list tells all, and there is one
level at least. Then there is a set of its questions that is a full list. -/
theorem exists_full_part (hE : TellsAll E) (hN : 1 ≤ N) :
    ∃ S : Set Q, FullList fun q : S => E q := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 : LinearIndepOn ℂ (withOne E) {none} :=
    LinearIndepOn.singleton (by simp [withOne])
  obtain ⟨b, -, hsb, hspan, hb⟩ := exists_linearIndepOn_extension h1 (Set.subset_univ _)
  have hnone : (none : Option Q) ∈ b := hsb rfl
  let S : Set Q := {q | some q ∈ b}
  let φ : Option S → b := fun o => o.elim ⟨none, hnone⟩ fun q => ⟨some q.1, q.2⟩
  have hφ : withOne (fun q : S => E q) = (fun x : b => withOne E x) ∘ φ := by
    funext o
    cases o <;> rfl
  have hinj : Function.Injective φ := by
    rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd (congrArg Subtype.val h) (by simp [φ])
    · exact absurd (congrArg Subtype.val h) (by simp [φ])
    · have h2 : (some p.1 : Option Q) = some q.1 := congrArg Subtype.val h
      rw [Subtype.ext (Option.some.inj h2)]
  have hsurj : Function.Surjective φ := by
    rintro ⟨_ | q, hq⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨q, hq⟩, rfl⟩
  refine ⟨S, fun q => hE.not_below q, ?_, ?_⟩
  · rw [hφ]
    exact LinearIndependent.comp hb φ hinj
  · rw [hφ, hsurj.range_comp]
    refine hE.enough.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨o, rfl⟩
    have h2 := hspan ⟨o, Set.mem_univ o, rfl⟩
    rwa [Set.image_eq_range] at h2

/-- For two levels or more this full list has a question. -/
theorem part_nonempty {S : Set Q} (hS : FullList fun q : S => E q) (hN : 2 ≤ N) : Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  let _ : Fintype S := Fintype.ofIsEmpty
  have h1 := hS.card_add_one
  rw [Fintype.card_of_isEmpty, Fintype.card_fin] at h1
  have h2 : 2 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  omega

/-- **The table of two tells the matrix,** if the list tells all, the matrices are Hermitian and
there are two levels or more. -/
theorem pair_tells (hE : TellsAll E) (hN : 2 ≤ N) {R R' : PairMat N} (hR : R.IsHermitian)
    (hR' : R'.IsHermitian) (h : table E R = table E R') : R = R' := by
  obtain ⟨S, hS⟩ := exists_full_part hE (by omega)
  have := part_nonempty hS hN
  refine pair_table_tells hS hR hR' ?_
  funext p a q b
  exact congrFun (congrFun (congrFun (congrFun h p.1) a) q.1) b

/-- **There is such a step,** for each list that tells all, if there are two levels or more: a
linear map of all tables of two that does half the trade to the table of each Hermitian matrix. -/
theorem exists_step_of_tells (hE : TellsAll E) (hN : 2 ≤ N) :
    ∃ T : Both Q →ₗ[ℝ] Both Q, StepIsHalfTheTrade E T := by
  let V := selfAdjoint.submodule ℝ (PairMat N)
  let t : V →ₗ[ℝ] Both Q := (Gather.tableMap E).comp V.subtype
  have ht : LinearMap.ker t = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    rintro ⟨R, hR⟩ ⟨S, hS⟩ h
    exact Subtype.ext (pair_tells hE hN hR hS h)
  obtain ⟨g, hg⟩ := t.exists_leftInverse_of_injective ht
  refine ⟨((Gather.tableMap E).comp (Gather.turnMap N)).comp (V.subtype.comp g), fun R hR => ?_⟩
  have h1 : g (table E R) = ⟨R, hR⟩ := LinearMap.congr_fun hg ⟨R, hR⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1]
  rfl

/-- There are two density matrices that the list tells apart, if it tells all and there are two
levels or more. -/
theorem two_ways (hE : TellsAll E) (hN : 2 ≤ N) : ∃ r s : Matrix (Fin N) (Fin N) ℂ,
    Density r ∧ Density s ∧ chances E r ≠ chances E s := by
  obtain ⟨S, hS⟩ := exists_full_part hE (by omega)
  obtain ⟨q⟩ := part_nonempty hS hN
  obtain ⟨r, s, hr, hs, h1, -⟩ := differ_in_one hS q
  exact ⟨r, s, hr, hs, fun h => h1 (congrFun h q.1)⟩

end Three

open Three

/-! ## All the ways of quantum things -/

/-- **Each list has its things.** Conditions: a list of questions for quantum things with `N` levels
that tells all, and `N` is two or more. Then there are things that begin in some groups and have a
step of two such that the three demands are met, a thing can be in more than one way, a step is half
the trade, and for each `n` what can come about for `n` of them are just the ways in which `n` such
quantum things can be together. -/
theorem each_list_has_its_things (hE : TellsAll E) (hN : 2 ≤ N) :
    ∃ W : Beginning Q, (∀ i, AsksOfAny W i) ∧ MoreThanOneWay W ∧ StepIsHalfTheTrade E W.step ∧
      ∀ n, {w | CanComeAbout W n w} = quantumRows E n := by
  obtain ⟨T, hT⟩ := exists_step_of_tells hE hN
  obtain ⟨r, s, hr, hs, hrs⟩ := two_ways hE hN
  let W : Beginning Q := ⟨quantumRows E, T⟩
  refine ⟨W, quantum_beginnings_meet_the_three hE.not_below hT fun _ => subset_rfl, ?_, hT, ?_⟩
  · refine ⟨rowOfOne (chances E r), rowOfOne (chances E s), .there ?_, .there ?_, fun h => ?_⟩
    · exact ⟨ofOne r, ofOne_density.mpr hr, table_ofOne E r⟩
    · exact ⟨ofOne s, ofOne_density.mpr hs, table_ofOne E s⟩
    · exact hrs (rowOfOne_injective h)
  · intro n
    apply Set.Subset.antisymm
    · exact fun w hw => quantum_of_what_can_come hE.not_below hT (fun _ => subset_rfl) hw
    · exact fun w hw => .there hw

/-- **Each number of levels.** For each `N` from two on there are a full list of questions for
quantum things with `N` levels and things that begin in some groups and have a step of two, such
that the three demands are met, a thing can be in more than one way, a step is half the trade, and
for each `n` what can come about for `n` of them are just the ways in which `n` such quantum things
can be together. (This is the second half of `JustTheseBeginnings`. It takes nothing for
granted.) -/
theorem each_number_of_levels_begins : ∀ N, 2 ≤ N →
    ∃ E : Fin (N * N - 1) → Matrix (Fin N) (Fin N) ℂ, FullList E ∧
      ∃ W : Beginning (Fin (N * N - 1)), (∀ i, AsksOfAny W i) ∧ MoreThanOneWay W ∧
        StepIsHalfTheTrade E W.step ∧ ∀ n, {w | CanComeAbout W n w} = quantumRows E n := by
  intro N hN
  have h := exists_fullList N (by omega)
  rw [sq] at h
  obtain ⟨E, hE, -⟩ := h
  exact ⟨E, hE, each_list_has_its_things (tellsAll_of_full hE) hN⟩

/-! ## Just these -/

/-- **Just these, if three demands are enough.** Given is the claim `ThreeAreEnough`. Then for each
finite list of questions, each beginning and each step of two: the three demands are met and a thing
can be in more than one way, if and only if there are a number `N`, two or more, and a list of
questions for quantum things with `N` levels that tells all, such that a step is half the trade, all
groups that are there at the beginning are in ways in which so many of these quantum things can be
together, and a thing can be in more than one way. And for each `N` from two on there are a full
list of questions and such things that can be together in all these ways. -/
theorem just_these_beginnings_of (h : ThreeAreEnough) : JustTheseBeginnings := by
  refine ⟨fun Q _ W => ⟨?_, ?_⟩, each_number_of_levels_begins⟩
  · rintro ⟨d, hm⟩
    obtain ⟨N, hN, E, hE, hT, hc⟩ := h Q W d hm
    exact ⟨N, hN, E, hE, hT, fun n w hw => (hc n).subset (subset_closure (.there hw)), hm⟩
  · rintro ⟨N, -, E, hE, hT, hG, hm⟩
    exact ⟨quantum_beginnings_meet_the_three hE.not_below hT hG, hm⟩

end HalfATrade
