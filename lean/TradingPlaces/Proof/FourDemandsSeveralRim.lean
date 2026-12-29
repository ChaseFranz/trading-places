import TradingPlaces.Proof.FourDemandsSeveralFree
import TradingPlaces.Proof.ThingsEverySizeRim

/-!
# Four demands: several things as one, how many questions, and the rim (part 5, claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

What is proved here, in plain words:

* `card_ofSeveral`: if one thing can be asked `d` questions, then `n` things taken as one can be
  asked `(d + 1) ^ n - 1` questions. `how_many_questions_to_several`: if the questions to one thing are a full
  list for `N` levels, these are the `N ^ n` times `N ^ n` less one questions that a full list for
  `N ^ n` levels must have.
* `several_with_the_rim`: **with claim O of part 4 (`TheListIsEnough`) taken as given**, what
  can come about for `n` of the things taken as one, the rim counted in, are all the ways of one
  quantum thing with `N ^ n` levels. And with the rim, too, it is a kind of thing that meets the
  four demands, with the same step.
* `several_with_the_rim_are_a_thing`: the same in the words of claim W.

The way: the ways of `n` quantum things are a closed and bounded set, and to take the things as one
goes along with nearness. So the rim of what is taken as one is the rim taken as one.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several

/-! ## How many questions -/

section Count

variable {Q : Type*}

/-- What several things can be asked is one of finitely many questions, if this is so for one. -/
noncomputable instance ofSeveralFintype [Finite Q] (n : ℕ) : Fintype (OfSeveral Q n) := by
  classical
  have := Fintype.ofFinite Q
  exact inferInstanceAs (Fintype {o : Fin n → Option Q // ∃ i, o i ≠ none})

/-- If there is a question to one thing, there is a question to one or more things taken as one. -/
instance ofSeveralNonempty [Nonempty Q] (n : ℕ) : Nonempty (OfSeveral Q (n + 1)) :=
  ⟨⟨fun _ => some (Classical.arbitrary Q), 0, Option.some_ne_none _⟩⟩

/-- **How many questions there are to several things taken as one.** If one thing can be asked
finitely many questions, then the questions to `n` of them taken as one, and one more, are as many
as the questions to one thing, and one more, taken `n` times as a factor. (Each of the `n` can be
asked one of the questions, or none. Only that nobody is asked is left out.) -/
theorem card_ofSeveral [Finite Q] (n : ℕ) :
    Nat.card (OfSeveral Q n) + 1 = (Nat.card Q + 1) ^ n := by
  classical
  have := Fintype.ofFinite Q
  let e : Option (OfSeveral Q n) ≃ (Fin n → Option Q) :=
    { toFun := fun u => u.elim (fun _ => none) Subtype.val
      invFun := fun o => if h : ∃ i, o i ≠ none then some ⟨o, h⟩ else none
      left_inv := by
        rintro (_ | o)
        · exact dite_eq_right fun ⟨_, h⟩ => h rfl
        · exact dite_eq_left o.2
      right_inv := by
        intro o
        by_cases h : ∃ i, o i ≠ none
        · simp only [h, dite_true]
          rfl
        · simp only [h, dite_false]
          push Not at h
          exact funext fun i => (h i).symm }
  have h := Nat.card_congr e
  rw [Finite.card_option] at h
  rw [h, Nat.card_fun, Finite.card_option]
  simp

/-- **As many questions as a full list must have.** Let the questions to one thing be a full and
finite list for quantum things with `N` levels. Then the questions to `n` things taken as one are
`N ^ n` times `N ^ n` less one: as many as a full list for `N ^ n` levels has. -/
theorem how_many_questions_to_several [Finite Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E)
    (n : ℕ) : Nat.card (OfSeveral Q n) = (N ^ n) ^ 2 - 1 := by
  have := Fintype.ofFinite Q
  have h1 := card_ofSeveral (Q := Q) n
  have h2 := hE.card_add_one
  rw [Fintype.card_fin] at h2
  rw [Nat.card_eq_fintype_card (α := Q), h2] at h1
  rw [← pow_mul, mul_comm n 2, pow_mul, ← h1, Nat.add_sub_cancel]

end Count

/-! ## The rim -/

section Rim

variable {Q : Type*} {n : ℕ}

/-- To take several things as one goes along with nearness. -/
theorem continuous_severalAsOne [Nonempty Q] :
    Continuous (severalAsOne : Row Q n → Way (OfSeveral Q n)) := by
  have h : ∀ o : Fin n → Option Q, Continuous fun w : Row Q n => allSayYes w o := by
    intro o
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs
    · exact (continuous_apply a).comp (continuous_apply _)
    · exact continuous_const
  refine continuous_pi fun o => continuous_pi fun b => ?_
  cases b
  · exact continuous_const.sub (h o.1)
  · exact h o.1

/-- The ways of `n` quantum things are a closed and bounded set. -/
theorem compact_quantumRows {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    IsCompact (quantumRows E n) :=
  isCompact_density.image (continuous_tableOfRow E)

/-- The rim of what is taken as one is the rim taken as one: for a set of rows that, the rim
counted in, is the set of the ways of `n` quantum things. -/
theorem closure_several {Q : Type} [Nonempty Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
    {W : Set (Row Q n)} (h : closure W = quantumRows E n) :
    closure (severalAsOne '' W) = quantumWays (severalList E n) := by
  have h1 : IsCompact (closure W) := by
    rw [h]
    exact compact_quantumRows E n
  rw [← image_closure_of_isCompact h1 continuous_severalAsOne.continuousOn, h, several_quantumRows]

end Rim

/-- **With the rim, several things taken as one are all of a quantum thing.** Given is claim O of
part 4 (`TheListIsEnough`). Take any kind of thing with a finite list of questions, one at
least, that meets the four demands. Then there are a number `N` of levels, two or more, and a full
list `E` of questions such that the things are quantum things, half traded, and for each number `n`:
what can come about for `n` of the things, taken as one, the rim counted in, are just the ways of
one quantum thing with `N ^ n` levels that is asked the full list `severalList E n`. And there is
one step with which both these ways and those without the rim make a kind of thing that is half
traded as such a quantum thing is and that meets the four demands. -/
theorem several_with_the_rim (h : TheListIsEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
        ∀ n, closure (severalAsOne '' {w : Row Q n | ComesAbout K n w}) =
            quantumWays (severalList E n) ∧
          ∃ K' K'' : KindOfThing (OfSeveral Q n), K'.step = K''.step ∧
            (K'.ways = severalAsOne '' {w | ComesAbout K n w} ∧
              HalfTradedAs (severalList E n) K' ∧ ∀ i, Asks K' i) ∧
            K''.ways = closure (severalAsOne '' {w | ComesAbout K n w}) ∧
              HalfTradedAs (severalList E n) K'' ∧ ∀ i, Asks K'' i := by
  intro Q _ _ K hK
  obtain ⟨N, hN, E, hE, h1, h2⟩ := everything_comes_about_of h Q K hK
  refine ⟨N, hN, E, hE, h1, fun n => ?_⟩
  have h3 := closure_several (h2 n)
  obtain ⟨K', h4, h5, h6⟩ := several_of_half_traded hE h1 (hK 1) n
  have hF := fullList_severalList hE n
  let K'' : KindOfThing (OfSeveral Q n) :=
    ⟨closure (severalAsOne '' {w | ComesAbout K n w}), K'.step⟩
  have h7 : HalfTradedAs (severalList E n) K'' := ⟨h3.subset, h5.2⟩
  refine ⟨h3, K', K'', rfl, ⟨h4, h5, h6⟩, rfl, h7, demands_of_quantum hF h7 fun o => ?_⟩
  obtain ⟨x, hx, y, hy, h8⟩ := h6 1 o
  rw [h4] at hx hy
  exact ⟨x, subset_closure hx, y, subset_closure hy, h8⟩

/-- **Things of things are things, with the rim, too.** Given is claim O of part 4
(`TheListIsEnough`). Take any kind of thing with a finite list of questions, one at least, that
meets the four demands, and take any number of the things as one, in the ways that can come about or
to which something that can come about comes as near as one likes. This is again a kind of thing
that meets the four demands, with a step of its own. -/
theorem several_with_the_rim_are_a_thing (h : TheListIsEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) → ∀ n,
      ∃ K' : KindOfThing (OfSeveral Q n),
        K'.ways = closure (severalAsOne '' {w | ComesAbout K n w}) ∧ ∀ i, Asks K' i := by
  intro Q _ _ K hK n
  obtain ⟨N, -, E, -, -, h1⟩ := several_with_the_rim h Q K hK
  obtain ⟨-, -, K'', -, -, h2, -, h3⟩ := h1 n
  exact ⟨K'', h2, h3⟩

end HalfATrade
