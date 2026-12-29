import TradingPlaces.Proof.FourDemandsSeveral
import TradingPlaces.Proof.FourDemandsSeveralSpan

/-!
# Four demands: things of things are things, without claim O (part 5, claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

The argument by hand (a note that is not here) takes claim O of part 4 for claim W: *everything* comes about, so there
are two ways of the whole that differ in one question alone. But so much is not needed.

What is proved here, in plain words:

* `things_of_things_are_things` (claim W, `SeveralAreAThing`), **with nothing taken as given**: it
  rests on claim S, which is proved (part one, `four_demands_are_enough`), and not on claim O.
* `several_half_traded_free`: the same, and what kind of thing it is: `n` things with `N` levels
  each, taken as one, are a quantum thing with `N ^ n` levels, half traded, asked the full list of
  the questions side by side. (Whether all ways of such a thing come about, the rim counted in, is
  claim T, and that does need claim O.)
* `differ_in_one_question`: if a kind of thing with finitely many questions, one at least, has ways
  whose chances add up to one, and each question asks for something of its own, then for each
  question to `n` of the things taken as one there are two ways that come about for the `n` and that
  differ in this question alone. (Nothing is asked of the step.)

The way: write a way of one thing as the list of its chances of yes, with a one before it for *not
asked*. As each question asks for something of its own, such lists make up all lists of numbers by
sums and multiples (`lists_enough`). So the products of `n` such lists make up all tables for `n`
things (`products_enough_of`), and among these the table that is nought but at one question to the
whole. Its entry at *nobody asked* is nought, too, so in the sum that makes it the plus and the
minus weigh the same. Gather what has a plus by a toss, and what has a minus by another: these are
two ways of the whole that come about and differ in this one question alone (`two_sides`).
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several

namespace Several

section Yes

variable {Q : Type*} {n : ℕ}

/-- The chances of yes of one thing, with a one before them for *not asked*. -/
def yesOrOne (x : Way Q) : Option Q → ℝ := fun u => u.elim 1 fun q => x q true

/-- **Things that are each on their own:** how likely it is that each one who is asked says yes is
the product of the single chances of yes. The chances of each one add up to one for each question.
-/
theorem allSayYes_apart [Nonempty Q] {x : Fin n → Way Q}
    (hx : ∀ i q, x i q true + x i q false = 1) (o : Fin n → Option Q) :
    allSayYes (allApart x) o = ∏ i, yesOrOne (x i) (o i) := by
  have h1 : allSayYes (allApart x) o = ∑ a : Fin n → Bool, ∏ i,
      if (o i).isSome → a i = true then x i ((o i).getD (Classical.arbitrary Q)) (a i) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.prod_ite_zero]
    split_ifs <;> rfl
  rw [h1, ← Fintype.prod_sum fun i b =>
    if (o i).isSome → b = true then x i ((o i).getD (Classical.arbitrary Q)) b else 0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  rcases o i with _ | q
  · simpa [yesOrOne] using hx i (Classical.arbitrary Q)
  · simp [yesOrOne]

/-- How likely it is that each one who is asked says yes, for each choice of who is asked what, as a
rule that goes along with sums and multiples. -/
noncomputable def yesRule (Q : Type*) [Nonempty Q] (n : ℕ) :
    Row Q n →ₗ[ℝ] ((Fin n → Option Q) → ℝ) where
  toFun w o := allSayYes w o
  map_add' w v := by
    funext o
    simp only [allSayYes, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c w := by
    funext o
    simp only [allSayYes, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rfl
    · rw [mul_zero]

theorem yesRule_apply [Nonempty Q] (w : Row Q n) (o : Fin n → Option Q) :
    yesRule Q n w o = allSayYes w o := rfl

/-- **The lists of one thing make up all lists.** Finitely many questions, one at least; in each way
of one thing the chances of yes and of no add up to one; and each question asks for something of its
own. Then the chances of yes, with a one before them, make up all lists of numbers by sums and
multiples, if one runs through all ways of one thing. -/
theorem lists_enough [Fintype Q] [Nonempty Q] {K : KindOfThing Q}
    (hc : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1) (h1 : Asks K 1) :
    Submodule.span ℝ (yesOrOne '' K.ways) = ⊤ := by
  classical
  have hsome : ∀ q, (Pi.single (some q) 1 : Option Q → ℝ) ∈
      Submodule.span ℝ (yesOrOne '' K.ways) := by
    intro q
    obtain ⟨x, hx, y, hy, hxy, h2⟩ := h1 q
    have a1 : x q true - y q true ≠ 0 := by
      intro h
      refine hxy (funext fun a => ?_)
      cases a
      · linarith [hc x hx q, hc y hy q]
      · linarith
    have a2 : (Pi.single (some q) 1 : Option Q → ℝ) =
        (x q true - y q true)⁻¹ • (yesOrOne x - yesOrOne y) := by
      funext o
      rcases o with _ | p
      · simp [yesOrOne]
      · by_cases hpq : p = q
        · subst hpq
          simp [yesOrOne, inv_mul_cancel₀ a1]
        · have a3 : (some p : Option Q) ≠ some q := fun h => hpq (Option.some.inj h)
          simp [yesOrOne, h2 p hpq, a3]
    rw [a2]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      (Submodule.subset_span ⟨y, hy, rfl⟩))
  rw [eq_top_iff]
  intro z _
  obtain ⟨x, hx, -⟩ := h1 (Classical.arbitrary Q)
  have a1 : z = z none • yesOrOne x +
      ∑ p, (z (some p) - z none * x p true) • (Pi.single (some p) 1 : Option Q → ℝ) := by
    funext o
    rcases o with _ | p
    · simp [yesOrOne]
    · simp [yesOrOne, Finset.sum_apply, Pi.single_apply]
  rw [a1]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩))
    (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hsome p))

/-- **Two ways of the whole that differ in one question alone.** Take a kind of thing with finitely
many questions, one at least. In each way of one thing the chances of yes and of no add up to one,
and each question asks for something of its own (the demand 1). Then for each number `n` and for
each question to `n` of the things taken as one there are two ways that can come about for the `n`
things and that, if the things are taken as one, differ in this question and in no other. -/
theorem differ_in_one_question [Fintype Q] [Nonempty Q] {K : KindOfThing Q}
    (hc : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1) (h1 : Asks K 1) (o : OfSeveral Q n) :
    ∃ w v : Row Q n, ComesAbout K n w ∧ ComesAbout K n v ∧ severalAsOne w o ≠ severalAsOne v o ∧
      ∀ p, p ≠ o → severalAsOne w p = severalAsOne v p := by
  classical
  -- what things that are each on their own say, and what tosses make of it
  let P : Set ((Fin n → Option Q) → ℝ) :=
    productRule (Fin n) (Option Q) '' {f | ∀ i, f i ∈ yesOrOne '' K.ways}
  have hP : convexHull ℝ P ⊆ yesRule Q n '' {w | ComesAbout K n w} := by
    refine convexHull_min ?_ ((convex_comesAbout K n).linear_image (yesRule Q n))
    rintro _ ⟨f, hf, rfl⟩
    choose x hx hxf using hf
    refine ⟨allApart x, .apart x hx, funext fun u => ?_⟩
    rw [yesRule_apply, allSayYes_apart fun i => hc _ (hx i), productRule_apply]
    exact Finset.prod_congr rfl fun i _ => congrFun (hxf i) (u i)
  let φ : ((Fin n → Option Q) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj fun _ => none
  have hφ : ∀ z ∈ convexHull ℝ P, φ z = 1 := by
    refine fun z hz => convexHull_min (t := {z | φ z = 1}) ?_ (convex_hyperplane φ.isLinear 1) hz
    rintro _ ⟨f, hf, rfl⟩
    change ∏ i, f i none = 1
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨x, -, h⟩ := hf i
    rw [← h]
    rfl
  -- the table that is nought but at the question `o`
  have hd : (Pi.single o.1 1 : (Fin n → Option Q) → ℝ) ∈ Submodule.span ℝ (convexHull ℝ P) := by
    rw [← single_product]
    exact Submodule.span_mono (subset_convexHull ℝ P) (products_enough_of (lists_enough hc h1) _)
  have h0 : φ (Pi.single o.1 1) = 0 := by
    change (Pi.single o.1 1 : (Fin n → Option Q) → ℝ) (fun _ => none) = 0
    refine Pi.single_eq_of_ne (fun h => ?_) _
    obtain ⟨i, hi⟩ := o.2
    exact hi (congrFun h i).symm
  have hne : (Pi.single o.1 1 : (Fin n → Option Q) → ℝ) ≠ 0 := fun h => by
    have h2 := congrFun h o.1
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  obtain ⟨a, ha, z, hz, z', hz', h2⟩ := two_sides (convex_convexHull ℝ P) φ hφ hd h0 hne
  obtain ⟨w, hw, rfl⟩ := hP hz
  obtain ⟨v, hv, rfl⟩ := hP hz'
  have h3 : ∀ u, (Pi.single o.1 1 : (Fin n → Option Q) → ℝ) u =
      a * (allSayYes w u - allSayYes v u) := fun u => congrFun h2 u
  refine ⟨w, v, hw, hv, fun h => ?_, fun p hp => ?_⟩
  · have h4 : allSayYes w o.1 = allSayYes v o.1 := congrFun h true
    have h5 := h3 o.1
    rw [h4, sub_self, mul_zero, Pi.single_eq_same] at h5
    exact one_ne_zero h5
  · have h4 := h3 p.1
    rw [Pi.single_eq_of_ne fun h => hp (Subtype.ext h)] at h4
    have h5 : allSayYes w p.1 = allSayYes v p.1 := by
      rcases mul_eq_zero.mp h4.symm with h6 | h6
      · exact absurd h6 ha.ne'
      · linarith
    funext b
    cases b
    · exact congrArg (1 - ·) h5
    · exact h5

end Yes

end Several

/-! ## Claim W, with nothing taken as given -/

/-- **Several quantum things, taken as one, are a quantum thing.** Take a full and finite list `E`
of questions, one at least, for quantum things with `N` levels, and a kind of thing that is half
traded as these are, in which each question asks for something of its own. Then for each number `n`
there is a kind of thing whose ways are just what can come about for `n` of the things, taken as
one. It is a quantum thing with `N ^ n` levels, half traded, asked the full list `severalList E n`,
and it meets the four demands. -/
theorem several_of_half_traded {Q : Type} [Fintype Q] [Nonempty Q] {N : ℕ}
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) {K : KindOfThing Q}
    (hK : HalfTradedAs E K) (h1 : Asks K 1) (n : ℕ) : ∃ K' : KindOfThing (OfSeveral Q n),
      K'.ways = severalAsOne '' {w | ComesAbout K n w} ∧ HalfTradedAs (severalList E n) K' ∧
        ∀ i, Asks K' i := by
  have hF := fullList_severalList hE n
  obtain ⟨T, hT⟩ := exists_step hF
  have h3 : HalfTradedAs (severalList E n) ⟨severalAsOne '' {w | ComesAbout K n w}, T⟩ := by
    refine ⟨?_, hT⟩
    rintro _ ⟨w, hw, rfl⟩
    exact several_mem (quantum_of_what_comes_about hE hK hw)
  refine ⟨_, rfl, h3, demands_of_quantum hF h3 fun o => ?_⟩
  have hc : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1 := by
    intro x hx q
    obtain ⟨r, hr, rfl⟩ := hK.1 hx
    exact (chances_of_one hE hr).add_up q
  obtain ⟨w, v, hw, hv, h4, h5⟩ := differ_in_one_question hc h1 o
  exact ⟨_, ⟨w, hw, rfl⟩, _, ⟨v, hv, rfl⟩, h4, h5⟩

/-- **Several quantum things, half traded, with nothing taken as given.** Take any kind of thing
with a finite list of questions, one at least, that meets the four demands. Then there are a number
`N` of levels, two or more, and a full list `E` of questions such that the things are quantum
things, half traded, and for each number `n` (nought, too) there is a kind of thing whose ways are
just what can come about for `n` of the things, taken as one, such that: it is a quantum thing with
`N ^ n` levels, half traded, that is asked the full list `severalList E n`; and it meets the four
demands. -/
theorem several_half_traded_free :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
        ∀ n, FullList (severalList E n) ∧ ∃ K' : KindOfThing (OfSeveral Q n),
          K'.ways = severalAsOne '' {w | ComesAbout K n w} ∧
            HalfTradedAs (severalList E n) K' ∧ ∀ i, Asks K' i := by
  intro Q _ _ K hK
  obtain ⟨N, hN, E, hE, h1⟩ := four_demands_are_enough Q K hK
  exact ⟨N, hN, E, hE, h1, fun n =>
    ⟨fullList_severalList hE n, several_of_half_traded hE h1 (hK 1) n⟩⟩

/-- **W. Things of things are things, with nothing taken as given.** Take any kind of thing with a
finite list of questions, one at least, that meets the four demands. Take any number of the things
as one, one at least, in the ways that can come about by steps of any two, by tosses, and by asking
some of the things. What the whole can be asked is a question each for some of them, one at least,
and yes stands for: each one who is asked says yes. Then this is again a kind of thing that meets
the four demands, with a step of its own. -/
theorem things_of_things_are_things : SeveralAreAThing := by
  intro Q _ _ K hK n _
  obtain ⟨N, -, E, -, -, h1⟩ := several_half_traded_free Q K hK
  obtain ⟨-, K', h2, -, h3⟩ := h1 n
  exact ⟨K', h2, h3⟩

end HalfATrade
