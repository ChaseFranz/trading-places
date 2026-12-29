import TradingPlaces.Proof.FourDemandsSeveralWholes

/-!
# Four demands: however the things are grouped (part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Take `m` wholes of `n` things each. One can let the wholes take steps, or the `m * n` single things.
And one can ask the wholes, or the single things.

What is proved here, in plain words:

* `Several.singly_bijective`: a question to `m` wholes of `n` things each, taken as one, is just a
  question to the `m * n` single things, taken as one: who of them is asked, and what.
* `Several.list_of_groups`: the matrices of these questions are the same, but for the names of the
  rows. (Nothing is taken as given here.)
* `however_grouped`: **with claim O of part 4 (`TheListIsEnough`) taken as given,** what can
  come about for `m` wholes, by steps of wholes, by tosses and by asking wholes, is the same as what
  can come about for the `m * n` single things, by steps of single things, by tosses and by asking
  single things, the rim counted in each time.

The way: the matrix of a question to a whole is a product with one factor for each of its things. So
the matrix of a question to several wholes is a product with one factor for each single thing. And
by claim O both sides are all ways of `m * n` quantum things.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several

namespace Several

section Words

variable {Q : Type*} {m n : ℕ}

/-- Who of the things of a whole is asked what, if the whole is asked `u`, or not asked at all. -/
def whoIsAsked (u : Option (OfSeveral Q n)) : Fin n → Option Q := u.elim (fun _ => none) Subtype.val

/-- **Read for the single things.** There are `m` wholes of `n` things each, and the whole at `j` is
asked `o j`, or not asked at all. This is what each single thing is asked, or not asked at all. The
single things are counted through, whole after whole. -/
def readSingly (o : Fin m → Option (OfSeveral Q n)) : Fin (m * n) → Option Q := fun t =>
  whoIsAsked (o (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2

theorem readSingly_at (o : Fin m → Option (OfSeveral Q n)) (j : Fin m) (i : Fin n) :
    readSingly o (finProdFinEquiv (j, i)) = whoIsAsked (o j) i := by
  rw [readSingly, Equiv.symm_apply_apply]

/-- **A question to `m` wholes of `n` things each, taken as one, read for the single things,** as a
question to the `m * n` single things, taken as one. -/
def singly (o : OfSeveral (OfSeveral Q n) m) : OfSeveral Q (m * n) := by
  refine ⟨readSingly o.1, ?_⟩
  obtain ⟨j, hj⟩ := o.2
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hj
  obtain ⟨i, hi⟩ := p.2
  refine ⟨finProdFinEquiv (j, i), ?_⟩
  rw [readSingly_at, hp]
  exact hi

theorem whoIsAsked_injective : Function.Injective (whoIsAsked (Q := Q) (n := n)) := by
  rintro (_ | p) (_ | q) h
  · rfl
  · obtain ⟨i, hi⟩ := q.2
    exact absurd (congrFun h i).symm hi
  · obtain ⟨i, hi⟩ := p.2
    exact absurd (congrFun h i) hi
  · exact congrArg some (Subtype.ext h)

/-- **Nothing is lost and nothing is doubled:** each question to `m * n` single things, taken as
one, is just one question to `m` wholes of `n` things each, taken as one. -/
theorem singly_bijective : Function.Bijective (singly (Q := Q) (m := m) (n := n)) := by
  classical
  constructor
  · intro o o' h
    refine Subtype.ext (funext fun j => whoIsAsked_injective (funext fun i => ?_))
    have h1 := congrFun (congrArg Subtype.val h) (finProdFinEquiv (j, i))
    change readSingly o.1 _ = readSingly o'.1 _ at h1
    rwa [readSingly_at, readSingly_at] at h1
  · intro p
    let o : Fin m → Option (OfSeveral Q n) := fun j =>
      if h : ∃ i, p.1 (finProdFinEquiv (j, i)) ≠ none then
        some ⟨fun i => p.1 (finProdFinEquiv (j, i)), h⟩ else none
    have ho : ∀ j i, whoIsAsked (o j) i = p.1 (finProdFinEquiv (j, i)) := by
      intro j i
      by_cases h : ∃ i, p.1 (finProdFinEquiv (j, i)) ≠ none
      · simp only [o, h, dite_true]
        rfl
      · simp only [o, h, dite_false]
        push Not at h
        exact (h i).symm
    have h1 : ∃ j, o j ≠ none := by
      obtain ⟨t, ht⟩ := p.2
      refine ⟨(finProdFinEquiv.symm t).1, fun h => ht ?_⟩
      have h2 := ho (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
      rw [h, Prod.mk.eta, Equiv.apply_symm_apply] at h2
      exact h2.symm
    refine ⟨⟨o, h1⟩, Subtype.ext (funext fun t => ?_)⟩
    change readSingly o t = p.1 t
    rw [readSingly, ho, Prod.mk.eta, Equiv.apply_symm_apply]

end Words

/-! ## The matrices of the questions to groups -/

section List

variable {Q : Type} {N : ℕ}

/-- A row for `m` wholes, each with a row for `n` things, as a row for `m * n` things. -/
noncomputable def rowsOfGroups (N m n : ℕ) : Fin ((N ^ n) ^ m) ≃ (Fin (m * n) → Fin N) :=
  ((rowsOf (N ^ n) m).trans ((Equiv.refl (Fin m)).arrowCongr (rowsOf N n))).trans
    ((Equiv.curry (Fin m) (Fin n) (Fin N)).symm.trans
      (finProdFinEquiv.arrowCongr (Equiv.refl (Fin N))))

theorem rowsOfGroups_apply (m n : ℕ) (k : Fin ((N ^ n) ^ m)) (t : Fin (m * n)) :
    rowsOfGroups N m n k t = rowsOf N n (rowsOf (N ^ n) m k (finProdFinEquiv.symm t).1)
      (finProdFinEquiv.symm t).2 := rfl

/-- The matrix of a question to a whole, or the matrix one if it is not asked. -/
theorem withOne_severalList (E : Q → Matrix (Fin N) (Fin N) ℂ) {n : ℕ}
    (u : Option (OfSeveral Q n)) : withOne (severalList E n) u =
      (EverySize.sideBySide E (whoIsAsked u)).submatrix (rowsOf N n) (rowsOf N n) := by
  rcases u with _ | p
  · change 1 = (EverySize.sideBySide E fun _ => none).submatrix (rowsOf N n) (rowsOf N n)
    rw [sideBySide_none, Matrix.submatrix_one_equiv]
  · rfl

/-- **The questions to groups of groups have the matrices of the questions to the single things,**
but for the names of the rows. -/
theorem list_of_groups (E : Q → Matrix (Fin N) (Fin N) ℂ) (m n : ℕ) :
    severalList (severalList E n) m = carried (rowsOfGroups N m n)
      fun o => listOfMany (ι := Fin (m * n)) E (singly o) := by
  funext o
  ext k l
  change ∏ j, withOne (severalList E n) (o.1 j) (rowsOf (N ^ n) m k j) (rowsOf (N ^ n) m l j) =
    ∏ t, withOne E (readSingly o.1 t) (rowsOfGroups N m n k t) (rowsOfGroups N m n l t)
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [withOne_severalList]
  change ∏ i, withOne E (whoIsAsked (o.1 j) i) (rowsOf N n (rowsOf (N ^ n) m k j) i)
    (rowsOf N n (rowsOf (N ^ n) m l j) i) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [readSingly_at, rowsOfGroups_apply, rowsOfGroups_apply, Equiv.symm_apply_apply]

/-- So the ways of the one are the ways of the other, read for the single things. -/
theorem ways_of_groups (E : Q → Matrix (Fin N) (Fin N) ℂ) (m n : ℕ) :
    quantumWays (severalList (severalList E n) m) =
      (fun x o => x (singly o)) '' quantumWays (severalList E (m * n)) := by
  ext x
  have h1 : x ∈ quantumWays (severalList (severalList E n) m) ↔ ∃ r, Density r ∧
      chances (fun o => listOfMany (ι := Fin (m * n)) E (singly o)) r = x := by
    rw [list_of_groups]
    exact ways_carried _ _ x
  rw [h1]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨chances (listOfMany (ι := Fin (m * n)) E) r, ?_, rfl⟩
    exact (ways_carried (rowsOf N (m * n)) _ _).mpr ⟨r, hr, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ :=
      (ways_carried (rowsOf N (m * n)) (listOfMany (ι := Fin (m * n)) E) y).mp hy
    exact ⟨r, hr, rfl⟩

end List

end Several

/-! ## However they are grouped -/

/-- **However they are grouped, for each such kind of whole.** Given is claim O of part 4
(`TheListIsEnough`). Take a kind of thing with a finite list of questions, one at least, that meets
the four demands, a full list `E` with which it is half traded as quantum things are, and a kind of
wholes of `n + 1` things that meets the four demands, too, and is half traded with the list for
several. Then for each number `m` what can come about for `m` wholes, taken as one, the rim counted
in, is just what can come about for the `m * (n + 1)` single things, taken as one, the rim counted
in, if one reads the questions for the single things. -/
theorem however_grouped_of (h : TheListIsEnough) {Q : Type} [Fintype Q] [Nonempty Q]
    {K : KindOfThing Q} (hK : ∀ i, Asks K i) {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (hE : FullList E) (hKE : HalfTradedAs E K) {n : ℕ} {K' : KindOfThing (OfSeveral Q (n + 1))}
    (hK' : ∀ i, Asks K' i) (hKE' : HalfTradedAs (severalList E (n + 1)) K') (m : ℕ) :
    closure (severalAsOne '' {v : Row (OfSeveral Q (n + 1)) m | ComesAbout K' m v}) =
      (fun x o => x (singly o)) ''
        closure (severalAsOne '' {w : Row Q (m * (n + 1)) | ComesAbout K (m * (n + 1)) w}) := by
  have hF := fullList_severalList hE (n + 1)
  rw [closure_several (everything_comes_about_whichever_list h hK' hF hKE' m),
    closure_several (everything_comes_about_whichever_list h hK hE hKE _), ways_of_groups]

/-- **However they are grouped.** Given is claim O of part 4 (`TheListIsEnough`). Take any
kind of thing with a finite list of questions, one at least, that meets the four demands, and wholes
of `n + 1` of the things, in the ways that can come about for them. There is a step for wholes with
which they meet the four demands and with which for each number `m` this holds: what can come about
for `m` wholes by steps of wholes, by tosses and by asking wholes, the rim counted in, is just what
can come about for the `m * (n + 1)` single things by steps of single things, by tosses and by
asking single things, the rim counted in. (In both cases the things are taken as one, and the
questions are read for the single things.) -/
theorem however_grouped (h : TheListIsEnough) :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) → ∀ n : ℕ,
      ∃ K' : KindOfThing (OfSeveral Q (n + 1)),
        K'.ways = severalAsOne '' {w | ComesAbout K (n + 1) w} ∧ (∀ i, Asks K' i) ∧ ∀ m : ℕ,
          closure (severalAsOne '' {v : Row (OfSeveral Q (n + 1)) m | ComesAbout K' m v}) =
            (fun x o => x (singly o)) ''
              closure (severalAsOne ''
                {w : Row Q (m * (n + 1)) | ComesAbout K (m * (n + 1)) w}) := by
  intro Q _ _ K hK n
  obtain ⟨N, -, E, hE, hKE, h1⟩ := several_half_traded_free Q K hK
  obtain ⟨-, K', h2, h3, h4⟩ := h1 (n + 1)
  exact ⟨K', h2, h4, however_grouped_of h hK hE hKE h4 h3⟩

end HalfATrade
