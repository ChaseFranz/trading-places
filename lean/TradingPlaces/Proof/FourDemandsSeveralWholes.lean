import TradingPlaces.Proof.FourDemandsSeveralSettled

/-!
# Four demands: what comes about for wholes (part 5, beside claim W)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

By claim W any number of things, taken as one, are again a kind of thing that meets the four
demands. So such wholes can take steps, can be tossed, and can be asked. What comes about then?

What is proved here, in plain words:

* `everything_comes_about_for_wholes`: take `n` of the things as one, one at least. There is a step
  for such wholes with which this holds: what can come about for one whole by steps of any two of
  any number of wholes, by tosses and by asking wholes, the rim counted in, are all the ways in
  which `n` quantum things can be together. **Nothing is taken as given here.** (Claim T says the
  same if only the single things take steps. That needs claim O of part 4.)
* `everything_comes_about_whichever_list`: **with claim O taken as given,** claim T holds for each
  full list that goes with the kind of thing, not only for some.

The way: a whole meets the four demands, so by claim S and the theorem of part 2 all ways of
some quantum thing come about for it. And which quantum thing this is, is settled by the step but
for the coordinates (`everything_comes_about_for_one`).
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped Kronecker ComplexOrder

/-! ## In other coordinates any number of things have the same ways -/

section Coordinates

variable {Q : Type*} {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ} {E F : Q → Matrix (Fin N) (Fin N) ℂ}

theorem rows_inOther_sub (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (h : ∀ q, F q = V * E q * Vᴴ)
    (n : ℕ) : quantumRows E n ⊆ quantumRows F n := by
  rintro _ ⟨R, hR, rfl⟩
  have hW : (product fun _ : Fin n => V)ᴴ * (product fun _ : Fin n => V) = 1 := by
    rw [product_conj, product_mul]
    simp only [hV]
    exact product_one
  refine ⟨_, density_inOther hW hR, ?_⟩
  funext x a
  have h1 : answerOfRow F x a =
      (product fun _ : Fin n => V) * answerOfRow E x a * (product fun _ : Fin n => V)ᴴ := by
    rw [answerOfRow_eq, answerOfRow_eq, product_conj, product_mul, product_mul]
    refine congrArg product (funext fun i => ?_)
    obtain rfl : F = inOther V E := funext h
    exact answer_inOther hV' E (x i) (a i)
  simp only [tableOfRow]
  rw [h1, trace_inOther hW]

/-- If the one list is the other one in other coordinates, then for each number `n` the two lists
allow the same ways of `n` quantum things. -/
theorem rows_inOther (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (h : ∀ q, F q = V * E q * Vᴴ) (n : ℕ) :
    quantumRows E n = quantumRows F n := by
  refine (rows_inOther_sub hV hV' h n).antisymm ?_
  refine rows_inOther_sub (V := Vᴴ) ?_ ?_ (fun q => ?_) n
  · rw [Matrix.conjTranspose_conjTranspose, hV']
  · rw [Matrix.conjTranspose_conjTranspose, hV]
  · rw [Matrix.conjTranspose_conjTranspose, h]
    calc E q = (Vᴴ * V) * E q * (Vᴴ * V) := by rw [hV, Matrix.one_mul, Matrix.mul_one]
      _ = Vᴴ * (V * E q * Vᴴ) * V := by simp only [Matrix.mul_assoc]

end Coordinates

/-- **Everything comes about, whichever list one takes.** Given is claim O of part 4
(`TheListIsEnough`). Take a kind of thing with a finite list of questions, one at least, that meets
the four demands, and any full list `E` with which it is half traded as quantum things are. Then
for each number `n` what can come about for `n` of the things, the rim counted in, are all the ways
of `n` quantum things that are asked `E`. -/
theorem everything_comes_about_whichever_list (h : TheListIsEnough) {Q : Type} [Fintype Q]
    [Nonempty Q] {K : KindOfThing Q} (hK : ∀ i, Asks K i) {N : ℕ}
    {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : FullList E) (hKE : HalfTradedAs E K) (n : ℕ) :
    closure {w : Row Q n | ComesAbout K n w} = quantumRows E n := by
  obtain ⟨M, -, G, hG, hKG, h1⟩ := everything_comes_about_of h Q K hK
  obtain ⟨rfl, V, hV, hV', h2⟩ := settled_but_for_coordinates hK hG hE hKG hKE
  rw [h1, rows_inOther hV hV' h2]

/-- **Everything comes about for wholes, with nothing taken as given.** Take any kind of thing with
a finite list of questions, one at least, that meets the four demands. Then there are a number `N`
of levels, two or more, and a full list `E` of questions such that the things are quantum things,
half traded, and for each number `n` from one on there is a kind of thing, the wholes, with this:
its ways are just what can come about for `n` of the things, taken as one; it meets the four
demands; and what can come about for one whole by steps of any two of any number of wholes, by
tosses and by asking wholes, the rim counted in, are just the ways of `n` quantum things, taken as
one. -/
theorem everything_comes_about_for_wholes :
    ∀ (Q : Type) [Fintype Q] [Nonempty Q] (K : KindOfThing Q), (∀ i, Asks K i) →
      ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, FullList E ∧ HalfTradedAs E K ∧
        ∀ n, 1 ≤ n → ∃ K' : KindOfThing (OfSeveral Q n),
          K'.ways = severalAsOne '' {w | ComesAbout K n w} ∧ (∀ i, Asks K' i) ∧
            closure {v : Row (OfSeveral Q n) 1 | ComesAbout K' 1 v} =
              (fun w => rowOfOne (severalAsOne w)) '' quantumRows E n := by
  intro Q _ _ K hK
  obtain ⟨N, hN, E, hE, h1, h2⟩ := several_half_traded_free Q K hK
  refine ⟨N, hN, E, hE, h1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hF, K', h3, h4, h5⟩ := h2 (m + 1)
  refine ⟨K', h3, h5, ?_⟩
  rw [everything_comes_about_for_one h5 hF h4]
  ext v
  have h6 : rowOfOne (fun o b => v (fun _ => o) fun _ => b) = v := rowOfOne_back v
  constructor
  · intro hv
    rw [← h6, ← mem_one_iff] at hv
    obtain ⟨w, hw, h7⟩ := several_of_way hv
    exact ⟨w, hw, by change rowOfOne (severalAsOne w) = v; rw [h7, h6]⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_one_iff _ _).mp (several_mem hw)

end HalfATrade
