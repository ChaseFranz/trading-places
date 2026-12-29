import TradingPlaces.Proof.FourDemandsNamesKind

/-!
# Four demands: if yes and no are only names, the quantum bit is left (part 5, claim Y,
file 2 of 2)

**What is proved here.** `HalfATrade.names_leave_the_bit_of` is claim Y in the saved words
(`NamesLeaveTheBit`, file `FourDemandsMoreWords.lean`), with claim T (`EverythingComesAbout`)
taken for granted: if a kind of thing meets the four demands, for a finite list of questions, one
at least, and yes and no are only names, there are three questions. And there is such a kind of
thing.

* `HalfATrade.three_questions_of`: the first half. Only this half needs claim T.
* `HalfATrade.bit_with_names`: the second half, with nothing taken for granted.
* `HalfATrade.names_just_the_bit`: more than was asked. With claim T taken for granted, for a kind
  of thing that meets the four demands yes and no are only names if and only if it is the quantum
  bit with questions that yes and no share evenly.

**The way, in plain words.** By claim T what can come about for one thing comes as near as one
likes to each way of a quantum thing with `N` levels, and to no other. To change yes and no over
in all answers is a continuous map. So if yes and no are only names, then with each way of the
quantum thing the same with yes and no changed over is a way of it, too. For quantum things it is
known from part 1 (`Levels.names_iff`) that this is so if and only if there are two levels
and each question is shared evenly. The reason is this: a density matrix and its partner would add
up to the same matrix each time. It has the trace two and is nowhere below the matrix one, and the
trace of that is `N`. And a full list for two levels has three questions.
-/

namespace HalfATrade

open Matrix Complex Levels AnyNumber
open scoped Kronecker ComplexOrder

namespace Names

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ} {K : KindOfThing Q}

/-- To change yes and no over in all answers is a continuous map. -/
theorem continuous_changed :
    Continuous fun w : Row Q 1 => (fun x a => w x fun i => !a i : Row Q 1) :=
  continuous_pi fun x => continuous_pi fun a =>
    (continuous_apply fun i => !a i).comp (continuous_apply x)

/-- If yes and no are only names, the same holds for all that one can come near to. -/
theorem changed_closure (h : OnlyNames K) {w : Row Q 1}
    (hw : w ∈ closure {v : Row Q 1 | ComesAbout K 1 v}) :
    (fun x a => w x fun i => !a i) ∈ closure {v : Row Q 1 | ComesAbout K 1 v} :=
  closure_minimal (fun v hv => h v hv) (isClosed_closure.preimage continuous_changed) hw

/-- The ways of one quantum thing, written as rows of one. -/
theorem rowOfOne_mem (x : Way Q) : rowOfOne x ∈ quantumRows E 1 ↔ x ∈ quantumWays E := by
  constructor
  · rintro ⟨R, hR, h⟩
    rw [← table_toOne] at h
    exact ⟨toOne R, toOne_density.mpr hR, rowOfOne_injective h⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨ofOne r, ofOne_density.mpr hr, table_ofOne E r⟩

/-- **Only names, read for quantum things.** Suppose that what can come about for one thing comes as
near as one likes to each way of a quantum thing asked the questions `E`, and to no other. Then yes
and no are only names if and only if with each way of the quantum thing the same with yes and no
changed over is a way of it, too. -/
theorem onlyNames_iff (hT : closure {w : Row Q 1 | ComesAbout K 1 w} = quantumRows E 1) :
    OnlyNames K ↔ Demand (quantum E) 8 := by
  constructor
  · intro h x hx
    have h1 : rowOfOne x ∈ closure {w : Row Q 1 | ComesAbout K 1 w} := by
      rw [hT]
      exact (rowOfOne_mem x).mpr hx
    have h2 := changed_closure h h1
    rw [hT] at h2
    exact (rowOfOne_mem (otherNames x)).mp h2
  · intro h w hw
    have h1 : w ∈ quantumRows E 1 := hT ▸ subset_closure hw
    rw [hT]
    rw [← rowOfOne_back w] at h1 ⊢
    exact (rowOfOne_mem _).mpr (h _ ((rowOfOne_mem _).mp h1))

/-- **Only names, for things with all the ways of a quantum thing.** Let the list be full and hold
one question at least, let a thing have all the ways of a quantum thing asked these questions, and
let a step be half the trade. If with each way of the quantum thing the same with yes and no
changed over is a way of it, too, then yes and no are only names. -/
theorem onlyNames_of [Nonempty Q] (hE : FullList E) (hw : K.ways = quantumWays E)
    (hK : HalfTradedAs E K) (h8 : Demand (quantum E) 8) : OnlyNames K := by
  intro w hw'
  have h1 := comesAbout_quantum hE hK hw'
  rw [← rowOfOne_back w, rowOfOne_mem] at h1
  have h2 : (otherNames fun q a => w (fun _ => q) fun _ => a) ∈ K.ways := hw ▸ h8 _ h1
  have h3 : (allApart fun _ : Fin 1 => otherNames fun q a => w (fun _ => q) fun _ => a) =
      fun x a => w x fun i => !a i := by
    conv_rhs => rw [← rowOfOne_back w]
    funext x a
    simp only [allApart, Fin.prod_univ_one]
    rfl
  rw [← h3]
  exact subset_closure (.apart _ fun _ => h2)

end Names

open Names

/-- **Three questions.** Take claim T for granted. If a kind of thing meets the four demands, for a
finite list of questions, one at least, and yes and no are only names, there are three questions. -/
theorem three_questions_of (h : EverythingComesAbout) (Q : Type) [Fintype Q] [Nonempty Q]
    (K : KindOfThing Q) (hK : ∀ i, Asks K i) (hn : OnlyNames K) : Fintype.card Q = 3 := by
  obtain ⟨N, hN, E, hE, -, hT⟩ := h Q K hK
  obtain ⟨hc, -⟩ := (names_iff hE (by simpa using hN)).mp ((onlyNames_iff (hT 1)).mp hn)
  have h1 := hE.card_add_one
  rw [hc] at h1
  omega

/-- **There is such a kind of thing.** There is a kind of thing with three questions that meets
the four demands, and yes and no are only names. (It is the quantum bit in all its ways, asked a
full list of three questions that yes and no share evenly, with half the trade as the step. Claim
T is not needed for this.) -/
theorem bit_with_names : ∃ K : KindOfThing (Fin 3), (∀ i, Asks K i) ∧ OnlyNames K := by
  obtain ⟨E, hE, ht⟩ := exists_fullList 2 (by norm_num)
  have : Nonempty (Fin (2 ^ 2 - 1)) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨K, hw, hK, hA⟩ := quantum_kind hE
  have h8 : Demand (quantum E) 8 := (names_iff hE (by simp)).mpr ⟨by simp, fun q => by
    rw [ht]
    norm_num⟩
  exact ⟨K, hA, onlyNames_of hE hw hK h8⟩

/-- **Y. If yes and no are only names, the quantum bit is left.** Take claim T for granted. If a
kind of thing meets the four demands, for a finite list of questions, one at least, and yes and no
are only names, there are three questions. And there is such a kind of thing. -/
theorem names_leave_the_bit_of (h : EverythingComesAbout) : NamesLeaveTheBit :=
  ⟨fun Q _ _ K hK hn => three_questions_of h Q K hK hn, bit_with_names⟩

/-- **Only names, just for the quantum bit.** Take claim T for granted, and let a kind of thing
meet the four demands, for a finite list of questions, one at least. Then yes and no are only
names if and only if there is a full list of questions for quantum things with two levels, each of
them shared evenly by yes and no (its matrix has the trace one), such that the ways of one thing
are ways of the quantum bit asked these questions, a step is half the trade, and for each `n` what
can come about for `n` of the things comes as near as one likes to each way of `n` quantum bits,
and to no other. -/
theorem names_just_the_bit (h : EverythingComesAbout) (Q : Type) [Fintype Q] [Nonempty Q]
    (K : KindOfThing Q) (hK : ∀ i, Asks K i) :
    OnlyNames K ↔ ∃ E : Q → Matrix (Fin 2) (Fin 2) ℂ, FullList E ∧ (∀ q, (E q).trace = 1) ∧
      HalfTradedAs E K ∧ ∀ n, closure {w | ComesAbout K n w} = quantumRows E n := by
  constructor
  · intro hn
    obtain ⟨N, hN, E, hE, hE', hT⟩ := h Q K hK
    obtain ⟨hc, hq⟩ := (names_iff hE (by simpa using hN)).mp ((onlyNames_iff (hT 1)).mp hn)
    have h2 : N = 2 := by simpa using hc
    subst h2
    exact ⟨E, hE, hq, hE', hT⟩
  · rintro ⟨E, hE, hq, -, hT⟩
    exact (onlyNames_iff (hT 1)).mpr ((names_iff hE (by simp)).mpr ⟨by simp, hq⟩)

end HalfATrade
