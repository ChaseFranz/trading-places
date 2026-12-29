import TradingPlaces.Proof.FourDemandsGathered
import TradingPlaces.Proof.ThreeDemandsWords

/-!
# Three demands are enough: what is left for one place (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is step 11 (a) of the argument by hand (a note that is not here). Take a row that comes about.
Fix a place, and fix what all the others are asked and answer. What is left for the place is a list
of numbers for one thing, a *slice* of the row.

What is proved here, in plain words, if whatever comes about has chances (the first demand):

* `total_steady`: if how likely the answers of the others are does not hang on what the one is
  asked, then the sum over all rows of answers is the same for each row of questions.
* `heard_or_nothing`: when one of the things has answered, what is left for the others is nought
  everywhere, or it is a multiple of a row that comes about.
* `sliced_of_comes_about`: each slice of a row that comes about is made of the ways of one thing
  that come about, by sums and by factors.

The way: hear all others, one after the other.
-/

namespace HalfATrade

open AnyNumber Gather

variable {Q : Type*} {n : ℕ}

/-! ## One thing, read off from a row of one -/

theorem byItself_row (x : Way Q) : byItself (rowOfOne x) = x := rfl

theorem row_byItself (w : Row Q 1) : rowOfOne (byItself w) = w := rowOfOne_back w

namespace Three

/-! ## The sum over all rows of answers -/

/-- **The same sum for each row of questions.** Condition: how likely the answers of the others are
does not hang on what the one is asked, for each place. -/
theorem total_steady {w : Row Q n} (h : OthersByThemselves w) (x y : Fin n → Q) :
    ∑ a, w x a = ∑ a, w y a := by
  classical
  have h1 : ∀ (z : Fin n → Q) (i : Fin n) (q : Q),
      ∑ a, w (Function.update z i q) a = ∑ a, w z a := by
    intro z i q
    have e1 := sum_twice i fun a => w (Function.update z i q) a
    have e2 := sum_twice i fun a => w z a
    simp only [h i z _ q] at e1
    linarith
  have h2 : ∀ s : Finset (Fin n), ∑ a, w (s.piecewise x y) a = ∑ a, w y a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert j s _ ih => rw [Finset.piecewise_insert, h1, ih]
  have h3 := h2 Finset.univ
  rwa [Finset.piecewise_univ] at h3

/-! ## Slices -/

/-- **A slice:** what is left for the place `i` if the others are asked as in `y` and answer as in
`a`. -/
def slice (w : Row Q n) (i : Fin n) (y : Fin n → Q) (a : Fin n → Bool) : Way Q :=
  fun q b => w (Function.update y i q) (Function.update a i b)

/-- Each slice of the row lies in the space `V`. -/
def Sliced (V : Submodule ℝ (Way Q)) (w : Row Q n) : Prop := ∀ i y a, slice w i y a ∈ V

/-- A slice of what is left when the one at `j` has answered is a slice of the whole row. -/
theorem slice_heard (w : Row Q (n + 1)) (j : Fin (n + 1)) (q : Q) (b : Bool) (i : Fin n)
    (y : Fin n → Q) (a : Fin n → Bool) : slice (andTheOneAt j w q b) i y a =
      slice w (j.succAbove i) (Fin.insertNth (α := fun _ => Q) j q y)
        (Fin.insertNth (α := fun _ => Bool) j b a) := by
  funext p c
  simp only [slice, andTheOneAt, Fin.insertNth_update]

/-- What is left when one has answered is sliced as the whole row was. -/
theorem sliced_heard {V : Submodule ℝ (Way Q)} {w : Row Q (n + 1)} (h : Sliced V w)
    (j : Fin (n + 1)) (q : Q) (b : Bool) : Sliced V (andTheOneAt j w q b) := by
  intro i y a
  rw [slice_heard]
  exact h _ _ _

/-- A slice of a multiple is the multiple of the slice. -/
theorem slice_smul (c : ℝ) (w : Row Q n) (i : Fin n) (y : Fin n → Q) (a : Fin n → Bool) :
    slice (c • w) i y a = c • slice w i y a := rfl

theorem slice_zero (i : Fin n) (y : Fin n → Q) (a : Fin n → Bool) :
    slice (0 : Row Q n) i y a = 0 := rfl

/-- The slice of a row of one is the way of the one. -/
theorem slice_one (w : Row Q 1) (i : Fin 1) (y : Fin 1 → Q) (a : Fin 1 → Bool) :
    slice w i y a = byItself w := by
  funext q b
  have h1 : Function.update y i q = fun _ => q := by
    funext j
    rw [Subsingleton.elim j i, Function.update_self]
  have h2 : Function.update a i b = fun _ => b := by
    funext j
    rw [Subsingleton.elim j i, Function.update_self]
  rw [slice, h1, h2, byItself]

/-! ## What comes about -/

variable {W : Beginning Q}

/-- The ways of one thing that come about. -/
def oneWays (W : Beginning Q) : Set (Way Q) := {x | CanComeAbout W 1 (rowOfOne x)}

theorem mem_oneWays {x : Way Q} : x ∈ oneWays W ↔ CanComeAbout W 1 (rowOfOne x) := Iff.rfl

theorem byItself_mem {w : Row Q 1} (h : CanComeAbout W 1 w) : byItself w ∈ oneWays W := by
  rw [mem_oneWays, row_byItself]
  exact h

/-- All that sums and factors make of the ways of one thing that come about. -/
def waySpan (W : Beginning Q) : Submodule ℝ (Way Q) := Submodule.span ℝ (oneWays W)

/-- **One has answered.** Condition: whatever comes about has chances. When one of the things of a
row that comes about has answered, what is left for the others is nought everywhere, or it is a
positive multiple of a row that comes about. -/
theorem heard_or_nothing (d0 : AsksOfAny W 0) {w : Row Q (n + 1)} (h : CanComeAbout W (n + 1) w)
    (i : Fin (n + 1)) (q : Q) (b : Bool) : andTheOneAt i w q b = 0 ∨
      ∃ m : ℝ, 0 < m ∧ ∃ v : Row Q n, CanComeAbout W n v ∧ andTheOneAt i w q b = m • v := by
  have hc := d0 _ _ h
  have h0 : ∀ x a, 0 ≤ andTheOneAt i w q b x a := fun x a => hc.not_below _ _
  have hs := total_steady (others_andTheOneAt hc.others_by_themselves i q b)
  by_cases hm : ∑ a, andTheOneAt i w q b (fun _ => q) a = 0
  · left
    funext x a
    have h1 : ∑ a, andTheOneAt i w q b x a = 0 := (hs x fun _ => q).trans hm
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h0 x a).mp h1 a (Finset.mem_univ a)
  · right
    refine ⟨_, lt_of_le_of_ne (Finset.sum_nonneg fun a _ => h0 _ a) (Ne.symm hm), _,
      .heard i q b _ hm h fun x => hs x fun _ => q, ?_⟩
    funext x a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_cancel₀ _ hm]

/-- **What comes about is made of ways of one thing, place by place.** Condition: whatever comes
about has chances. Take a row that comes about, a place in it, and what the others are asked and
answer. What is left for the place is a sum of multiples of ways of one thing that come about. -/
theorem sliced_of_comes_about (d0 : AsksOfAny W 0) :
    ∀ {n : ℕ} {w : Row Q n}, CanComeAbout W n w → Sliced (waySpan W) w
  | 0, _, _ => fun i => i.elim0
  | 1, w, h => fun i y a => by
    rw [slice_one]
    exact Submodule.subset_span (byItself_mem h)
  | n + 2, w, h => fun i y a => by
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨i', hi⟩ : ∃ i', i = j.succAbove i' :=
      (Fin.eq_self_or_eq_succAbove j i).resolve_left (Ne.symm hj)
    have e : slice w i y a = slice (andTheOneAt j w (y j) (a j)) i'
        (fun k => y (j.succAbove k)) fun k => a (j.succAbove k) := by
      rw [slice_heard, taken_back, taken_back, hi]
    rw [e]
    rcases heard_or_nothing d0 h j (y j) (a j) with h1 | ⟨m, -, v, hv, h1⟩
    · rw [h1, slice_zero]
      exact Submodule.zero_mem _
    · rw [h1, slice_smul]
      exact Submodule.smul_mem _ _ (sliced_of_comes_about d0 hv i' _ _)

end Three

end HalfATrade
