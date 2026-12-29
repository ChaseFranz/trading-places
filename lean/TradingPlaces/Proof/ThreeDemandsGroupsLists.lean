import TradingPlaces.Proof.FourDemandsSeveralOwnStep
import TradingPlaces.Proof.ThreeDemandsJustRows

/-!
# Three demands: the questions to a group tell all (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is a part of *things of things* in step 12 of the argument by hand (a note that is not here).
Take `n` quantum things as one. What the group can be asked is a question each for some of them, one
at least, and *yes* stands for: each one who is asked says yes.

What is proved here, in plain words:

* `tellsAll_severalList`: if the list of questions to one thing tells all about one thing, then the
  list of questions to a group tells all about the group. (The list need not be finite, and some of
  its questions may be told by the others.)
* `one_group_mem`, `mem_of_one_group`: a group of `n` quantum things is a quantum thing with `N ^ n`
  levels that is asked this list, and each way of the one is a way of the other.

The way: products of matrices that make up all matrices make up all matrices of the product. The
question to nobody at all gives the matrix one. And *not everyone who is asked says yes* is the sum
of the answers in which someone says no, so its matrix is not below nought.
-/

namespace HalfATrade

open Matrix Levels AnyNumber EverySize Several
open scoped ComplexOrder

namespace Three

section Lists

variable {N n : ℕ}

/-- No matrix of an answer of a group is below nought, if none of a single thing is: *yes, each one
who is asked says yes* is a product, and *no* is a sum of products. -/
theorem group_not_below {Q : Type*} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : NotBelow E)
    (o : OfSeveral Q n) (b : Bool) : (answer (listOfMany (ι := Fin n) E) o b).PosSemidef := by
  obtain ⟨i, hi⟩ := o.2
  obtain ⟨q0, -⟩ := Option.ne_none_iff_exists'.mp hi
  rw [← sum_says E q0 o b]
  refine Matrix.posSemidef_sum _ fun c _ => ?_
  split_ifs
  · exact answers_row hE _ c
  · exact .zero

/-- **The questions to a group make up all matrices,** with the matrix one for nobody asked, if the
questions to a single thing do so. -/
theorem group_enough {Q : Type*} {E : Q → Matrix (Fin N) (Fin N) ℂ}
    (hE : ⊤ ≤ Submodule.span ℂ (Set.range (withOne E))) :
    Submodule.span ℂ (Set.range (withOne (listOfMany (ι := Fin n) E))) = ⊤ := by
  refine products_make_all (n := n) (top_le_iff.mp hE) fun r hr => ?_
  choose o ho using hr
  have h1 : product r = EverySize.sideBySide E o := by
    ext k l
    change ∏ i, r i (k i) (l i) = ∏ i, withOne E (o i) (k i) (l i)
    exact Finset.prod_congr rfl fun i _ => by rw [ho i]
  rw [h1]
  by_cases h : ∃ i, o i ≠ none
  · exact ⟨some ⟨o, h⟩, rfl⟩
  · push Not at h
    obtain rfl : o = fun _ => none := funext h
    exact ⟨none, (sideBySide_none E).symm⟩

/-- With other names for the rows a list still makes up all matrices. -/
theorem enough_carried {Q a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) {E : Q → Matrix b b ℂ} (hE : Submodule.span ℂ (Set.range (withOne E)) = ⊤) :
    ⊤ ≤ Submodule.span ℂ (Set.range (withOne (carried e E))) := by
  rw [withOne_carried, Set.range_comp]
  have h := Submodule.map_span (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap
    (Set.range (withOne E))
  rw [hE, Submodule.map_top, LinearEquiv.range] at h
  exact h.le

/-- **The questions to a group tell all about the group,** if those to a single thing tell all about
the single thing. The group of `n` things with `N` levels each has `N ^ n` levels. (The list need
not be finite.) -/
theorem tellsAll_severalList {Q : Type} {E : Q → Matrix (Fin N) (Fin N) ℂ} (hE : TellsAll E)
    (n : ℕ) : TellsAll (severalList E n) where
  not_below o b := by
    rw [answer_severalList]
    exact (group_not_below hE.not_below o b).submatrix _
  enough := enough_carried (rowsOf N n) (group_enough (n := n) hE.enough)

/-- From two levels on for one thing there are two levels or more for a group, if the group has one
thing at least. -/
theorem two_le_pow (hN : 2 ≤ N) (hn : 1 ≤ n) : 2 ≤ N ^ n :=
  hN.trans (Nat.le_self_pow (by omega) N)

end Lists

section OneGroup

variable {Q : Type} [Nonempty Q] {N n : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- A group of `n` quantum things, taken as one, is in a way of one quantum thing with `N ^ n`
levels that is asked the list for groups. -/
theorem one_group_mem {w : Row Q n} (hw : w ∈ quantumRows E n) {v : Row (OfSeveral Q n) 1}
    (hv : byItself v = severalAsOne w) : v ∈ quantumRows (severalList E n) 1 := by
  obtain ⟨r, hr, h⟩ := several_mem hw
  refine ⟨ofOne r, ofOne_density.mpr hr, ?_⟩
  rw [table_ofOne, h, ← hv]
  exact rowOfOne_back v

/-- And each way of such a quantum thing comes up so. -/
theorem mem_of_one_group {v : Row (OfSeveral Q n) 1} (hv : v ∈ quantumRows (severalList E n) 1) :
    ∃ w ∈ quantumRows E n, byItself v = severalAsOne w := by
  obtain ⟨r, hr, h⟩ := byItself_quantum hv
  obtain ⟨w, hw, h1⟩ := several_of_way (E := E) (n := n) ⟨r, hr, h⟩
  exact ⟨w, hw, h1.symm⟩

end OneGroup

end Three

end HalfATrade
