import TradingPlaces.Proof.AnyNumberTableHeard
import TradingPlaces.Proof.AnyNumberTableCone
import TradingPlaces.Proof.JustQuantumWords

/-!
# Any number of things: from the demands for many to those for two (part 4)

**What is proved here.**

* `AnyNumber.oneAndTwo M`: the world of part 1 that is left of a kind of thing `M` if one
  looks at one thing and at two only.
* `AnyNumber.first_eight`: if `M` meets the eight demands for any number of things, then this
  world meets the first eight demands of part 1, that is, all but the last (that yes and no
  are only names).
* `AnyNumber.rows_nonempty`: if the demands 0, 2, 3 and 4 are met and there is a question, then
  for each number of things there is a way in which so many can be together, for none, too.

**The way, in plain words.** A row of one is one thing and a row of two is a pair, up to the way
of writing. So each demand for two is the demand for any number with one or two put in. When the
other of two has answered, one is left, and this is the demand number 4 for two things, asked of
the last of them. For the second: with a question there is a way of one thing. When this one has
answered, there are none left, and that is a way in which none can be together. From there on one
goes up with one more at a time, each on its own.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*}

/-- **One and two of any number.** The world of part 1 that is left of `M` if one looks at
the ways of one thing, the ways of two, and the step only. -/
def oneAndTwo (M : Many Q) : World Q := ⟨M.one, M.two, M.step⟩

/-! ## Sums over the answers of one and of two -/

theorem sum_row_one (f : Bool → ℝ) : ∑ a : Fin 1 → Bool, f (a 0) = f true + f false := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

theorem sum_row_two (f : Bool → Bool → ℝ) :
    ∑ a : Fin 2 → Bool, f (a 0) (a 1) = ∑ b, ∑ d, f b d := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-! ## Chances -/

theorem chances_one (M : Many Q) (d0 : Asked M 0) {x : Way Q} (hx : x ∈ M.one) :
    ChancesOfOne x where
  not_below q a := (d0 1 _ hx).not_below (fun _ => q) fun _ => a
  add_up q := by
    rw [← sum_row_one (x q)]
    exact (d0 1 _ hx).add_up fun _ => q

theorem chances_two (M : Many Q) (d0 : Asked M 0) {s : Both Q} (hs : s ∈ M.two) :
    ChancesOfTwo s where
  not_below p a q b := (d0 2 _ hs).not_below ![p, q] ![a, b]
  add_up p q := by
    have h := (d0 2 _ hs).add_up ![p, q]
    have h' : ∑ b, ∑ d, s p b q d = 1 := by
      rw [← sum_row_two fun b d => s p b q d]
      exact h
    simp only [Fintype.sum_bool] at h'
    linarith
  one_by_itself p a q r := by
    have h := (d0 2 _ hs).others_by_themselves 1 ![p, r] ![a, true] q
    simpa using h
  other_by_itself q b p r := by
    have h := (d0 2 _ hs).others_by_themselves 0 ![r, q] ![true, b] p
    simpa using h

/-! ## The demands for one and two -/

theorem still_one (M : Many Q) (d0 : Asked M 0) (d4 : Asked M 4) {s : Both Q} (hs : s ∈ M.two)
    (q : Q) (b : Bool) (h : otherSays s q b ≠ 0) : onceHeard s q b ∈ M.one := by
  refine d4 1 _ hs (Fin.last 1) q b (otherSays s q b) h fun x => ?_
  have h1 : ∀ a : Fin 1 → Bool, andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a =
      s (x 0) (a 0) q b := fun a => rfl
  have h2 := sum_row_one fun c => s (x 0) c q b
  refine Eq.trans (Finset.sum_congr rfl fun a _ => h1 a) (h2.trans ?_)
  exact (chances_two M d0 hs).other_by_itself q b (x 0) q

/-- **The first eight demands for one and two.** If the eight demands are met for any number of
things, then the ways of one, the ways of two and the step meet all the demands of part 1
but the last. -/
theorem first_eight (M : Many Q) (h : ∀ i, Asked M i) : ∀ i, i ≠ 8 → Demand (oneAndTwo M) i := by
  intro i hi
  fin_cases i
  · exact ⟨fun x hx => chances_one M (h 0) hx, fun s hs => chances_two M (h 0) hs⟩
  · refine ⟨fun x hx y hy c h0 h1 => ?_, fun s hs t ht c h0 h1 => ⟨?_, ?_⟩⟩
    · exact (h 1).1 1 _ hx _ hy c h0 h1
    · exact (h 1).1 2 _ hs _ ht c h0 h1
    · exact (h 1).2 s hs t ht c h0 h1
  · exact h 2
  · exact fun x hx y hy => h 3 1 _ hx y hy
  · exact fun s hs q b hq => still_one M (h 0) (h 4) hs q b hq
  · exact fun s hs => step_mem_two M (h 0) (h 5) hs
  · exact h 6
  · exact h 7
  · exact absurd rfl hi

/-! ## There is a way for each number of things -/

/-- **For each number of things there is a way.** If the demands 0, 2, 3 and 4 are met and there
is a question at least, then for each number of things, nought counted in, there is a way in which
so many can be together. -/
theorem rows_nonempty [Nonempty Q] (M : Many Q) (d0 : Asked M 0) (d2 : Asked M 2) (d3 : Asked M 3)
    (d4 : Asked M 4) : ∀ n, (M.rows n).Nonempty := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, -⟩ := d2 q
  have h1 := chances_one M d0 hx
  obtain ⟨b, hb⟩ : ∃ b, x q b ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := h1.add_up q
    rw [h true, h false] at h2
    norm_num at h2
  intro n
  induction n with
  | zero =>
    refine ⟨_, d4 0 _ hx 0 q b (x q b) hb fun y => ?_⟩
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, d3 n w hw x hx⟩

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
