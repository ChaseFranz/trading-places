import TradingPlaces.Proof.AnyNumberConesMeet

/-!
# Any number of things: whatever is asked (part 4)

**What is proved here.**

* `AnyNumber.nonneg_but_one`: take cones for any number of things, heard with some answers. If all
  but one of some things give answers that can be heard, then the one left is in a matrix that is
  not below nought. So the chance is not below nought whatever answer the one gives, be it one
  that can be heard or not, as long as its matrix is not below nought.
* `AnyNumber.cones_whatever_asked`: if the others are still such things whatever the one is asked,
  the cones of a kind of thing are heard with each matrix between nought and one.

**The way, in plain words.** For the first: hear the others one after the other. What is left each
time is in the cone of so many, and in the end there is one thing left, of which we know that its
matrix is not below nought. For the second: each Hermitian matrix is that of a question one could
think of, and if it is between nought and one, so are the chances of its yes in each way of one
thing. So the demand on whatever is asked can be used. It speaks of chances that are not nought.
That no chance is below nought is the first.
-/

namespace HalfATrade.AnyNumber

open Matrix Complex Levels
open scoped Kronecker ComplexOrder

variable {N n : ℕ}

/-- Matrices side by side: the one at `k`, and the others. -/
theorem product_from_place (k : Fin (n + 1)) (B : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) :
    product B = putAt k (B k) (product fun j => B (k.succAbove j)) := by
  rw [putAt_product, taken_back]

/-- **All but one have answered.** Take cones for any number of things, heard with the answers in
`F`. Let the things at all places but `i` give answers in `F`, and let the one at `i` give an
answer whose matrix is not below nought. Then the chance of all this is not below nought in any
matrix of the cone. -/
theorem nonneg_but_one {F : Set (Matrix (Fin N) (Fin N) ℂ)} {K : (n : ℕ) → Set (Mat N n)}
    (hK : Cones F K) : ∀ (n : ℕ) (R : Mat N (n + 1)), R ∈ K (n + 1) → ∀ (i : Fin (n + 1))
      (B : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ), (B i).PosSemidef → (∀ k, k ≠ i → B k ∈ F) →
        0 ≤ (R * product B).trace.re := by
  intro n
  induction n with
  | zero =>
    intro R hR i B hi _
    have h1 := (hK.one_there R).mp hR
    have h2 : (product B).PosSemidef :=
      product_posSemidef fun k => by
        obtain rfl : k = i := Fin.ext (by omega)
        exact hi
    exact (Complex.nonneg_iff.mp (trace_mul_nonneg h1 h2)).1
  | succ n ih =>
    intro R hR i B hi hB
    obtain ⟨k, hk⟩ := exists_ne i
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hk)
    rw [product_from_place k, ← trace_leftOnce_mul]
    exact ih _ (hK.heard _ R hR k _ (hB k hk)) j _ hi fun l hl =>
      hB _ fun h => hl (Fin.succAbove_right_injective h)

variable {Q : Type} [Fintype Q] [Nonempty Q] {E : Q → Matrix (Fin N) (Fin N) ℂ}

omit [Nonempty Q] in
/-- If the matrix of a question one could think of is between nought and one, then so is the
chance of its yes in each way of a quantum thing. -/
theorem thinkable_between {f : Option Q → ℝ} (hA : (thought E f).PosSemidef)
    (hA' : (1 - thought E f).PosSemidef) {x : Way Q} (hx : x ∈ quantumWays E) :
    0 ≤ thinkable f x ∧ thinkable f x ≤ 1 := by
  obtain ⟨r, hr, rfl⟩ := hx
  rw [thinkable_chances E f hr.trace_one]
  refine ⟨(Complex.nonneg_iff.mp (trace_mul_nonneg hr.not_below hA)).1, ?_⟩
  have h := (Complex.nonneg_iff.mp (trace_mul_nonneg hr.not_below hA')).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, hr.trace_one, Complex.sub_re,
    Complex.one_re] at h
  linarith

/-- **Whatever is asked.** Take a full list with finitely many questions, one at least. Let the
eight demands be met for any number of things, let the others still be such things whatever the
one was asked, let the ways of one thing, the rim counted in, be those of a quantum thing, and let
a step of two make of each way of two, which is the table of a Hermitian matrix, the table of half
the trade. Then the sizes of the matrices of the ways, the rim counted in, are cones for any
number of things, heard with all matrices between nought and one. -/
theorem cones_whatever_asked (hE : FullList E) (M : Many Q) (h : ∀ i, Asked M i)
    (hw : StillWhateverAsked M) (hone : closure M.one = quantumWays E)
    (hs : ∀ s ∈ M.two, ∃ T : PairMat N, T.IsHermitian ∧ table E T = s ∧
      table E (halfSwap (Fin N) * T * (halfSwap (Fin N))ᴴ) = M.step s) :
    Cones {A | A.PosSemidef ∧ (1 - A).PosSemidef} (coneOf E M) := by
  have hK := cones_of_demands hE M h hone hs
  have hne := rows_nonempty M (h 0) (h 2) (h 3) (h 4)
  refine { hK with heard := ?_ }
  rintro n R hR i A ⟨hA, hA'⟩
  obtain ⟨f, rfl⟩ := exists_thought hE hA.isHermitian
  refine coneOf_heard_of hE M (h 0) (hne n) i hA.isHermitian (fun R hR hr x a => ?_)
    (fun R hR hr h0 => ?_) R hR
  · rw [tableOfRow, answerOfRow_eq, trace_leftOnce_mul, putAt_product]
    refine nonneg_but_one hK n R (mem_coneOf M hR hr) i _ ?_ fun k hk => ?_
    · rw [Fin.insertNth_apply_same]
      exact hA
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [Fin.insertNth_apply_succAbove]
      exact ⟨x j, a j, rfl⟩
  · obtain ⟨q⟩ := ‹Nonempty Q›
    rw [← andYesAt_scaled E i R f q]
    refine hw f (fun x hx => ?_) n _ hr i q _ h0 fun x => sum_andYesAt E i R f q x
    exact thinkable_between hA hA' (hone ▸ subset_closure hx)

end HalfATrade.AnyNumber

/-! ## The axioms used: see the end of `Main.lean` -/
