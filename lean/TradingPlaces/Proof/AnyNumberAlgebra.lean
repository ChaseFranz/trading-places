import TradingPlaces.Proof.AnyNumberAlgebraRim
import TradingPlaces.Proof.AnyNumberAlgebraHand

/-!
# Any number of things: the exact algebra (part 4)

*What is proved here.* Two joints of the proof, word for word as they stand in
`AnyNumberJoint.lean`: `all_reached` (joint 3) and `hand_whatever_asked` (joint 1). Before that the
two halves of joint 3, each with what it needs and nothing else:

- `all_there`: every matrix that is not below nought is a way. Needed: what is not below nought is a
  way of none; one more, on its own, can be put at the end; sums; half the trade of any two; row
  operations by one hand.
- `no_others`: no way is below nought. Needed: no way of none is below nought; the last can be heard
  with one answer that is not below nought and not nought; half the trade of any two; row operations
  by one hand.

*The way in plain words.* What one hand can do by itself is a row operation on one thing. Half the
trade of two things, met with such an operation there and back, gives a row operation on the two at
once; one place after the other is brought in, and in the end every row operation on the rows of
answers of all `n` things is there. With these every vector is reached from one corner, and what is
not below nought is a sum of such. For the other side the same is done with the rules in the place
of the ways: to give one and the same answer at each place is a rule, hence every vector of the rim
is one, hence no way is below nought.

If one may ask whatever one could think of, one hand can do its row operations by itself: a third
thing takes a step with the thing at `i` and then says yes to a row; three kinds of this make a row
operation.

*Further files* (not here). `AnyNumberAlgebraLess`, `AnyNumberAlgebraBasis` and `AnyNumberAlgebraOne`: which
conditions are not needed. `AnyNumberAlgebraUnasked`: joint 2, and that no question has to be asked
at all if limits are counted in. `AnyNumberAlgebraNeeded`, `AnyNumberAlgebraLimits` and
`AnyNumberAlgebraNearly`: examples that show which conditions are needed.
-/

namespace HalfATrade.AnyNumber.Algebra

open Matrix Complex
open scoped ComplexOrder

variable {N : ℕ} {K : (n : ℕ) → Set (Mat N n)}

/-- What can be done to `n` things, from the two demands. -/
theorem moves_of (hstep : ∀ n, ∀ R ∈ K n, ∀ i j, i ≠ j → halfAt i j * R * (halfAt i j)ᴴ ∈ K n)
    (hhand : OneHand K) (n : ℕ) : Moves (K n) where
  hand := fun i a b hab s R hR => hhand n R hR i a b hab s
  half := fun i j hij R hR => hstep n R hR i j hij

/-- One corner with one more in a corner, on its own, is a corner. -/
theorem corner_with_one_more {n : ℕ} (p : Fin (n + 1) → Fin N) (t : ℝ) :
    withOneMore (Matrix.single (fun i => p i.castSucc) (fun i => p i.castSucc) 1)
      (t • Matrix.single (p (Fin.last n)) (p (Fin.last n)) 1) = t • Matrix.single p p (1 : ℂ) := by
  have key : ∀ k : Fin (n + 1) → Fin N,
      ((fun i : Fin n => p i.castSucc) = (fun i : Fin n => k i.castSucc) ∧
        p (Fin.last n) = k (Fin.last n)) ↔ p = k := by
    intro k
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      exact Fin.lastCases h2 (fun j => congrFun h1 j) i
    · rintro rfl; exact ⟨rfl, rfl⟩
  ext k l
  by_cases hk : p = k
  · subst hk
    by_cases hl : p = l
    · subst hl; simp [withOneMore]
    · have h := fun h => hl ((key l).mp h)
      rw [imp_false, not_and_or] at h
      rcases h with h | h <;> simp [withOneMore, Matrix.single_apply, h, hl]
  · have h := fun h => hk ((key k).mp h)
    rw [imp_false, not_and_or] at h
    rcases h with h | h <;> simp [withOneMore, Matrix.single_apply, h, hk]

/-- A corner is not below nought, in any size from nought on. -/
theorem corner_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) {t : ℝ} (ht : 0 ≤ t) :
    (t • Matrix.single p p (1 : ℂ)).PosSemidef := by
  have h1 : (Matrix.single p p (1 : ℂ)).PosSemidef := by
    have := Matrix.posSemidef_vecMulVec_self_star (Pi.single p (1 : ℂ))
    rwa [← Pi.single_star, star_one, ← Matrix.single_eq_single_vecMulVec_single] at this
  exact h1.smul ht

/-- Every corner is there in every size. -/
theorem corners_there (h0 : ∀ R : Mat N 0, R.PosSemidef → R ∈ K 0)
    (halone : ∀ n, ∀ R ∈ K n, ∀ r : Matrix (Fin N) (Fin N) ℂ, r.PosSemidef →
      withOneMore R r ∈ K (n + 1)) :
    ∀ n, ∀ (p : Fin n → Fin N) (t : ℝ), 0 ≤ t → t • Matrix.single p p (1 : ℂ) ∈ K n := by
  intro n
  induction n with
  | zero => exact fun p t ht => h0 _ (corner_posSemidef p ht)
  | succ n ih =>
    intro p t ht
    rw [← corner_with_one_more]
    have h1 := ih (fun i => p i.castSucc) 1 zero_le_one
    rw [one_smul] at h1
    exact halone n _ h1 _ (corner_posSemidef _ ht)

/-- **The whole rim is there,** for any number of things, if each number from nought on is a way of
none, if any way can go with any way of one more, on its own at the end, if half the trade of any
two leads from ways to ways, and if row operations by one hand do. -/
theorem rim_there (h0 : ∀ R : Mat N 0, R.PosSemidef → R ∈ K 0)
    (halone : ∀ n, ∀ R ∈ K n, ∀ r : Matrix (Fin N) (Fin N) ℂ, r.PosSemidef →
      withOneMore R r ∈ K (n + 1))
    (hstep : ∀ n, ∀ R ∈ K n, ∀ i j, i ≠ j → halfAt i j * R * (halfAt i j)ᴴ ∈ K n)
    (hhand : OneHand K) (n : ℕ) (v : (Fin n → Fin N) → ℂ) : vecMulVec v (star v) ∈ K n := by
  have hrows := fun p q => (moves_of hstep hhand n).all_rows (p := p) (q := q)
  have hcorner := corners_there h0 halone n
  by_cases hv : v = 0
  · subst hv
    have hall : ∀ m, (0 : Mat N m) ∈ K m := by
      intro m
      induction m with
      | zero => exact h0 _ PosSemidef.zero
      | succ m ih =>
        have := halone m _ ih 0 PosSemidef.zero
        convert this using 1
        ext k l
        simp [withOneMore]
    simpa using hall n
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
    exact rim_from_corner hrows (hcorner p) hp

/-- **All are there.** Let `K n` be a set of matrices of `n` things with `N` levels, for each `n`.
If each number from nought on is a way of none, if any way can go with any way of one more, on its
own at the end, if sums of ways are ways, if half the trade of any two leads from ways to ways, and
if row operations by one hand do, then each matrix that is not below nought is a way, for any number
of things. -/
theorem all_there (h0 : ∀ R : Mat N 0, R.PosSemidef → R ∈ K 0)
    (halone : ∀ n, ∀ R ∈ K n, ∀ r : Matrix (Fin N) (Fin N) ℂ, r.PosSemidef →
      withOneMore R r ∈ K (n + 1))
    (hadd : ∀ n, ∀ R ∈ K n, ∀ S ∈ K n, R + S ∈ K n)
    (hstep : ∀ n, ∀ R ∈ K n, ∀ i j, i ≠ j → halfAt i j * R * (halfAt i j)ᴴ ∈ K n)
    (hhand : OneHand K) (n : ℕ) (R : Mat N n) (hR : R.PosSemidef) : R ∈ K n :=
  posSemidef_sum (hadd n) (rim_there h0 halone hstep hhand n) hR

/-- What is not below nought and not nought has a number other than nought on its diagonal. -/
theorem some_diag {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (h0 : A ≠ 0) :
    ∃ a, A a a ≠ 0 := by
  by_contra h
  push Not at h
  exact h0 (hA.trace_eq_zero_iff.mp (by simp [Matrix.trace, h]))

/-- A number on the diagonal of what is not below nought is a real number from nought on. -/
theorem diag_real {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (a : ι) :
    ∃ c : ℝ, 0 ≤ c ∧ A a a = c := by
  have h1 : 0 ≤ A a a := hA.diag_nonneg
  have h2 : ((A a a).re : ℂ) = A a a :=
    Complex.ext rfl (by simpa using (Complex.le_def.mp h1).2)
  exact ⟨(A a a).re, by simpa using (Complex.le_def.mp h1).1, h2.symm⟩

/-- **No others.** Let `K n` be a set of matrices of `n` things with `N` levels, for each `n`. If no
way of none is below nought, if the last of the things can be heard with one answer `A` that is not
below nought and not nought, if half the trade of any two leads from ways to ways, and if row
operations by one hand do, then no way is below nought, for any number of things. -/
theorem no_others {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) (hA0 : A ≠ 0)
    (h0 : ∀ R ∈ K 0, R.PosSemidef)
    (hheard : ∀ n, ∀ R ∈ K (n + 1), leftOnce (Fin.last n) R A ∈ K n)
    (hstep : ∀ n, ∀ R ∈ K n, ∀ i j, i ≠ j → halfAt i j * R * (halfAt i j)ᴴ ∈ K n)
    (hhand : OneHand K) (n : ℕ) (R : Mat N n) (hR : R ∈ K n) : R.PosSemidef := by
  have hrows := fun p q => (moves_of hstep hhand n).otherSide.all_rows (p := p) (q := q)
  obtain ⟨a, ha⟩ := some_diag hA hA0
  obtain ⟨c, hc, hc'⟩ := diag_real hA a
  have hc0 : 0 < c := lt_of_le_of_ne hc fun h => ha (by rw [hc', ← h]; simp)
  refine posSemidef_of_rules (fun v => ?_) hR
  refine rim_from_some hrows rules_closed (fun P hP t ht => rules_size hP t ht)
    (answers_rule h0 hheard n) (q := fun _ => a) (pow_pos hc0 n) ?_ v
  rw [each_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc']
  push_cast
  rfl

/-- Among enough answers there is one that is not nought, if there is a level at all. -/
theorem not_only_nought (hN : 0 < N) {F : Set (Matrix (Fin N) (Fin N) ℂ)} (hF : EnoughAnswers F) :
    ∃ A ∈ F, A ≠ 0 := by
  obtain ⟨A, hA⟩ := hF.some_answer
  by_cases h : A = 0
  · refine ⟨1 - A, hF.opposite A hA, ?_⟩
    rw [h, sub_zero]
    intro h1
    have : (1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = 0 := by rw [h1]; rfl
    rw [Matrix.one_apply_eq] at this
    exact one_ne_zero this
  · exact ⟨A, hA, h⟩

end HalfATrade.AnyNumber.Algebra

/-! ## The two joints -/

namespace HalfATrade.AnyNumber

open Matrix Complex
open scoped ComplexOrder

/-- **Joint 3, all are reached.** Let `N` be two at least, let `K` be cones for any number of
things, heard with the answers `F`, and let `F` be enough answers. If row operations by one hand
lead from ways to ways, whatever else there is, then for each number of things the ways are all
matrices that are not below nought, and no others. -/
theorem all_reached : AllReached := by
  intro N hN F K hK hF hhand n R
  obtain ⟨A, hA, hA0⟩ := Algebra.not_only_nought (by omega) hF
  constructor
  · intro hR
    exact Algebra.no_others (hF.not_below A hA) hA0 (fun R hR => (hK.none_there R).mp hR)
      (fun n R hR => hK.heard n R hR _ A hA) hK.step hhand n R hR
  · intro hR
    exact Algebra.all_there (fun R hR => (hK.none_there R).mpr hR) hK.alone hK.add hK.step
      hhand n R hR

/-- **Joint 1, one hand by itself if whatever one could think of may be asked.** Let `N` be two at
least, let `K` be cones for any number of things, heard with the answers `F`, let `F` be enough
answers, and let `F` hold each matrix that is not below nought and whose opposite is not below
nought. Then row operations by one hand lead from ways to ways, whatever else there is. -/
theorem hand_whatever_asked : HandWhateverAsked := by
  intro N _ F K hK _ hall n R hR i a b hab s
  refine Algebra.hand_from_asked (K := K n) (K' := K (n + 1)) i
    (fun R hR t ht => hK.size n R hR t ht)
    (fun R hR c => hK.alone n R hR _ (Matrix.posSemidef_vecMulVec_self_star c))
    (fun R hR => hK.step (n + 1) R hR _ _ (Fin.castSucc_lt_last i).ne)
    (fun R hR j => ?_) hab s R hR
  exact hK.heard n R hR _ _ (hall _ (Algebra.row_answer j).1 (Algebra.row_answer j).2)

end HalfATrade.AnyNumber
