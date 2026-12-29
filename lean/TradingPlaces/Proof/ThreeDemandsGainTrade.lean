import TradingPlaces.Proof.ThreeDemandsNoneNothing

/-!
# What shows as a trade is a trade (part 5)

**What is proved here.** Let whatever comes about come by chance. Let something be done with any
two things that are each on their own, and let it go by fixed sums. Afterwards let each of the
two, looked at *by itself*, show what the other showed before. Then it is the trade of the two, in
full: nothing ties the one to the other afterwards (`trade_of_shown`). What is done can be one
step, or two, or any number of them.

The list of questions can be as long as one likes, also without end. And a thing may be in one way
only.

**The way, in plain words.** The one shows afterwards the way `y`, which the other showed before,
and the other shows the way `x`. Now the other is asked a question and says yes. How likely that
is, is told by `x` alone, whatever `y` is; call it `c`. Let `M y` be the way in which the one is
then. It can come about, as `y` can, and it goes with `y` by fixed sums. And `y` is a toss between
`M y`, with the chance `c`, and the way in which the one is if the other says no.

Is some answer more likely in `M y` than in `y`? Suppose it is, for some `y`. Take a `y` for which
it gains nearly as much as it ever does. The gain of `y` is a toss between the gain of `M y` and
that of another way, which is no more than the largest. So `M y` gains nearly as much again, and
so does the next, and the next. After enough times the answer would be more likely than sure. So
nothing is ever gained, and in the same way nothing is ever lost. So `M y` is `y`: what the other
says tells nothing of the one. So the two are each on their own, and that is the trade.

The rim of the ways that can come about is not needed, nor ways that no toss can make, nor a scalar
product; only that bounded numbers have a least bound. The first proof of this went by way of proper
cones and the ways on their rim (`Weak.twice`, for things that meet the third demand, too).
-/

namespace HalfATrade.Gain

open AnyNumber Gather Three.LeftOut

/-! ## No drift -/

/-- **Nothing is gained.** `M` takes each member `y` of `K` to a member of `K`, and `y` is a toss
between `M y`, with the chance `c` above nought, and some other member of `K`. Let `e` be a linear
number that stays within fixed bounds on `K`. Then `M` does not make it larger. -/
theorem no_gain {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {M : V →ₗ[ℝ] V}
    {e : V →ₗ[ℝ] ℝ} {c B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hM : ∀ y ∈ K, M y ∈ K ∧ ∃ z ∈ K, y = c • M y + (1 - c) • z) (hB : ∀ y ∈ K, |e y| ≤ B) :
    ∀ y ∈ K, e (M y) ≤ e y := by
  intro y0 hy0
  by_contra hlt
  push Not at hlt
  -- the gain, and the least number `A` that it never goes beyond
  set d : V → ℝ := fun y => e (M y) - e y with hd
  have hB2 : ∀ y ∈ K, d y ≤ 2 * B := fun y hy => by
    have h1 := abs_le.1 (hB y hy)
    have h2 := abs_le.1 (hB _ (hM y hy).1)
    simp only [hd]
    linarith
  obtain ⟨A, hA⟩ := Real.exists_isLUB (s := d '' K) ⟨_, y0, hy0, rfl⟩
    ⟨2 * B, by rintro _ ⟨y, hy, rfl⟩; exact hB2 y hy⟩
  have hA1 : ∀ y ∈ K, d y ≤ A := fun y hy => hA.1 ⟨y, hy, rfl⟩
  have hA0 : 0 < A := lt_of_lt_of_le (sub_pos.2 hlt) (hA1 y0 hy0)
  -- so many times that the bounds would be broken, and a `y` that gains nearly `A`
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * B + 1) / A)
  have hn' : 2 * B + 1 < n * A := (div_lt_iff₀ hA0).1 hn
  set D : ℝ := ∑ j ∈ Finset.range n, c⁻¹ ^ j with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => by positivity
  obtain ⟨_, ⟨y, hy, rfl⟩, hy1, -⟩ :=
    hA.exists_between (sub_lt_self A (by positivity : 0 < 1 / (D + 1)))
  -- from `y` on, with `M` again and again
  let p : ℕ → V := fun j => M^[j] y
  have hp : ∀ j, p (j + 1) = M (p j) := fun j => Function.iterate_succ_apply' _ _ _
  have hK : ∀ j, p j ∈ K := by
    intro j
    induction j with
    | zero => exact hy
    | succ j ih => rw [hp]; exact (hM _ ih).1
  have low : ∀ j, A - (A - d y) * c⁻¹ ^ j ≤ d (p j) := by
    intro j
    induction j with
    | zero => simp [p]
    | succ j ih =>
      obtain ⟨h1, z, hz, h2⟩ := hM _ (hK j)
      have h3 : d (p j) = c * d (M (p j)) + (1 - c) * d z := by
        have h4 := congrArg (fun v => e (M v) - e v) h2
        simp only [map_add, map_smul, smul_eq_mul] at h4
        simp only [hd]
        linarith
      have h5 := mul_le_mul_of_nonneg_left (hA1 z hz) (sub_nonneg.2 hc1)
      have h6 : c * (A - (A - d y) * c⁻¹ ^ (j + 1)) ≤ c * d (M (p j)) := by
        have h7 : c * (A - (A - d y) * c⁻¹ ^ (j + 1)) = c * A - (A - d y) * c⁻¹ ^ j := by
          rw [pow_succ]
          field_simp
        rw [h7]
        linarith
      rw [hp]
      exact le_of_mul_le_mul_left h6 hc
  have all : ∑ j ∈ Finset.range n, d (p j) = e (p n) - e y := by
    have h1 := Finset.sum_range_sub (fun j => e (p j)) n
    simp only [hp] at h1
    exact h1
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => low j
  rw [all, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← hD] at h1
  have h2 := abs_le.1 (hB _ (hK n))
  have h3 := abs_le.1 (hB _ hy)
  have h4 : (A - d y) * D ≤ 1 := by
    have h5 : A - d y ≤ 1 / (D + 1) := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hD0
    have h7 : 1 / (D + 1) * D ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by linarith)]
      linarith
    linarith
  linarith

/-- **No drift.** Nothing is lost either. So `M` leaves each linear number that stays within fixed
bounds on `K` as it is there. -/
theorem no_drift {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {M : V →ₗ[ℝ] V}
    {e : V →ₗ[ℝ] ℝ} {c B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hM : ∀ y ∈ K, M y ∈ K ∧ ∃ z ∈ K, y = c • M y + (1 - c) • z) (hB : ∀ y ∈ K, |e y| ≤ B) :
    ∀ y ∈ K, e (M y) = e y := by
  intro y hy
  refine le_antisymm (no_gain hc hc1 hM hB y hy) ?_
  have h1 := no_gain (e := -e) hc hc1 hM (fun y hy => by simpa using hB y hy) y hy
  simpa using h1

/-! ## What shows as a trade is a trade -/

variable {Q : Type*} {W : Beginning Q}

/-- **Once the other has answered,** the one is in a way that can come about. Condition: whatever
comes about comes by chance. (Taken from `Three.LeftOut.left_of_one`.) -/
theorem heard_comes (h0 : AsksOfAny W 0) {s : Both Q} (hs : CanComeAbout W 2 (rowOfTwo s)) {q : Q}
    {b : Bool} (hM : otherSays s q b ≠ 0) : onceHeard s q b ∈ comeWays W := by
  have hc := chances_two_of_row (h0 _ _ hs)
  have e : ∀ (x : Fin 1 → Q) (a : Fin 1 → Bool), andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a =
      s (x 0) (a 0) q b := by
    intro x a
    simp only [andTheOneAt, rowOfTwo, Fin.insertNth_last']
    rfl
  have h1 := CanComeAbout.heard (n := 1) (Fin.last 1) q b (otherSays s q b) hM hs (by
    intro x
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp only [e, Fintype.sum_bool]
    exact hc.other_by_itself q b (x 0) q)
  have h3 : (fun x a => andTheOneAt (Fin.last 1) (rowOfTwo s) q b x a / otherSays s q b) =
      rowOfOne (onceHeard s q b) := by
    funext x a
    rw [e]
    rfl
  rw [h3] at h1
  exact h1

/-- What is left of the one when the other, asked `q`, has said `b`: as a linear map. -/
def left (q : Q) (b : Bool) : Both Q →ₗ[ℝ] Way Q where
  toFun s := fun p a => s p a q b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **What shows as a trade is a trade.** Let whatever comes about come by chance. Let `R` be a
linear map of pairs, such that this holds for any two things that are each on their own in ways
that can come about: what `R` makes of the two can come about; the other shows then what the one
showed before; and the one shows what the other showed. Then `R` is the trade of any such two, in
full. -/
theorem trade_of_shown (h0 : AsksOfAny W 0) (R : Both Q →ₗ[ℝ] Both Q)
    (hR : ∀ x ∈ comeWays W, ∀ y ∈ comeWays W, CanComeAbout W 2 (rowOfTwo (R (onTheirOwn x y))) ∧
      ∀ q b, otherSays (R (onTheirOwn x y)) q b = x q b ∧
        otherSays (trade (R (onTheirOwn x y))) q b = y q b) {x y : Way Q} (hx : x ∈ comeWays W)
    (hy : y ∈ comeWays W) : R (onTheirOwn x y) = onTheirOwn y x := by
  have c1 : ∀ {z}, z ∈ comeWays W → ChancesOfOne z := fun hz => chances_one_of_row (h0 1 _ hz)
  have c2 : ∀ {z}, z ∈ comeWays W → ChancesOfTwo (R (onTheirOwn x z)) := fun hz =>
    chances_two_of_row (h0 2 _ (hR x hx _ hz).1)
  -- both answers of the other together leave the one in the way it shows
  have both : ∀ {z}, z ∈ comeWays W → ∀ p a q b,
      R (onTheirOwn x z) p a q b + R (onTheirOwn x z) p a q (!b) = z p a := by
    intro z hz p a q b
    have h1 := (c2 hz).one_by_itself p a q p
    have h2 := ((hR x hx z hz).2 p a).2
    simp only [otherSays, trade] at h2
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  -- an answer that is never given leaves nothing
  have none : ∀ {z}, z ∈ comeWays W → ∀ q b, x q b = 0 → ∀ p a, R (onTheirOwn x z) p a q b = 0 := by
    intro z hz q b h p a
    have h1 := (c2 hz).other_by_itself q b p q
    have h2 := ((hR x hx z hz).2 q b).1
    simp only [otherSays] at h2
    have h3 := (c2 hz).not_below p true q b
    have h4 := (c2 hz).not_below p false q b
    cases a <;> linarith
  funext p a q b
  change _ = y p a * x q b
  have hq : x q b + x q (!b) = 1 := by
    have := (c1 hx).add_up q
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  by_cases hb : x q b = 0
  · rw [none hy q b hb, hb, mul_zero]
  by_cases hb' : x q (!b) = 0
  · have h1 := both hy p a q b
    rw [none hy q _ hb', add_zero] at h1
    rw [h1, show x q b = 1 by linarith, mul_one]
  have hc : 0 < x q b := lt_of_le_of_ne ((c1 hx).not_below q b) (Ne.symm hb)
  have hc' : 0 < x q (!b) := lt_of_le_of_ne ((c1 hx).not_below q _) (Ne.symm hb')
  -- each of the two answers can be given: no drift
  have h1 := no_drift (K := comeWays W) (M := (x q b)⁻¹ • (left q b ∘ₗ R ∘ₗ ownMap Q x))
    (e := LinearMap.proj a ∘ₗ LinearMap.proj p) (B := 1) hc (by linarith) (fun z hz => ?_)
    (fun z hz => ?_) y hy
  · have h2 : (x q b)⁻¹ * R (onTheirOwn x y) p a q b = y p a := h1
    rw [← h2]
    field_simp
  · obtain ⟨h2, h3⟩ := hR x hx z hz
    have e1 : ((x q b)⁻¹ • (left q b ∘ₗ R ∘ₗ ownMap Q x)) z =
        onceHeard (R (onTheirOwn x z)) q b := by
      funext p a
      change (x q b)⁻¹ * R (onTheirOwn x z) p a q b = R (onTheirOwn x z) p a q b / _
      rw [(h3 q b).1]
      ring
    rw [e1]
    refine ⟨heard_comes h0 h2 (by rw [(h3 q b).1]; exact hb), onceHeard (R (onTheirOwn x z)) q (!b),
      heard_comes h0 h2 (by rw [(h3 q _).1]; exact hb'), ?_⟩
    funext p a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onceHeard, (h3 q _).1]
    rw [show 1 - x q b = x q (!b) by linarith, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hb']
    exact (both hz p a q b).symm
  · change |z p a| ≤ 1
    have h2 := (c1 hz).add_up p
    have h3 := (c1 hz).not_below p true
    have h4 := (c1 hz).not_below p false
    rw [abs_le]
    cases a <;> constructor <;> linarith

end HalfATrade.Gain
