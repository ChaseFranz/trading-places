import TradingPlaces.Proof.FourDemandsWorldsDice

/-!
# Four demands: a step that moves only what sets the two apart (part 5)

**What is proved here.** Let a rule `g` move faces as in `FourDemandsWorldsDice.lean`. In the kind
`apartKind g` all chances are ways of one thing, and a step leaves alone what the two have in
common and moves by the rule what sets them apart.

* `apartKind_meets`: if two moves by the rule are the trade, this kind meets the demands 1, 2 and
  3.
* `apartKind_below`: but one step of two sure faces is enough for a chance below nought: less one
  half.
* `apartKind_fails`: so it does not meet the demand 0, by chance, whatever happens.

**The way, in plain words.** What the two have in common is the half of the sum of a table and its
trade, what sets them apart is the half of the difference. On the differences two moves are the
trade, and there the trade turns each into its opposite. All chances of one thing are told by
numbers for the faces that add up to one; for the last face the number may be below nought. The
demands 2 and 3 go along with sums, so it is enough to see them for sure faces.
-/

namespace HalfATrade

variable {d : ℕ} {g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)}

/-- **Only what sets the two apart moves.** Let the one show `k` and the other `l`. What they have
in common, half of this table and half of the traded one, stays. What sets them apart, half of the
difference of the two tables, moves by the rule `g`. -/
noncomputable def apartStep (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) :
    Both (Fin (d + 1)) →ₗ[ℝ] Both (Fin (d + 1)) :=
  stepOfFaces fun k l =>
    (1 / 2 : ℝ) • (onTheirOwn (faceUp k) (faceUp l) + onTheirOwn (faceUp l) (faceUp k)) +
      (1 / 2 : ℝ) • (onTheirOwn (faceUp (g k l)) (faceUp (g l k)) -
        onTheirOwn (faceUp (g l k)) (faceUp (g k l)))

/-- **The kind with all chances whose step moves only what sets the two apart.** There are `d + 1`
questions. -/
noncomputable def apartKind (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) :
    KindOfThing (Fin (d + 1)) where
  ways := {x | ChancesOfOne x}
  step := apartStep g

theorem apartStep_sure (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (k l : Fin (d + 2)) :
    apartStep g (onTheirOwn (faceUp k) (faceUp l)) =
      (1 / 2 : ℝ) • (onTheirOwn (faceUp k) (faceUp l) + onTheirOwn (faceUp l) (faceUp k)) +
        (1 / 2 : ℝ) • (onTheirOwn (faceUp (g k l)) (faceUp (g l k)) -
          onTheirOwn (faceUp (g l k)) (faceUp (g k l))) :=
  stepOfFaces_sure _ k l

/-- If two moves by the rule are the trade, two such steps are the trade for sure faces. -/
theorem apartStep_twice (hg : ∀ k l, g (g k l) (g l k) = l) (k l : Fin (d + 2)) :
    apartStep g (apartStep g (onTheirOwn (faceUp k) (faceUp l))) =
      onTheirOwn (faceUp l) (faceUp k) := by
  rw [apartStep_sure g k l, map_add, map_smul, map_smul, map_add, map_sub, apartStep_sure g k l,
    apartStep_sure g l k, apartStep_sure g (g k l) (g l k), apartStep_sure g (g l k) (g k l),
    hg k l, hg l k]
  module

/-- What a table and its trade have in common is left alone. -/
theorem apartStep_common (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (k l : Fin (d + 2)) :
    apartStep g (onTheirOwn (faceUp k) (faceUp l) + onTheirOwn (faceUp l) (faceUp k)) =
      onTheirOwn (faceUp k) (faceUp l) + onTheirOwn (faceUp l) (faceUp k) := by
  rw [map_add, apartStep_sure g k l, apartStep_sure g l k]
  module

/-! ## From sure faces to all chances -/

/-- If yes and no add up to one for the first question, the numbers read for the faces add up to
one. -/
theorem sum_readFace {x : Way (Fin (d + 1))} (h : x 0 true + x 0 false = 1) :
    ∑ k, readFace k x = 1 := by
  rw [Fin.sum_univ_castSucc, readFace_last, h]
  simp only [readFace_castSucc]
  ring

/-- **All chances are told by numbers for the faces.** If for each question yes and no add up to
one, then the way is told by the numbers that are read for the faces. (The one for the last face
may be below nought.) -/
theorem byOdds_readFace {x : Way (Fin (d + 1))} (h : ∀ q, x q true + x q false = 1) :
    byOdds (fun k => readFace k x) = x := by
  have h1 := sum_readFace (h 0)
  funext q a
  cases a
  · rw [byOdds_no, h1, readFace_castSucc]
    linarith [h q]
  · rw [byOdds_yes, readFace_castSucc]

/-- If a step leaves alone each toss that has settled which of two dice shows which face, then it
leaves alone each toss that has settled which of two is in which way, for all numbers of the
faces. -/
theorem either_byOdds {T : Both (Fin (d + 1)) →ₗ[ℝ] Both (Fin (d + 1))}
    (h : ∀ k l, T (onTheirOwn (faceUp k) (faceUp l) + onTheirOwn (faceUp l) (faceUp k)) =
      onTheirOwn (faceUp k) (faceUp l) + onTheirOwn (faceUp l) (faceUp k))
    (c e : Fin (d + 2) → ℝ) :
    T (eitherWay (byOdds c) (byOdds e)) = eitherWay (byOdds c) (byOdds e) := by
  have h1 : onTheirOwn (byOdds c) (byOdds e) + onTheirOwn (byOdds e) (byOdds c) =
      ∑ k, ∑ l, (c k * e l) •
        (onTheirOwn (faceUp k) (faceUp l) + onTheirOwn (faceUp l) (faceUp k)) := by
    rw [onTheirOwn_byOdds c e, onTheirOwn_byOdds e c, Finset.sum_comm (γ := Fin (d + 2))
      (f := fun k l => (e k * c l) • onTheirOwn (faceUp k) (faceUp l)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_add, mul_comm (e l)]
  rw [eitherWay_eq, map_smul, h1]
  simp only [map_sum, map_smul, h]

/-! ## What is met, and what not -/

/-- Each sure face is a way of one thing. -/
theorem faceUp_mem_apart (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (k : Fin (d + 2)) :
    faceUp k ∈ (apartKind g).ways := chances_of_faceUp k

/-- **The demands 1, 2 and 3 are met** by the kind with all chances whose step moves only what
sets the two apart, if two moves by the rule are the trade. -/
theorem apartKind_meets (hg : ∀ k l, g (g k l) (g l k) = l) (i : Fin 4) (hi : i ≠ 0) :
    Asks (apartKind g) i := by
  fin_cases i
  · exact absurd rfl hi
  · exact asks_one_of_faces (faceUp_mem_apart g)
  · intro x hx y hy
    have h := twice_byOdds (apartStep_twice hg) (fun k => readFace k x) fun k => readFace k y
    rwa [byOdds_readFace hx.add_up, byOdds_readFace hy.add_up] at h
  · intro x hx y hy
    have h := either_byOdds (apartStep_common g) (fun k => readFace k x) fun k => readFace k y
    rwa [byOdds_readFace hx.add_up, byOdds_readFace hy.add_up] at h

/-- **A chance below nought.** Let two moves by the rule be the trade. For each two different
questions `a` and `b` there are two faces, such that after one step of two that show these faces
for sure the chance of yes to `b` and yes to `a` is less one half. -/
theorem apartKind_below (hg : ∀ k l, g (g k l) (g l k) = l) {a b : Fin (d + 1)} (hab : a ≠ b) :
    ∃ k l, apartStep g (onTheirOwn (faceUp k) (faceUp l)) b true a true = -(1 / 2) := by
  have h0 : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective _ h)
  set k := g b.castSucc a.castSucc with hk
  set l := g a.castSucc b.castSucc with hl
  have h1 : g k l = a.castSucc := hg _ _
  have h2 : g l k = b.castSucc := hg _ _
  refine ⟨k, l, ?_⟩
  rw [apartStep_sure, h1, h2]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onTheirOwn, faceUp_yes,
    ite_true]
  rw [ite_eq_right h0]
  -- the two faces before the step are not the two faces after it
  have h3 : ¬(k = b.castSucc ∧ l = a.castSucc) := by
    rintro ⟨e1, e2⟩
    rw [e1, e2] at h1
    exact h0 (h1.symm.trans (hk.symm.trans e1))
  have h4 : ¬(l = b.castSucc ∧ k = a.castSucc) := by
    rintro ⟨e1, e2⟩
    rw [e1, e2] at h2
    exact h0 (e2.symm.trans (hk.trans h2))
  have h5 : ((if k = b.castSucc then (1 : ℝ) else 0) * if l = a.castSucc then 1 else 0) = 0 := by
    by_cases e1 : k = b.castSucc
    · rw [ite_eq_right fun e2 => h3 ⟨e1, e2⟩, mul_zero]
    · rw [ite_eq_right e1, zero_mul]
  have h6 : ((if l = b.castSucc then (1 : ℝ) else 0) * if k = a.castSucc then 1 else 0) = 0 := by
    by_cases e1 : l = b.castSucc
    · rw [ite_eq_right fun e2 => h4 ⟨e1, e2⟩, mul_zero]
    · rw [ite_eq_right e1, zero_mul]
  rw [h5, h6]
  norm_num

/-- A step of the only two there are is a step of two. -/
theorem stepAmong_two {Q : Type*} (T : Both Q →ₗ[ℝ] Both Q) (s : Both Q) :
    stepAmong T 0 1 (fun (y : Fin 2 → Q) a => s (y 0) (a 0) (y 1) (a 1)) =
      fun y a => T s (y 0) (a 0) (y 1) (a 1) := by
  funext y a
  have h : theTwoAt (fun (y : Fin 2 → Q) a => s (y 0) (a 0) (y 1) (a 1)) 0 1 y a = s := by
    funext p b q e
    simp [theTwoAt]
  rw [stepAmong, h]

/-- Two that are each on their own, written as a row. -/
theorem allApart_two {Q : Type*} (x : Fin 2 → Way Q) :
    allApart x = fun y a => onTheirOwn (x 0) (x 1) (y 0) (a 0) (y 1) (a 1) := by
  funext y a
  rw [allApart, Fin.prod_univ_two]
  rfl

/-- **The demand 0 is not met** by the kind with all chances whose step moves only what sets the
two apart, if two moves by the rule are the trade and there are two questions at least. -/
theorem apartKind_fails (hg : ∀ k l, g (g k l) (g l k) = l) {a b : Fin (d + 1)} (hab : a ≠ b) :
    ¬Asks (apartKind g) 0 := by
  intro h
  obtain ⟨k, l, hkl⟩ := apartKind_below hg hab
  have h1 := h 2 _ (.step 0 1 zero_ne_one (.apart ![faceUp k, faceUp l] fun i => by
    fin_cases i
    · exact faceUp_mem_apart g k
    · exact faceUp_mem_apart g l))
  have h2 := h1.not_below ![b, a] fun _ => true
  rw [allApart_two, stepAmong_two] at h2
  change 0 ≤ apartStep g (onTheirOwn (faceUp k) (faceUp l)) b true a true at h2
  rw [hkl] at h2
  norm_num at h2

end HalfATrade
