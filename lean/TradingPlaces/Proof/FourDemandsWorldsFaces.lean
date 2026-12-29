import TradingPlaces.Proof.FourDemandsWorlds

/-!
# Four demands: dice, told by the odds of their faces (part 5)

**What is proved here.** A die has `d + 2` faces, and for each face but the last it can be asked:
*is it this one?* So there are `d + 1` questions.

* `faceUp k`: the face `k` is up for sure. `byOdds c`: the way of a die by the odds `c` of its
  faces.
* `allApart_byOdds`: dice that are each on their own, each with odds of its own, are in the way
  that odds of rows of faces give.
* `stepOfFaces t`: the step that is told face by face; it is a linear map of all tables of two,
  and where the one shows `k` and the other `l`, for sure, the outcome is `t k l`
  (`stepOfFaces_sure`).
* `stepAmong_sure`: a step that leads from sure faces to sure faces does so among others as well.

**The way, in plain words.** The odds of the faces can be read from the chances of the answers by
a linear map: how likely the last face is up is what is missing to one when all others are counted
(`readFace`). So a step can be told face by face.
-/

namespace HalfATrade

variable {d n : ℕ}

/-! ## One die -/

/-- **The face `k` is up,** for sure. The die has `d + 2` faces, and it is asked for each face but
the last whether it is this one. -/
def faceUp (k : Fin (d + 2)) : Way (Fin (d + 1)) :=
  fun q a => if a = decide (k = q.castSucc) then 1 else 0

/-- **The way of a die by the odds of its faces:** the face `k` counts `c k` times. -/
def byOdds (c : Fin (d + 2) → ℝ) : Way (Fin (d + 1)) := ∑ k, c k • faceUp k

/-- **Odds:** not below nought, and adding up to one. -/
def Odds {F : Type*} [Fintype F] (m : F → ℝ) : Prop := (∀ f, 0 ≤ m f) ∧ ∑ f, m f = 1

theorem faceUp_yes (k : Fin (d + 2)) (q : Fin (d + 1)) :
    faceUp k q true = if k = q.castSucc then 1 else 0 := by
  by_cases h : k = q.castSucc <;> simp [faceUp, h]

theorem faceUp_no (k : Fin (d + 2)) (q : Fin (d + 1)) :
    faceUp k q false = if k = q.castSucc then 0 else 1 := by
  by_cases h : k = q.castSucc <;> simp [faceUp, h]

/-- A sure face answers by chance. -/
theorem chances_of_faceUp (k : Fin (d + 2)) : ChancesOfOne (faceUp k) where
  not_below q a := by
    unfold faceUp
    split_ifs <;> norm_num
  add_up q := by
    rw [faceUp_yes, faceUp_no]
    split_ifs <;> norm_num

theorem byOdds_yes (c : Fin (d + 2) → ℝ) (q : Fin (d + 1)) : byOdds c q true = c q.castSucc := by
  simp only [byOdds, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceUp_yes, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem byOdds_no (c : Fin (d + 2) → ℝ) (q : Fin (d + 1)) :
    byOdds c q false = ∑ k, c k - c q.castSucc := by
  have h : ∀ k, c k * faceUp k q false = c k - c k * faceUp k q true := by
    intro k
    rw [faceUp_yes, faceUp_no]
    split_ifs <;> ring
  have h1 := byOdds_yes c q
  simp only [byOdds, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, h1]

/-- With one face for sure the odds give the sure face. -/
theorem byOdds_single (k : Fin (d + 2)) : byOdds (Pi.single k 1) = faceUp k := by
  rw [byOdds, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, one_smul]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem odds_single {F : Type*} [Fintype F] [DecidableEq F] (k : F) :
    Odds (Pi.single k (1 : ℝ)) := by
  refine ⟨fun f => ?_, by simp⟩
  by_cases h : f = k
  · subst h
    simp
  · simp [h]

/-- A die with odds answers by chance. -/
theorem chances_of_byOdds {c : Fin (d + 2) → ℝ} (h : Odds c) : ChancesOfOne (byOdds c) where
  not_below q a := by
    have h1 : c q.castSucc ≤ ∑ k, c k :=
      Finset.single_le_sum (fun k _ => h.1 k) (Finset.mem_univ q.castSucc)
    cases a
    · rw [byOdds_no]
      linarith
    · rw [byOdds_yes]
      exact h.1 _
  add_up q := by
    rw [byOdds_yes, byOdds_no, h.2]
    ring

/-! ## Several dice -/

/-- Dice that are each on their own, the one at `i` with the odds `c i` of its faces, are in the
way that the odds of rows of faces give: a row of faces is as likely as the product says. -/
theorem allApart_byOdds (c : Fin n → Fin (d + 2) → ℝ) :
    allApart (fun i => byOdds (c i)) =
      ∑ f : Fin n → Fin (d + 2), (∏ i, c i (f i)) • allApart fun i => faceUp (f i) := by
  funext y a
  simp only [allApart, byOdds, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib

theorem odds_product {c : Fin n → Fin (d + 2) → ℝ} (h : ∀ i, Odds (c i)) :
    Odds fun f : Fin n → Fin (d + 2) => ∏ i, c i (f i) := by
  refine ⟨fun f => Finset.prod_nonneg fun i _ => (h i).1 _, ?_⟩
  rw [← Fintype.prod_sum fun i k => c i k]
  exact Finset.prod_eq_one fun i _ => (h i).2

/-- Two dice that are each on their own, told by the odds of their faces. -/
theorem onTheirOwn_byOdds (c e : Fin (d + 2) → ℝ) : onTheirOwn (byOdds c) (byOdds e) =
    ∑ k, ∑ l, (c k * e l) • onTheirOwn (faceUp k) (faceUp l) := by
  funext p a q b
  simp only [onTheirOwn, byOdds, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-! ## Reading the faces, and a step that is told face by face -/

/-- How likely the face `k` is up, read from the chances of the answers by a linear map. -/
def readFace (k : Fin (d + 2)) : Way (Fin (d + 1)) →ₗ[ℝ] ℝ :=
  Fin.lastCases (motive := fun _ => Way (Fin (d + 1)) →ₗ[ℝ] ℝ)
    { toFun := fun x => x 0 true + x 0 false - ∑ q, x q true
      map_add' := fun x y => by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
    (fun q =>
      { toFun := fun x => x q true
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) k

theorem readFace_last (x : Way (Fin (d + 1))) :
    readFace (Fin.last (d + 1)) x = x 0 true + x 0 false - ∑ q, x q true := by
  rw [readFace, Fin.lastCases_last]
  rfl

theorem readFace_castSucc (q : Fin (d + 1)) (x : Way (Fin (d + 1))) :
    readFace q.castSucc x = x q true := by
  rw [readFace, Fin.lastCases_castSucc]
  rfl

/-- If the face `l` is up for sure, the reading says one for `l` and nought for each other face. -/
theorem readFace_faceUp (k l : Fin (d + 2)) :
    readFace k (faceUp l) = if k = l then 1 else 0 := by
  cases k using Fin.lastCases with
  | cast q =>
    rw [readFace_castSucc, faceUp_yes]
    exact if_congr eq_comm rfl rfl
  | last =>
    rw [readFace_last, (chances_of_faceUp l).add_up]
    simp only [faceUp_yes]
    cases l using Fin.lastCases with
    | cast r =>
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last r).ne', sub_self]
      · intro q _ hq
        rw [ite_eq_right fun h => hq (Fin.castSucc_injective _ h).symm]
      · intro h
        exact absurd (Finset.mem_univ r) h
    | last =>
      rw [ite_eq_left rfl, Finset.sum_eq_zero fun q _ => ite_eq_right
        (Fin.castSucc_lt_last q).ne', sub_zero]

/-- How likely the one shows `k` and the other `l`, read from the chances of the pairs of answers
by a linear map. -/
def readTwo (k l : Fin (d + 2)) : Both (Fin (d + 1)) →ₗ[ℝ] ℝ where
  toFun s := readFace k fun p a => readFace l (s p a)
  map_add' s t := by
    rw [← map_add]
    congr 1
    funext p a
    exact map_add (readFace l) (s p a) (t p a)
  map_smul' c s := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext p a
    exact map_smul (readFace l) c (s p a)

theorem readTwo_onTheirOwn (k l : Fin (d + 2)) (x y : Way (Fin (d + 1))) :
    readTwo k l (onTheirOwn x y) = readFace k x * readFace l y := by
  have h1 : (fun p a => readFace l (onTheirOwn x y p a)) = readFace l y • x := by
    funext p a
    have h2 : onTheirOwn x y p a = x p a • y := rfl
    rw [h2, map_smul, smul_eq_mul, mul_comm]
    rfl
  change readFace k (fun p a => readFace l (onTheirOwn x y p a)) = _
  rw [h1, map_smul, smul_eq_mul, mul_comm]

/-- **A step that is told face by face:** where the one shows `k` and the other `l`, for sure, the
outcome is the table `t k l`. For all other tables it goes by the same sums. -/
noncomputable def stepOfFaces (t : Fin (d + 2) → Fin (d + 2) → Both (Fin (d + 1))) :
    Both (Fin (d + 1)) →ₗ[ℝ] Both (Fin (d + 1)) :=
  ∑ k, ∑ l, (readTwo k l).smulRight (t k l)

theorem stepOfFaces_sure (t : Fin (d + 2) → Fin (d + 2) → Both (Fin (d + 1))) (k l : Fin (d + 2)) :
    stepOfFaces t (onTheirOwn (faceUp k) (faceUp l)) = t k l := by
  simp only [stepOfFaces, LinearMap.sum_apply, LinearMap.smulRight_apply, readTwo_onTheirOwn,
    readFace_faceUp]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, one_smul]
  · intro l' _ hl
    rw [ite_eq_right hl, mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ l) h
  · intro k' _ hk
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [ite_eq_right hk, zero_mul, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-! ## A step among others -/

/-- **A step among things that are each on their own.** Let a step lead from two things, the one
in the way `x i` and the other in the way `x j`, each on its own, to two that are each on their
own again, in the ways `x'` and `y'`. Then a step of the ones at two different places `i` and `j`
among others that are each on their own does just this to the two, and the others stay. -/
theorem stepAmong_allApart {Q : Type*} {T : Both Q →ₗ[ℝ] Both Q} {x : Fin n → Way Q} {i j : Fin n}
    (hij : i ≠ j) {x' y' : Way Q} (h : T (onTheirOwn (x i) (x j)) = onTheirOwn x' y') :
    stepAmong T i j (allApart x) =
      allApart (Function.update (Function.update x i x') j y') := by
  funext y a
  rw [stepAmong, theTwoAt_allApart x hij, map_smul, h]
  simp only [Pi.smul_apply, smul_eq_mul, onTheirOwn, allApart]
  rw [prod_two_apart hij fun m => Function.update (Function.update x i x') j y' m (y m) (a m),
    Function.update_self, Function.update_of_ne hij, Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have h1 := Finset.ne_of_mem_erase hm
  have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

/-- A step that leads from the sure faces `f i` and `f j` to the sure faces `k` and `l` does so
among other dice with sure faces as well. The places `i` and `j` are different. -/
theorem stepAmong_sure {T : Both (Fin (d + 1)) →ₗ[ℝ] Both (Fin (d + 1))} {f : Fin n → Fin (d + 2)}
    {i j : Fin n} (hij : i ≠ j) {k l : Fin (d + 2)}
    (h : T (onTheirOwn (faceUp (f i)) (faceUp (f j))) = onTheirOwn (faceUp k) (faceUp l)) :
    stepAmong T i j (allApart fun m => faceUp (f m)) =
      allApart fun m => faceUp (Function.update (Function.update f i k) j l m) := by
  rw [stepAmong_allApart hij h]
  congr 1
  funext m
  by_cases h1 : m = j
  · subst h1
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h1, Function.update_of_ne h1]
    by_cases h2 : m = i
    · subst h2
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2]

end HalfATrade
