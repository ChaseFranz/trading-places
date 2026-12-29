import TradingPlaces.Proof.FourDemandsWorldsFaces

/-!
# Four demands: dice whose steps move faces (part 5)

**What is proved here.** Let a rule `g` be given: where the one die shows `k` and the other `l`, a
step brings the one to `g k l` and the other to `g l k`. `die g` is the kind of thing with all
odds of the faces as ways and this step. `sureDie g` has the same step, but only the sure faces as
ways.

* `die_rows`: all that comes of steps of dice is told by odds of rows of faces. `sureDie_rows`: if
  one begins with sure faces, it is always one row of sure faces.
* `die_meets`, `sureDie_meets`: if two moves by the rule are the trade, then both kinds meet the
  demands 0, 1 and 2, and neither meets the demand 3.
* `sureDie_alike`: if the rule also leaves equal faces where they are, then in the world of sure
  faces two that are alike are left as they are.
* `sureDie_settled`: but if a toss has settled which of two unlike faces is where, a step changes
  something, for each two unlike faces.
* `die_not_alike`: with all odds as ways, not even two that are alike are always left as they are.
-/

namespace HalfATrade

variable {d n : ℕ} {g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)}

/-! ## The kinds -/

/-- **A die, and a step that moves faces.** The die has `d + 2` faces and is asked for each face
but the last whether it is this one. All odds of the faces are ways. Where the one shows `k` and
the other `l`, a step brings the one to `g k l` and the other to `g l k`. -/
noncomputable def die (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) :
    KindOfThing (Fin (d + 1)) where
  ways := {x | ∃ c, Odds c ∧ byOdds c = x}
  step := stepOfFaces fun k l => onTheirOwn (faceUp (g k l)) (faceUp (g l k))

/-- **The same die with sure ways only:** it always shows one face for sure. -/
noncomputable def sureDie (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) :
    KindOfThing (Fin (d + 1)) where
  ways := Set.range faceUp
  step := (die g).step

/-- A sure face is one of the ways of a die with all odds. -/
theorem sure_is_way (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) :
    (sureDie g).ways ⊆ (die g).ways := by
  rintro _ ⟨k, rfl⟩
  exact ⟨_, odds_single k, byOdds_single k⟩

/-- What a step does to two dice that show the faces `k` and `l` for sure. -/
theorem die_step (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (k l : Fin (d + 2)) :
    (die g).step (onTheirOwn (faceUp k) (faceUp l)) =
      onTheirOwn (faceUp (g k l)) (faceUp (g l k)) :=
  stepOfFaces_sure _ k l

/-! ## The demand 0: all that comes of steps -/

/-- Where a row of faces goes if the dice at `i` and `j` take a step. -/
def movedFaces (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (i j : Fin n)
    (f : Fin n → Fin (d + 2)) : Fin n → Fin (d + 2) :=
  Function.update (Function.update f i (g (f i) (f j))) j (g (f j) (f i))

/-- **Sure faces stay sure.** Begin with dice that each show a face for sure, and let any two take
a step, as often as one likes: it is always a row of sure faces. -/
theorem sureDie_rows {w : Row (Fin (d + 1)) n} (h : ComesOfSteps (sureDie g) w) :
    ∃ f : Fin n → Fin (d + 2), (allApart fun i => faceUp (f i)) = w := by
  induction h with
  | apart x h =>
    choose f hf using h
    exact ⟨f, congrArg allApart (funext hf)⟩
  | step i j hij _ ih =>
    obtain ⟨f, rfl⟩ := ih
    exact ⟨movedFaces g i j f, (stepAmong_sure hij (die_step g (f i) (f j))).symm⟩

/-- **All is told by odds of rows of faces.** Begin with dice that are each on their own, each
with odds of its own, and let any two take a step, as often as one likes: how likely all answers
are is always told by odds of rows of faces. -/
theorem die_rows {w : Row (Fin (d + 1)) n} (h : ComesOfSteps (die g) w) :
    ∃ m : (Fin n → Fin (d + 2)) → ℝ, Odds m ∧
      (∑ f, m f • allApart fun i => faceUp (f i)) = w := by
  induction h with
  | apart x h =>
    choose c hc hx using h
    exact ⟨_, odds_product hc, by rw [← allApart_byOdds, funext hx]⟩
  | step i j hij _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    refine ⟨fun e => ∑ f with movedFaces g i j f = e, m f,
      ⟨fun e => Finset.sum_nonneg fun f _ => hm.1 f, ?_⟩, ?_⟩
    · rw [Finset.sum_fiberwise, hm.2]
    · rw [stepAmong_mix]
      refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ (movedFaces g i j) _)
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [stepAmong_sure hij (die_step g (f i) (f j))]
      have h1 : movedFaces g i j f = e := (Finset.mem_filter.mp hf).2
      rw [← h1]
      rfl

/-- Dice meet the demand 0, by chance, whatever happens, whatever the rule is by which a step
moves the faces. -/
theorem die_by_chance (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) : Asks (die g) 0 := by
  intro n w h
  obtain ⟨m, hm, rfl⟩ := die_rows h
  exact chances_of_mix hm.1 hm.2 fun f => chances_of_allApart fun i => chances_of_faceUp (f i)

theorem sureDie_by_chance (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) : Asks (sureDie g) 0 := by
  intro n w h
  obtain ⟨f, rfl⟩ := sureDie_rows h
  exact chances_of_allApart fun i => chances_of_faceUp (f i)

/-! ## The demand 1 -/

/-- The face that is asked for and the last face differ in this question alone. -/
theorem faces_differ (q : Fin (d + 1)) : faceUp q.castSucc q ≠ faceUp (Fin.last (d + 1)) q ∧
    ∀ p, p ≠ q → faceUp q.castSucc p = faceUp (Fin.last (d + 1)) p := by
  constructor
  · intro h
    have h1 := congrFun h true
    rw [faceUp_yes, faceUp_yes, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last q).ne'] at h1
    exact one_ne_zero h1
  · intro p hp
    have h1 : q.castSucc ≠ p.castSucc := fun h => hp (Fin.castSucc_injective _ h).symm
    funext a
    cases a
    · rw [faceUp_no, faceUp_no, ite_eq_right h1, ite_eq_right (Fin.castSucc_lt_last p).ne']
    · rw [faceUp_yes, faceUp_yes, ite_eq_right h1, ite_eq_right (Fin.castSucc_lt_last p).ne']

/-- If all sure faces are ways of one thing, each question asks for something of its own. -/
theorem asks_one_of_faces {K : KindOfThing (Fin (d + 1))} (h : ∀ k, faceUp k ∈ K.ways) :
    Asks K 1 := fun q =>
  ⟨_, h q.castSucc, _, h (Fin.last (d + 1)), (faces_differ q).1, (faces_differ q).2⟩

/-! ## The demand 2 -/

/-- If two steps are the trade for sure faces, they are the trade for all odds. -/
theorem twice_byOdds {T : Both (Fin (d + 1)) →ₗ[ℝ] Both (Fin (d + 1))}
    (h : ∀ k l, T (T (onTheirOwn (faceUp k) (faceUp l))) = onTheirOwn (faceUp l) (faceUp k))
    (c e : Fin (d + 2) → ℝ) :
    T (T (onTheirOwn (byOdds c) (byOdds e))) = onTheirOwn (byOdds e) (byOdds c) := by
  rw [onTheirOwn_byOdds, onTheirOwn_byOdds, Finset.sum_comm]
  simp only [map_sum, map_smul, h]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

/-- If two moves by the rule are the trade, two steps are the trade for two sure faces. -/
theorem die_twice (hg : ∀ k l, g (g k l) (g l k) = l) (k l : Fin (d + 2)) :
    (die g).step ((die g).step (onTheirOwn (faceUp k) (faceUp l))) =
      onTheirOwn (faceUp l) (faceUp k) := by
  rw [die_step, die_step, hg k l, hg l k]

/-! ## The demand 3 -/

/-- **A toss that has settled which is where is not left alone.** Let two moves by the rule be the
trade. Then for each two unlike faces `k` and `l`: if a toss has settled which die shows `k` and
which `l`, a step changes something. -/
theorem die_settled (hg : ∀ k l, g (g k l) (g l k) = l) {k l : Fin (d + 2)} (hkl : k ≠ l) :
    (die g).step (eitherWay (faceUp k) (faceUp l)) ≠ eitherWay (faceUp k) (faceUp l) := by
  intro h
  rw [eitherWay_eq, map_smul, map_add, die_step, die_step] at h
  have h1 := congrArg (readTwo k l) h
  simp only [map_smul, map_add, readTwo_onTheirOwn, readFace_faceUp, smul_eq_mul] at h1
  simp only [ite_true, ite_eq_right hkl, zero_mul, add_zero, mul_one] at h1
  by_cases a1 : k = g k l
  · by_cases a2 : l = g l k
    · have h2 := hg k l
      rw [← a1, ← a2, ← a1] at h2
      exact hkl h2
    · by_cases a3 : k = g l k
      · by_cases a4 : l = g k l
        · exact hkl (a1.trans a4.symm)
        · simp [a2, a4] at h1
      · simp [a2, a3] at h1
  · by_cases a3 : k = g l k
    · by_cases a4 : l = g k l
      · have h2 := hg k l
        rw [← a3, ← a4, ← a3] at h2
        exact hkl h2
      · simp [a1, a4] at h1
    · simp [a1, a3] at h1

/-! ## What the dice meet, and what not -/

/-- **Which demands a die meets.** Let two moves by the rule be the trade. The die with `d + 2`
faces, with all odds of its faces as ways, and with a step that moves the faces by this rule meets
the demands 0, 1 and 2. It does not meet the demand 3: *nothing to trade, nothing happens*. -/
theorem die_meets (hg : ∀ k l, g (g k l) (g l k) = l) (i : Fin 4) : Asks (die g) i ↔ i ≠ 3 := by
  constructor
  · rintro h rfl
    have h0 : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 := Fin.last_pos.ne'
    exact die_settled hg h0 (h _ (sure_is_way g ⟨_, rfl⟩) _ (sure_is_way g ⟨_, rfl⟩))
  · intro hi
    fin_cases i
    · exact die_by_chance g
    · exact asks_one_of_faces fun k => sure_is_way g ⟨k, rfl⟩
    · rintro _ ⟨c, -, rfl⟩ _ ⟨e, -, rfl⟩
      exact twice_byOdds (die_twice hg) c e
    · exact absurd rfl hi

/-- **Which demands a die with sure ways only meets.** Let two moves by the rule be the trade. The
die with `d + 2` faces that always shows one face for sure, with a step that moves the faces by
this rule, meets the demands 0, 1 and 2, and not the demand 3. -/
theorem sureDie_meets (hg : ∀ k l, g (g k l) (g l k) = l) (i : Fin 4) :
    Asks (sureDie g) i ↔ i ≠ 3 := by
  constructor
  · rintro h rfl
    have h0 : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 := Fin.last_pos.ne'
    exact die_settled hg h0 (h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩)
  · intro hi
    fin_cases i
    · exact sureDie_by_chance g
    · exact asks_one_of_faces fun k => ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
      exact die_twice hg k l
    · exact absurd rfl hi

/-- **Two that are surely alike are left as they are,** if the rule leaves equal faces where they
are. The only ways are the sure faces. So the demand 3 cannot be put in the weaker form that
speaks only of two that are alike, unless something is said of tosses as well. -/
theorem sureDie_alike (hs : ∀ k, g k k = k) : ∀ x ∈ (sureDie g).ways,
    (sureDie g).step (onTheirOwn x x) = onTheirOwn x x := by
  rintro _ ⟨k, rfl⟩
  exact (die_step g k k).trans (by rw [hs])

/-- **But a toss that has settled which is where is not left alone:** if two moves by the rule are
the trade, this is so for each two different ways of the die with sure ways only. -/
theorem sureDie_settled (hg : ∀ k l, g (g k l) (g l k) = l) : ∀ x ∈ (sureDie g).ways,
    ∀ y ∈ (sureDie g).ways, x ≠ y → (sureDie g).step (eitherWay x y) ≠ eitherWay x y := by
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
  exact die_settled hg fun hkl => h (congrArg faceUp hkl)

/-- A toss between two ways of a die is a way of the die. -/
theorem die_toss (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) : ∀ x ∈ (die g).ways,
    ∀ y ∈ (die g).ways, ∀ c, 0 ≤ c → c ≤ 1 → tossOne c x y ∈ (die g).ways := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ c h0 h1
  refine ⟨fun k => c * a k + (1 - c) * b k, ⟨fun k => ?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg h0 (ha.1 k)) (mul_nonneg (sub_nonneg.mpr h1) (hb.1 k))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha.2, hb.2]
    ring
  · funext q e
    simp only [byOdds, tossOne, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **With all odds not even two that are alike are always left as they are:** if two moves by the
rule are the trade, there is a way `x` of the die such that a step changes something for two dice
that are both in this way, each on its own. -/
theorem die_not_alike (hg : ∀ k l, g (g k l) (g l k) = l) :
    ∃ x ∈ (die g).ways, (die g).step (onTheirOwn x x) ≠ onTheirOwn x x := by
  by_contra h
  push Not at h
  have h1 := (three_iff_alike fun x hx y hy =>
    die_toss g x hx y hy (1 / 2) (by norm_num) (by norm_num)).mpr h
  exact (die_meets hg 3).mp h1 rfl

end HalfATrade
