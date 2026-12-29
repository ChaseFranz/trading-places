import TradingPlaces.Proof.ThreeDemandsSentence
import TradingPlaces.Proof.ThreeDemandsLessTwo
import TradingPlaces.Proof.ThreeDemandsGain
import TradingPlaces.Proof.ThreeDemandsGainTwo
import TradingPlaces.Proof.ThreeDemandsGainEven
import TradingPlaces.Proof.ThreeDemandsGroupsSettled
import TradingPlaces.Statement

/-!
# Trading places in two equal steps: the theorems

Each claim of `Statement.lean` is proved here. The proofs of the other files speak of the same things in
words of their own (namespace `HalfATrade`). This file shows that those words and the words of
`Statement.lean` say the same, and joins the ends.
-/

namespace TradingPlaces

open Matrix
open scoped Kronecker ComplexOrder

variable {Q : Type*}

/-! ## The same words -/

/-- The same beginning, for the other files. -/
def old (W : Beginning Q) : HalfATrade.Beginning Q := ⟨W.groups, W.step⟩

/-- The same beginning, from the other files. -/
def new (W : HalfATrade.Beginning Q) : Beginning Q := ⟨W.groups, W.step⟩

theorem byChance_iff {n : ℕ} {w : Row Q n} : ByChance w ↔ HalfATrade.ChancesOfRow w :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem comes_iff {W : Beginning Q} {n : ℕ} {w : Row Q n} :
    CanComeAbout W n w ↔ HalfATrade.CanComeAbout (old W) n w := by
  constructor
  · intro h
    induction h with
    | there h => exact .there h
    | beside _ _ h1 h2 => exact .beside h1 h2
    | step i j hij _ h => exact .step i j hij h
    | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
    | asked i q b m hm _ hs h => exact .heard i q b m hm h hs
  · intro h
    induction h with
    | there h => exact .there h
    | beside _ _ h1 h2 => exact .beside h1 h2
    | step i j hij _ h => exact .step i j hij h
    | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
    | heard i q b m hm _ hs h => exact .asked i q b m hm h hs

theorem more_iff {W : Beginning Q} : MoreThanOneWay W ↔ HalfATrade.MoreThanOneWay (old W) := by
  simp only [MoreThanOneWay, HalfATrade.MoreThanOneWay, comes_iff]

theorem can_iff {W : Beginning Q} : Can W ↔ HalfATrade.TheSentence (old W) 0 := by
  simp only [Can, HalfATrade.TheSentence, comes_iff, byChance_iff]

/-- In each way of a single thing that comes about the chances of yes and no add up to one. -/
def AddUp (W : Beginning Q) : Prop :=
  ∀ v, CanComeAbout W 1 v → ∀ q, byItself v q true + byItself v q false = 1

theorem addUp_of_row {w : Row Q 1} (h : ∀ x, ∑ a, w x a = 1) (q : Q) :
    byItself w q true + byItself w q false = 1 := by
  have h1 := h fun _ => q
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at h1
  exact h1

theorem addUp_of_can {W : Beginning Q} (h : Can W) : AddUp W := fun v hv =>
  addUp_of_row (h 1 v hv).add_up

/-- Of two things that are each on their own the second shows its way. -/
theorem second_own {x y : Way Q} (hx : ∀ q, x q true + x q false = 1) (q : Q) (b : Bool) :
    HalfATrade.otherSays (HalfATrade.onTheirOwn x y) q b = y q b := by
  simp only [HalfATrade.otherSays, HalfATrade.onTheirOwn]
  linear_combination (y q b) * hx q

/-- Of two things that are each on their own the first shows its way. -/
theorem first_own {x y : Way Q} (hy : ∀ q, y q true + y q false = 1) (q : Q) (b : Bool) :
    HalfATrade.otherSays (HalfATrade.trade (HalfATrade.onTheirOwn x y)) q b = x q b := by
  simp only [HalfATrade.otherSays, HalfATrade.trade, HalfATrade.onTheirOwn]
  linear_combination (x q b) * hy q

/-- What the first and the second show, in both wordings. -/
theorem shows_iff {s : Both Q} {x y : Way Q} (hx : ∀ q, x q true + x q false = 1)
    (hy : ∀ q, y q true + y q false = 1) :
    (firstAlone s = x ∧ secondAlone s = y) ↔ HalfATrade.EachShowsTheSame s (HalfATrade.onTheirOwn x y) := by
  constructor
  · rintro ⟨h1, h2⟩ q b
    exact ⟨(congrFun (congrFun h2 q) b).trans (second_own hx q b).symm,
      (congrFun (congrFun h1 q) b).trans (first_own hy q b).symm⟩
  · intro h
    exact ⟨funext fun q => funext fun b => (h q b).2.trans (first_own hy q b),
      funext fun q => funext fun b => (h q b).1.trans (second_own hx q b)⟩

theorem trade_iff {W : Beginning Q} (h : AddUp W) :
    TradeInTwoSteps W ↔ HalfATrade.TheSentence (old W) 1 := by
  constructor
  · intro h1 v w hv hw
    exact (shows_iff (h w (comes_iff.2 hw)) (h v (comes_iff.2 hv))).1
      (h1 v w (comes_iff.2 hv) (comes_iff.2 hw))
  · intro h1 v w hv hw
    exact (shows_iff (h w hw) (h v hv)).2 (h1 v w (comes_iff.1 hv) (comes_iff.1 hw))

theorem alike_iff {W : Beginning Q} (h : AddUp W) :
    AlikeStay W ↔ HalfATrade.TheSentence (old W) 2 := by
  constructor
  · intro h1 v hv
    exact (shows_iff (h v (comes_iff.2 hv)) (h v (comes_iff.2 hv))).1 (h1 v (comes_iff.2 hv))
  · intro h1 v hv
    exact (shows_iff (h v hv) (h v hv)).2 (h1 v (comes_iff.1 hv))

theorem gain_iff {W : Beginning Q} : GainIsLoss W ↔ HalfATrade.GainIsLoss (old W) := by
  constructor
  · exact fun h v w hv hw => h v w (comes_iff.2 hv) (comes_iff.2 hw)
  · exact fun h v w hv hw => h v w (comes_iff.1 hv) (comes_iff.1 hw)

/-- The other files speak of two that are alike in the third part. For a finite list of questions this
comes to the same. -/
theorem sentence_iff [Finite Q] {W : Beginning Q} :
    TheSentence W ↔ ∀ i, HalfATrade.TheSentence (old W) i := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    have k0 := can_iff.1 h0
    have k1 := (trade_iff (addUp_of_can h0)).1 h1
    fin_cases i
    · exact k0
    · exact k1
    · exact (HalfATrade.gain_is_loss_iff_anyhow (old W) k0 k1).2 (gain_iff.1 h2)
  · intro h
    have h0 := can_iff.2 (h 0)
    exact ⟨h0, (trade_iff (addUp_of_can h0)).2 (h 1),
      gain_iff.2 ((HalfATrade.gain_is_loss_iff_anyhow (old W) (h 0) (h 1)).1 (h 2))⟩

/-! ## The same matrices -/

variable {N : ℕ}

theorem answer_eq (E : Q → Matrix (Fin N) (Fin N) ℂ) (q : Q) (a : Bool) :
    answer E q a = HalfATrade.Levels.answer E q a := by cases a <;> rfl

theorem density_iff {ι : Type*} [Fintype ι] {R : Matrix ι ι ℂ} :
    Density R ↔ HalfATrade.Levels.Density R := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem tellsAll_iff {E : Q → Matrix (Fin N) (Fin N) ℂ} : TellsAll E ↔ HalfATrade.TellsAll E := by
  have e : (fun o : Option Q => o.elim 1 E) = HalfATrade.Levels.withOne E := by
    funext o; cases o <;> rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun q a => answer_eq E q a ▸ h1 q a, e ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun q a => (answer_eq E q a).symm ▸ h1 q a, e.symm ▸ h2⟩

theorem answers_eq {n : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) (a : Fin n → Bool) :
    answers E x a = HalfATrade.answerOfRow E x a := by
  ext k l
  simp only [answers, HalfATrade.answerOfRow, Matrix.of_apply, answer_eq]

theorem ways_eq (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    quantumWays E n = HalfATrade.quantumRows E n := by
  ext w
  simp only [quantumWays, HalfATrade.quantumRows, Set.mem_ofPred_eq, answers_eq, density_iff]
  rfl

theorem swap_eq (N : ℕ) : swap N = HalfATrade.Levels.swap (Fin N) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swap, HalfATrade.Levels.swap, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.refl_apply, Prod.mk.injEq]
  exact if_congr and_comm rfl rfl

theorem halfSwap_eq (N : ℕ) : halfSwap N = HalfATrade.Levels.halfSwap (Fin N) := by
  rw [halfSwap, HalfATrade.Levels.halfSwap, swap_eq]

theorem table_eq (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    table E R = HalfATrade.Levels.table E R := by
  funext p a q b
  simp only [table, HalfATrade.Levels.table, answer_eq]

theorem half_iff {E : Q → Matrix (Fin N) (Fin N) ℂ} {T : Both Q →ₗ[ℝ] Both Q} :
    StepIsHalfTheTrade E T ↔ HalfATrade.StepIsHalfTheTrade E T := by
  simp only [StepIsHalfTheTrade, HalfATrade.StepIsHalfTheTrade, table_eq, halfSwap_eq]

/-- `halfSwap`, done twice, is the swap. -/
theorem halfSwap_twice (N : ℕ) : halfSwap N * halfSwap N = swap N := by
  have h1 : swap N * swap N = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [swap, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · simp only [and_self, ite_true]
      exact if_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ rfl rfl
    · intro y _ hy
      simp [hy.symm]
    · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hx.symm]
    · simp
  have hI := Complex.I_mul_I
  simp only [halfSwap, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h1]
  ext k l
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((1 / 2 : ℂ) * (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) k l - (1 / 2) * swap N k l) * hI

/-! ## The theorems -/

/-- **Theorem 1.** -/
theorem just_the_quantum_things : JustTheQuantumThings := by
  intro Q _ W h hm
  obtain ⟨N, hN, E, h1, h2, h3⟩ :=
    HalfATrade.the_sentence_is_enough Q (old W) (sentence_iff.1 h) (more_iff.1 hm)
  refine ⟨N, hN, E, tellsAll_iff.2 h1, half_iff.2 h2, fun n => ?_⟩
  rw [ways_eq, ← h3 n]
  simp only [comes_iff]

/-- **Theorem 2.** -/
theorem each_of_them : EachOfThem := by
  refine ⟨fun Q _ W N E hN hE hT hg hm => ?_, fun N hN => ?_⟩
  · exact sentence_iff.2 ((HalfATrade.the_sentence_just_these.1 Q (old W)).2 ⟨N, hN, E, tellsAll_iff.1 hE,
      half_iff.1 hT, fun n => ways_eq E n ▸ hg n, more_iff.1 hm⟩).1
  · obtain ⟨E, hE, W, h1, h2, h3, h4⟩ := HalfATrade.the_sentence_just_these.2 N hN
    refine ⟨E, tellsAll_iff.2 ⟨hE.1, hE.3⟩, new W, sentence_iff.2 h1, more_iff.2 h2, half_iff.2 h3, fun n => ?_⟩
    rw [ways_eq, ← h4 n]
    ext w
    exact comes_iff

/-- No quantum things: from the words of the other files to those of `Statement.lean`. -/
theorem not_quantum {W : Beginning Q}
    (h : ¬∃ (N : ℕ) (E : Q → Matrix (Fin N) (Fin N) ℂ), HalfATrade.TellsAll E ∧
      {x | HalfATrade.AnyNumber.rowOfOne x ∈ W.groups 1} ⊆ HalfATrade.quantumWays E) :
    ¬QuantumOneByOne W := by
  rintro ⟨N, E, hE, hw⟩
  refine h ⟨N, E, tellsAll_iff.1 hE, fun x h1 => ?_⟩
  have h2 := hw h1
  rw [ways_eq] at h2
  obtain ⟨R, hR, h3⟩ := h2
  have h4 : x = HalfATrade.byItself (HalfATrade.AnyNumber.rowOfOne x) := rfl
  rw [h4, ← h3, ← HalfATrade.AnyNumber.table_toOne]
  exact ⟨_, HalfATrade.AnyNumber.toOne_density.mpr hR, rfl⟩

/-- From a demand in full, ties counted in, to the part of the sentence that it stands for. -/
theorem part_of_full {W : HalfATrade.Beginning Q} {j : Fin 3} (h : HalfATrade.AsksOfAny W j) :
    HalfATrade.TheSentence W j :=
  (HalfATrade.theSentence_iff j).2 (HalfATrade.Weak.less_of_full j h)

end TradingPlaces

namespace HalfATrade

open AnyNumber Gather Matrix Levels Three.LeftOut

/-- **Dice are no quantum things.** Let each sure face of a die with `d + 2` faces be among some ways `S` of
one thing. Then there are no number of levels and no list of questions that tells all for which all of `S`
are ways of a quantum thing. (The die is asked for each face but the last whether it is this one.) -/
theorem faces_no_quantum_ways {d : ℕ} {S : Set (Way (Fin (d + 1)))} (h : ∀ k, faceUp k ∈ S) :
    ¬∃ (N : ℕ) (E : Fin (d + 1) → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧ S ⊆ quantumWays E := by
  rintro ⟨N, E, hE, hS⟩
  have h2 : FullList E := fullList_of_tellsAll hE fun q =>
    ⟨_, hS (h q.castSucc), _, hS (h (Fin.last (d + 1))), (faces_differ q).1, (faces_differ q).2⟩
  refine sure_not_quantum h2 (fun q => ?_) (hS (h 0))
  rw [faceUp_yes]
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- A world without the first demand: all chances for three questions at the beginning, and the step of the
quantum bit. Whatever comes about in it, the numbers add up to one. -/
theorem without_the_first : ∃ W : Beginning (Fin 3), AsksOfAny W 1 ∧ GainIsLoss W ∧ MoreThanOneWay W ∧
    (∀ n, ∀ w ∈ W.groups n, ChancesOfRow w) ∧
      (∀ (n : ℕ) (w : Row (Fin 3) n), CanComeAbout W n w → Steady w) ∧
        ∀ k, rowOfOne (faceUp k) ∈ W.groups 1 := by
  obtain ⟨E, hE, -⟩ :
      ∃ E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, FullList E ∧ ∀ q, (E q).trace = (2 : ℕ) / 2 :=
    exists_fullList 2 (by norm_num)
  have h1 : ∀ k, CanComeAbout (allChances (quantumKind hE)) 1 (rowOfOne (faceUp k)) := fun k =>
    single_comes_about (chances_of_faceUp k)
  have hK := quantumKind_meets hE
  have hs := steady_at_first (hK 0)
  have hc : ∀ n, ∀ w ∈ (allChances (quantumKind hE)).groups n, ChancesOfRow w :=
    singles_all fun x hx => chances_rowOfOne hx
  have hg : ∀ n, ∀ w ∈ (allChances (quantumKind hE)).groups n, Steady w :=
    fun n w hw => steady_of_chances (hc n w hw)
  have h2 := trade_demands_of_kind (W := allChances (quantumKind hE)) hs (hK 1) (hK 2) (hK 3) rfl hg
  have h3 := Gain.gain_of_kind (W := allChances (quantumKind hE)) hs (hK 1) (hK 2) (hK 3) rfl hg
  exact ⟨_, h2.1, h3.2, faces_more_than_one h1, hc,
    fun n w hw => steady_of_groups (keeps_sums hs (hK 1) (hK 2) (hK 3)) hg hw, fun k => chances_of_faceUp k⟩

/-- A world without the second demand: all chances for three questions at the beginning, and a step that does
nothing. -/
theorem without_the_second : ∃ W : Beginning (Fin 3), TheSentence W 0 ∧ GainIsLoss W ∧ MoreThanOneWay W ∧
    ∀ k, rowOfOne (faceUp k) ∈ W.groups 1 := by
  have h1 : ∀ k, CanComeAbout (singles (allStill 2)) 1 (rowOfOne (faceUp k)) := fun k =>
    single_comes_about (chances_of_faceUp k)
  have h0 : TheSentence (singles (allStill 2)) 0 := fun n w hw =>
    chances_of_still rfl (singles_all fun x hx => chances_rowOfOne hx) hw
  refine ⟨_, h0, fun v w hv hw q b => ?_, faces_more_than_one h1, fun k => chances_of_faceUp k⟩
  change otherSays (trade (onTheirOwn (byItself v) (byItself w))) q b +
    otherSays (onTheirOwn (byItself v) (byItself w)) q b = _
  rw [Gain.one_shows (Gain.adds_up h0 (byItself_mem hw)), Gain.other_shows (Gain.adds_up h0 (byItself_mem hv))]

/-- A world without the third demand: the die with four faces, two of them after the first step on the move. -/
theorem without_the_third : ∃ W : Beginning (Fin 3), AsksOfAny W 0 ∧ AsksOfAny W 1 ∧ MoreThanOneWay W ∧
    ∀ k, rowOfOne (faceUp k) ∈ W.groups 1 := by
  have h1 : ∀ k, CanComeAbout (singles fourFaces) 1 (rowOfOne (faceUp k)) := fun k =>
    single_comes_about (sure_is_way goOver ⟨k, rfl⟩)
  have h2 : AsksOfAny (singles fourFaces) 0 ∧ AsksOfAny (singles fourFaces) 1 := dice_meet goOver_twice
  exact ⟨_, h2.1, h2.2, faces_more_than_one h1, fun k => sure_is_way goOver ⟨k, rfl⟩⟩

/-- There are only single things at the beginning. -/
theorem singles_only {Q : Type*} (K : KindOfThing Q) : ∀ n, n ≠ 1 → (singles K).groups n = ∅
  | 0, _ => rfl
  | 1, h => (h rfl).elim
  | _ + 2, _ => rfl

/-- The world of `no_number_is_enough_for_three`, with two things more said of it: there are only single
things at the beginning, and whatever comes about, the numbers add up to one. -/
theorem no_number_and_adds_up (m : ℕ) : ∃ W : Beginning (Fin 4), AsksOfAny W 1 ∧ GainIsLoss W ∧
    MoreThanOneWay W ∧ (∀ n, n ≠ 1 → W.groups n = ∅) ∧
      (∀ (n : ℕ) (w : Row (Fin 4) n), CanComeAbout W n w → Steady w) ∧
      (∀ (n : ℕ) (w : Row (Fin 4) n), WithNoMoreThan W m n w → ChancesOfRow w) ∧
        ¬∃ (N : ℕ) (E : Fin 4 → Matrix (Fin N) (Fin N) ℂ), TellsAll E ∧
          {x | rowOfOne x ∈ W.groups 1} ⊆ quantumWays E := by
  obtain ⟨δ, hδ, hc⟩ := well_if_little m
  have h2 := Gain.gain_of_kind (W := singles (leanLittle δ)) (little_steady δ) (little_questions hδ)
    (little_twice δ) (little_either_way δ) rfl fun n w hw => little_all_steady hδ (.there hw)
  refine ⟨singles (leanLittle δ), (little_meets hδ).1 1 (by decide), h2.2, (little_meets hδ).2,
    singles_only _, fun n w hw => little_all_steady hδ hw, fun n w hw => ?_, ?_⟩
  swap
  · rintro ⟨N, E, hE, hS⟩
    refine four_never_full N E (fullList_of_tellsAll hE fun q => ?_)
    obtain ⟨x, hx, y, hy, h⟩ := little_questions hδ q
    exact ⟨x, hS hx, y, hS hy, h⟩
  have h1 := little_all_steady hδ (count_iff.mpr ⟨m, hw⟩)
  exact ⟨not_below_with (fun k hk v hv => (hc k (by omega) v hv).not_below) hw, h1.2, h1.1⟩

/-- If only single things are there at the beginning, then the beginning is that of a kind of thing. -/
theorem singles_eq {Q : Type*} (W : Beginning Q) (h : ∀ n, n ≠ 1 → W.groups n = ∅) :
    singles ⟨{x | rowOfOne x ∈ W.groups 1}, W.step⟩ = W := by
  obtain ⟨g, s⟩ := W
  have e : (singles (Q := Q) ⟨{x | rowOfOne x ∈ g 1}, s⟩).groups = g := by
    funext n
    match n with
    | 0 => exact (h 0 (by decide)).symm
    | 1 =>
      ext w
      show rowOfOne (byItself w) ∈ g 1 ↔ w ∈ g 1
      rw [rowOfOne_byItself]
    | k + 2 => exact (h (k + 2) (by omega)).symm
  exact congrArg (fun G => (⟨G, s⟩ : Beginning Q)) e

end HalfATrade

namespace TradingPlaces

theorem addUp_of_steady {W : Beginning Q}
    (h : ∀ (n : ℕ) (w : Row Q n), HalfATrade.CanComeAbout (old W) n w → HalfATrade.Three.LeftOut.Steady w) :
    AddUp W := fun v hv => addUp_of_row (h 1 v (comes_iff.1 hv)).2

/-- **Theorem 3.** -/
theorem none_can_go : NoneCanGo := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨W, h1, h2, h3, hc, h4, h5⟩ := HalfATrade.without_the_first
    have h : AddUp (new W) := addUp_of_steady h4
    exact ⟨new W, fun n w hw => byChance_iff.2 (hc n w hw), (trade_iff h).2 (part_of_full h1),
      gain_iff.2 h2, more_iff.2 h3, not_quantum (HalfATrade.faces_no_quantum_ways h5)⟩
  · obtain ⟨W, h1, h2, h3, h5⟩ := HalfATrade.without_the_second
    exact ⟨new W, can_iff.2 h1, gain_iff.2 h2, more_iff.2 h3,
      not_quantum (HalfATrade.faces_no_quantum_ways h5)⟩
  · obtain ⟨W, h1, h2, h3, h5⟩ := HalfATrade.without_the_third
    have h0 : Can (new W) := can_iff.2 (part_of_full h1)
    exact ⟨new W, h0, (trade_iff (addUp_of_can h0)).2 (part_of_full h2), more_iff.2 h3,
      not_quantum (HalfATrade.faces_no_quantum_ways h5)⟩

theorem count_iff {W : Beginning Q} {k n : ℕ} {w : Row Q n} :
    WithNoMoreThan W k n w ↔ HalfATrade.WithNoMoreThan (old W) k n w := by
  constructor
  · intro h
    induction h with
    | there h hk => exact .there h hk
    | beside _ _ h1 h2 => exact .beside h1 h2
    | step i j hij _ h => exact .step i j hij h
    | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
    | asked i q b m hm _ hs h => exact .heard i q b m hm h hs
  · intro h
    induction h with
    | there h hk => exact .there h hk
    | beside _ _ h1 h2 => exact .beside h1 h2
    | step i j hij _ h => exact .step i j hij h
    | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
    | heard i q b m hm _ hs h => exact .asked i q b m hm h hs

/-- **Theorem 6.** -/
theorem no_fixed_number_is_enough : NoFixedNumberIsEnough := by
  intro m
  obtain ⟨W, h1, hg, h2, hs, h3, h4, h5⟩ := HalfATrade.no_number_and_adds_up m
  have h : AddUp (new W) := addUp_of_steady h3
  exact ⟨new W, hs, (trade_iff h).2 (part_of_full h1), gain_iff.2 hg, more_iff.2 h2,
    fun n w hw => byChance_iff.2 (h4 n w (count_iff.1 hw)), not_quantum h5⟩

theorem two_iff {W : Beginning Q} {n : ℕ} {w : Row Q n} :
    TwoAtATime W n w ↔ HalfATrade.InGroupsUpTo (old W) 2 n w := by
  constructor
  · intro h
    induction h with
    | there h hk => exact .there h hk
    | beside _ _ hk h1 h2 => exact .beside h1 h2 hk
    | step i j hij _ h => exact .step i j hij h
    | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
    | asked i q b m hm _ hs h => exact .heard i q b m hm h hs
  · intro h
    induction h with
    | there h hk => exact .there h hk
    | beside _ _ hk h1 h2 => exact .beside h1 h2 hk
    | step i j hij _ h => exact .step i j hij h
    | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
    | heard i q b m hm _ hs h => exact .asked i q b m hm h hs

/-- **Theorem 7.** -/
theorem two_at_a_time_is_enough : TwoAtATimeIsEnough := by
  intro Q _ _ W h1 h2 h3 h4 h5
  have e := HalfATrade.singles_eq (old W) h1
  have ha : ∀ v, TwoAtATime W 1 v → ∀ q, byItself v q true + byItself v q false = 1 := fun v hv =>
    addUp_of_row (h3 1 v hv).add_up
  have h6 := HalfATrade.groups_of_two_are_enough_by_gain
    (⟨{x | HalfATrade.AnyNumber.rowOfOne x ∈ (old W).groups 1}, (old W).step⟩ : HalfATrade.KindOfThing Q)
    (by
      rw [e]
      exact fun n w hw => byChance_iff.1 (h3 n w (two_iff.2 hw)))
    (by
      rw [e]
      intro q
      obtain ⟨v, w, hv, hw, h⟩ := h2 q
      exact ⟨v, w, two_iff.1 hv, two_iff.1 hw, h⟩)
    (by
      rw [e]
      intro v w hv hw
      exact (shows_iff (ha w (two_iff.2 hw)) (ha v (two_iff.2 hv))).1 (h4 v w (two_iff.2 hv) (two_iff.2 hw)))
    (by
      rw [e]
      exact fun v w hv hw => h5 v w (two_iff.2 hv) (two_iff.2 hw))
  rw [e] at h6
  refine ⟨sentence_iff.2 fun i => part_of_full (h6.2 i), ?_⟩
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨v, w, hv, hw, h, -⟩ := h2 q
  exact ⟨v, w, comes_iff.2 (HalfATrade.Three.LeftOut.comes_of_groups (two_iff.1 hv)),
    comes_iff.2 (HalfATrade.Three.LeftOut.comes_of_groups (two_iff.1 hw)), fun h' => h (h' ▸ rfl)⟩

theorem full_iff {Q : Type} [Fintype Q] {W : Beginning Q} (hm : MoreThanOneWay W) :
    TheSentence W ↔ ∀ i, HalfATrade.AsksOfAny (old W) i :=
  sentence_iff.trans (HalfATrade.theSentence_iff_three Q (old W) (more_iff.1 hm))

end TradingPlaces

namespace HalfATrade

open AnyNumber EverySize Matrix Levels Several Three

variable {Q : Type} [Nonempty Q]

/-- **All groups of `n` of the things,** in all ways in which their things can come about, the groups tied to
each other or not, and each group taken as one thing. `T` is the step of two groups. -/
noncomputable def allGroups (W : Beginning Q) (n : ℕ) (T : Both (OfSeveral Q n) →ₗ[ℝ] Both (OfSeveral Q n)) :
    Beginning (OfSeveral Q n) where
  groups m := readWholes m n '' {w | CanComeAbout W (m * n) w}
  step := T

theorem continuous_readWholes (m n : ℕ) : Continuous (readWholes (Q := Q) m n) := by
  refine continuous_pi fun o => continuous_pi fun a => continuous_finsetSum _ fun c _ => ?_
  split_ifs
  · exact (continuous_apply c).comp (continuous_apply _)
  · exact continuous_const

/-- **Things of things are things, the groups tied to each other or not.** Let the demands be met, and let a
thing be in more than one way. Then there is a step of two groups with which all groups of `n` of the things
meet them, and a group can be in more than one way. With the same step the groups that are there one by one
meet them as well. -/
theorem all_groups_are_things [Fintype Q] (W : Beginning Q) (hW : ∀ i, AsksOfAny W i)
    (hm : MoreThanOneWay W) {n : ℕ} (hn : 1 ≤ n) :
    ∃ T, (∀ i, AsksOfAny (allGroups W n T) i) ∧ MoreThanOneWay (allGroups W n T) ∧
      ∀ i, AsksOfAny (groupsOneByOne W n T) i := by
  obtain ⟨N, hN, E, hE, -, hc, h1⟩ := groups_are_quantum Q W hW hm
  obtain ⟨hF, ⟨T, hT⟩, h2⟩ := h1 n hn
  refine ⟨T, quantum_beginnings_meet_the_three hF.not_below hT ?_, ?_, (h2 T hT).1⟩
  · rintro m _ ⟨w, hw, rfl⟩
    rw [← read_quantumRows, ← hc (m * n)]
    exact ⟨w, subset_closure hw, rfl⟩
  · by_contra hno
    obtain ⟨r, s, hr, hs, hne⟩ := two_ways hF (two_le_pow hN hn)
    have h3 : (readWholes 1 n '' {w | CanComeAbout W (1 * n) w}).Subsingleton := fun v hv v' hv' =>
      by_contra fun h => hno ⟨v, v', .there (n := 1) hv, .there (n := 1) hv', h⟩
    have h4 : quantumRows (severalList E n) 1 ⊆
        closure (readWholes 1 n '' {w | CanComeAbout W (1 * n) w}) := by
      rw [← read_quantumRows, ← hc (1 * n)]
      exact image_closure_subset_closure_image (continuous_readWholes 1 n)
    have h5 := h3.closure (h4 ⟨_, ofOne_density.mpr hr, rfl⟩) (h4 ⟨_, ofOne_density.mpr hs, rfl⟩)
    have h6 := congrArg byItself h5
    rw [table_ofOne, table_ofOne] at h6
    exact hne h6

end HalfATrade

namespace TradingPlaces

theorem images_eq [Nonempty Q] (W : Beginning Q) (m n : ℕ) :
    groupsAsOne m n '' {w | CanComeAbout W (m * n) w} =
      HalfATrade.Several.readWholes m n '' {w | HalfATrade.CanComeAbout (old W) (m * n) w} := by
  simp only [comes_iff]
  rfl

theorem finite_ofGroup [Finite Q] (n : ℕ) : Finite (OfGroup Q n) := by
  unfold OfGroup
  infer_instance

/-- **Theorem 9.** -/
theorem things_of_things : ThingsOfThings := by
  intro Q _ _ W h hm n hn
  obtain ⟨T, h1, h2, -⟩ := HalfATrade.all_groups_are_things (old W) ((full_iff hm).1 h) (more_iff.1 hm) hn
  have := finite_ofGroup (Q := Q) n
  exact ⟨new (HalfATrade.allGroups (old W) n T), fun m => (images_eq W m n).symm,
    sentence_iff.2 fun i => part_of_full (h1 i), more_iff.2 h2⟩

theorem among_old {W : Beginning Q} {n : ℕ} {f : Row Q n → Row Q n} (h : AmongThemselves W n f) :
    HalfATrade.AmongThemselves (old W) n f := by
  induction h with
  | nothing => exact .nothing
  | step i j hij _ h => exact .step i j hij h
  | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3

/-- **The step of pairs is their own** (goes with Theorem 9). -/
theorem step_of_pairs : StepOfPairs := by
  intro Q _ _ W h hm
  have hW := (full_iff hm).1 h
  obtain ⟨T, h1, h2, h3⟩ := HalfATrade.all_groups_are_things (old W) hW (more_iff.1 hm) one_le_two
  obtain ⟨ε, h4, h5⟩ := HalfATrade.pairs_have_a_step_of_their_own Q (old W) hW (more_iff.1 hm)
    (HalfATrade.Three.groupsOneByOne (old W) 2 T) rfl (h3 1) (h3 2)
  have := finite_ofGroup (Q := Q) 2
  refine ⟨new (HalfATrade.allGroups (old W) 2 T), fun m => (images_eq W m 2).symm,
    sentence_iff.2 fun i => part_of_full (h1 i), more_iff.2 h2, ε, h4, fun f hf => ?_⟩
  obtain ⟨w, hw, o, a, h6⟩ := h5 f (among_old hf)
  exact ⟨w, comes_iff.2 hw, o, a, h6⟩

/-- **Theorem 10.** -/
theorem only_names : OnlyNames := by
  intro Q _ W h hm hn
  obtain ⟨N, -, E, h1, h2, h3⟩ := just_the_quantum_things Q W h hm
  have h4 : N = 2 := HalfATrade.names_leave_two_levels Q (old W) ((full_iff hm).1 h) (more_iff.1 hm)
    (by simpa only [comes_iff] using hn) N E (tellsAll_iff.1 h1)
    (by simpa only [comes_iff, ways_eq] using h3)
  subst h4
  exact ⟨E, h1, h2, h3⟩

/-- **Theorem 4.** -/
theorem at_its_word : AtItsWord := by
  intro Q _ W hm
  have k := HalfATrade.the_sentence_at_its_word Q (old W) (more_iff.1 hm)
  constructor
  · intro h
    obtain ⟨-, h1⟩ := k.1 (sentence_iff.1 h)
    refine ⟨h.1, fun n w i j hij hw => ?_⟩
    obtain ⟨h2, h3⟩ := h1 n w i j hij (comes_iff.1 hw)
    exact ⟨h2, HalfATrade.gain_is_loss_among_others (can_iff.1 h.1) (gain_iff.1 h.2.2) (comes_iff.1 hw) hij,
      h3⟩
  · rintro ⟨h0, h⟩
    refine sentence_iff.2 (k.2 ⟨fun n w hw => byChance_iff.1 (h0 n w (comes_iff.2 hw)),
      fun n w i j hij hw => ?_⟩)
    obtain ⟨h1, -, h2⟩ := h n w i j hij (comes_iff.2 hw)
    exact ⟨h1, h2⟩

/-- **Theorem 5.** -/
theorem in_other_words : InOtherWords := by
  intro Q _ W h0 h1
  have h := addUp_of_can h0
  rw [gain_iff, alike_iff h]
  exact (HalfATrade.gain_is_loss_iff_anyhow (old W) (can_iff.1 h0) ((trade_iff h).1 h1)).symm

/-- **What each step keeps.** -/
theorem kept_on_average : KeptOnAverage := by
  intro Q _ W h n w i j hij hw q
  exact HalfATrade.kept_on_average (can_iff.1 h.1) (gain_iff.1 h.2.2) (comes_iff.1 hw) hij q true

/-- **Theorem 8.** -/
theorem any_even_number : AnyEvenNumber := by
  intro Q _ W k h0 h1 h2 hm
  obtain ⟨N, hN, E, e1, e2, e3⟩ := HalfATrade.even_number_by_gain Q (old W) k (can_iff.1 h0)
    (fun v w hv hw q b => congrFun (congrFun (h1 v w (comes_iff.2 hv) (comes_iff.2 hw)).1 q) b)
    (gain_iff.1 h2) (more_iff.1 hm)
  refine ⟨N, hN, E, tellsAll_iff.2 e1, half_iff.2 e2, fun n => ?_⟩
  rw [ways_eq, ← e3 n]
  simp only [comes_iff]

end TradingPlaces

#print axioms TradingPlaces.kept_on_average
#print axioms TradingPlaces.any_even_number
#print axioms TradingPlaces.halfSwap_twice
#print axioms TradingPlaces.just_the_quantum_things
#print axioms TradingPlaces.each_of_them
#print axioms TradingPlaces.none_can_go
#print axioms TradingPlaces.no_fixed_number_is_enough
#print axioms TradingPlaces.two_at_a_time_is_enough
#print axioms TradingPlaces.things_of_things
#print axioms TradingPlaces.step_of_pairs
#print axioms TradingPlaces.only_names
#print axioms TradingPlaces.at_its_word
#print axioms TradingPlaces.in_other_words
