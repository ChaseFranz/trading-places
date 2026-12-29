import TradingPlaces.Proof.AnyNumberNoneCanGoJumps

/-!
# None of the eight can go: dice, and what their faces tell (part 4, beyond claim P)

**What is proved here.** Tools for the two worlds of dice in the next file.

A die has finitely many faces, and `e q f` is the answer of the face `f` to the question `q`. For
`n` dice let `p k` be how likely the row `k` of faces is. `told e p` is how likely each row of
answers is.

* `chances_told`: these are chances. `told_toss`, `told_oneMore`, `andTheOneAt_told`: a toss, one
  more on its own, and what is left once one has answered, said with the faces.
* `stepOfTwo_told`: if a step of two rearranges the pairs of faces, then a step of two among many
  rearranges the faces of these two, whatever else there is.

**The way, in plain words.** Sums over all rows of faces are taken in another order. For the step
the rows of faces are gathered by the faces of the two; the others have only to answer as they do.
-/

namespace HalfATrade.AnyNumber.CanBe

open HalfATrade.Worlds

variable {Q F : Type*} [Fintype F] {n : ℕ}

/-! ## What faces tell -/

/-- What the faces `k` answer if they are asked `x`. -/
def shows (e : Q → F → Bool) (x : Fin n → Q) (k : Fin n → F) : Fin n → Bool :=
  fun i => e (x i) (k i)

/-- **How likely each row of answers of `n` dice is,** if `p k` is how likely the row `k` of faces
is.
-/
def told (e : Q → F → Bool) (p : (Fin n → F) → ℝ) : Row Q n := fun x a =>
  ∑ k, if shows e x k = a then p k else 0

/-- The same for one die. -/
def toldOne (e : Q → F → Bool) (r : F → ℝ) : Way Q := fun q b => ∑ f, if e q f = b then r f else 0

/-- The same for two dice. -/
def toldTwo (e : Q → F → Bool) (P : F → F → ℝ) : Both Q := fun p b q d =>
  ∑ f, ∑ g, if e p f = b then if e q g = d then P f g else 0 else 0

theorem told_nonneg (e : Q → F → Bool) {p : (Fin n → F) → ℝ} (hp : ∀ k, 0 ≤ p k) (x : Fin n → Q)
    (a : Fin n → Bool) : 0 ≤ told e p x a :=
  Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact hp k
    · exact le_rfl

theorem sum_told (e : Q → F → Bool) (p : (Fin n → F) → ℝ) (x : Fin n → Q) :
    ∑ a, told e p x a = ∑ k, p k := by
  simp only [told]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Finset.sum_ite_eq]
    simp

theorem sum_match (f a : Fin n → Bool) (i : Fin n) (c : ℝ) :
    ∑ b, (if f = Function.update a i b then c else 0) =
      if ∀ j, j ≠ i → f j = a j then c else 0 := by
  simp only [Function.eq_update_iff, ite_and]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem others_told (e : Q → F → Bool) (p : (Fin n → F) → ℝ) : OthersByThemselves (told e p) := by
  intro i x a q
  simp only [told]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) Finset.sum_comm
  rw [sum_match, sum_match]
  have h : (∀ j, j ≠ i → shows e (Function.update x i q) k j = a j) ↔
      ∀ j, j ≠ i → shows e x k j = a j := by
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp only [shows, Function.update_of_ne hj]
  simp only [h]

/-- Dice answer by chance. -/
theorem chances_told (e : Q → F → Bool) {p : (Fin n → F) → ℝ} (hp : ∀ k, 0 ≤ p k)
    (h1 : ∑ k, p k = 1) : ChancesOfRow (told e p) :=
  ⟨told_nonneg e hp, fun x => by rw [sum_told, h1], others_told e p⟩

theorem told_toss (e : Q → F → Bool) (c : ℝ) (p r : (Fin n → F) → ℝ) :
    told e (fun k => c * p k + (1 - c) * r k) = tossRow c (told e p) (told e r) := by
  funext x a
  simp only [told, tossRow, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

theorem told_div (e : Q → F → Bool) (p : (Fin n → F) → ℝ) (m : ℝ) :
    told e (fun k => p k / m) = fun x a => told e p x a / m := by
  funext x a
  simp only [told, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- **Once the die at `i` has answered,** the others are told by those faces that go with the
answer. -/
theorem andTheOneAt_told (e : Q → F → Bool) (i : Fin (n + 1)) (p : (Fin (n + 1) → F) → ℝ) (q : Q)
    (b : Bool) : andTheOneAt i (told e p) q b = told e fun k =>
      ∑ f, if e q f = b then p (Fin.insertNth (α := fun _ => F) i f k) else 0 := by
  funext x a
  simp only [andTheOneAt, told]
  rw [← (Fin.insertNthEquiv (fun _ => F) i).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ f, shows e (Fin.insertNth (α := fun _ => Q) i q x)
      (Fin.insertNth (α := fun _ => F) i f k) =
        Fin.insertNth (α := fun _ => Bool) i (e q f) (shows e x k) := by
    intro f
    funext m
    refine Fin.succAboveCases i ?_ (fun j => ?_) m
    · simp only [shows, Fin.insertNth_apply_same]
    · simp only [shows, Fin.insertNth_apply_succAbove]
  simp only [Fin.insertNthEquiv_apply, h, Fin.insertNth_inj]
  by_cases hk : shows e x k = a
  · simp [hk]
  · simp [hk]

/-- **One more die, on its own.** -/
theorem told_oneMore (e : Q → F → Bool) (p : (Fin n → F) → ℝ) (r : F → ℝ) :
    told e (fun k : Fin (n + 1) → F => p (fun i => k i.castSucc) * r (k (Fin.last n))) =
      oneMoreAlone (told e p) (toldOne e r) := by
  funext x a
  simp only [told, oneMoreAlone, toldOne]
  rw [← (Fin.insertNthEquiv (fun _ => F) (Fin.last n)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_last', Fin.snoc_castSucc, Fin.snoc_last]
  have h : shows e x (Fin.snoc (α := fun _ => F) k f) = a ↔
      shows e (fun i => x i.castSucc) k = (fun i => a i.castSucc) ∧
        e (x (Fin.last n)) f = a (Fin.last n) := by
    simp only [funext_iff, Fin.forall_fin_succ', shows, Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h1 : shows e (fun i => x i.castSucc) k = fun i => a i.castSucc
  · by_cases h2 : e (x (Fin.last n)) f = a (Fin.last n)
    · rw [ite_eq_left (h.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right fun h3 => h2 (h.mp h3).2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h3 => h1 (h.mp h3).1, ite_eq_right h1, zero_mul]

theorem rowOfOne_toldOne (e : Q → F → Bool) (r : F → ℝ) :
    rowOfOne (toldOne e r) = told e fun k => r (k 0) := by
  funext y a
  simp only [rowOfOne, toldOne, told]
  rw [← (Equiv.funUnique (Fin 1) F).symm.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : shows e y (fun _ => f) = a ↔ e (y 0) f = a 0 := by
    simp only [funext_iff, Fin.forall_fin_one, shows]
  change _ = if shows e y (fun _ => f) = a then r f else 0
  simp only [h]

theorem rowOfTwo_toldTwo (e : Q → F → Bool) (P : F → F → ℝ) :
    rowOfTwo (toldTwo e P) = told e fun k => P (k 0) (k 1) := by
  funext y a
  simp only [rowOfTwo, toldTwo, told]
  rw [← (finTwoArrowEquiv F).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  have h : shows e y ![f, g] = a ↔ e (y 0) f = a 0 ∧ e (y 1) g = a 1 := by
    simp only [funext_iff, Fin.forall_fin_two, shows, Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = if shows e y ![f, g] = a then P f g else 0
  simp only [h, ite_and]

/-! ## Two dice among many -/

variable [DecidableEq F]

/-- How likely the faces `f` and `g` of the two at `i` and `j` are, and that the others, asked as in
`x`, answer as in `a`. -/
def pairOf (e : Q → F → Bool) (p : (Fin n → F) → ℝ) (i j : Fin n) (x : Fin n → Q)
    (a : Fin n → Bool) (f g : F) : ℝ :=
  ∑ k, if k i = f then if k j = g then
    if ∀ m, m ≠ i → m ≠ j → e (x m) (k m) = a m then p k else 0 else 0 else 0

/-- **What the two do, once the others have answered,** is told by the faces of the two. -/
theorem theTwoAt_told (e : Q → F → Bool) (p : (Fin n → F) → ℝ) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Q) (a : Fin n → Bool) :
    theTwoAt (told e p) i j x a = toldTwo e (pairOf e p i j x a) := by
  funext p₀ b q₀ d
  have h : ∀ k, shows e (Function.update (Function.update x i p₀) j q₀) k =
      Function.update (Function.update a i b) j d ↔ e p₀ (k i) = b ∧ e q₀ (k j) = d ∧
        ∀ m, m ≠ i → m ≠ j → e (x m) (k m) = a m := by
    intro k
    constructor
    · intro h
      refine ⟨?_, ?_, fun m h1 h2 => ?_⟩
      · have := congrFun h i
        simpa [shows, Function.update_of_ne hij] using this
      · have := congrFun h j
        simpa [shows] using this
      · have := congrFun h m
        simpa [shows, Function.update_of_ne h1, Function.update_of_ne h2] using this
    · rintro ⟨h1, h2, h3⟩
      funext m
      by_cases hj : m = j
      · subst hj
        simp [shows, h2]
      · by_cases hi : m = i
        · subst hi
          simp [shows, h1, Function.update_of_ne hj]
        · simp [shows, Function.update_of_ne hi, Function.update_of_ne hj, h3 m hi hj]
  simp only [theTwoAt, told, toldTwo, pairOf, h, ite_and]
  have e1 : ∀ f g, (if e p₀ f = b then if e q₀ g = d then ∑ k, (if k i = f then if k j = g then
      if ∀ m, m ≠ i → m ≠ j → e (x m) (k m) = a m then p k else 0 else 0 else 0) else 0 else 0) =
        ∑ k, if k i = f then if k j = g then if e p₀ f = b then if e q₀ g = d then
          if ∀ m, m ≠ i → m ≠ j → e (x m) (k m) = a m then p k else 0 else 0 else 0 else 0
            else 0 := by
    intro f g
    split_ifs <;> simp
  simp only [e1]
  symm
  calc _ = ∑ f, ∑ k, ∑ g, _ := Finset.sum_congr rfl fun f _ => Finset.sum_comm
    _ = ∑ k, ∑ f, ∑ g, _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => by
      rw [Finset.sum_eq_single (k i) (fun f _ hf => by simp [Ne.symm hf]) (by simp),
        Finset.sum_eq_single (k j) (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
      simp

omit [DecidableEq F] in
theorem sum_toldTwo (e : Q → F → Bool) (P : F → F → ℝ) (p q : Q) :
    ∑ b, ∑ d, toldTwo e P p b q d = ∑ f, ∑ g, P f g := by
  simp only [toldTwo]
  calc _ = ∑ b, ∑ f, ∑ d, ∑ g, (if e p f = b then if e q g = d then P f g else 0 else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ f, ∑ b, ∑ d, ∑ g, (if e p f = b then if e q g = d then P f g else 0 else 0) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun f _ => by
      rw [Finset.sum_eq_single (e p f) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp only [ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => by simp

theorem othersAnswer_told (e : Q → F → Bool) (p : (Fin n → F) → ℝ) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Q) (a : Fin n → Bool) :
    othersAnswer (told e p) i j x a = ∑ f, ∑ g, pairOf e p i j x a f g := by
  rw [othersAnswer, theTwoAt_told e p hij, sum_toldTwo]

theorem told_of_two (e : Q → F → Bool) (p : (Fin n → F) → ℝ) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Q) (a : Fin n → Bool) :
    told e p x a = toldTwo e (pairOf e p i j x a) (x i) (a i) (x j) (a j) := by
  rw [← theTwoAt_told e p hij, theTwoAt, updated_back, updated_back]

theorem pairOf_nonneg (e : Q → F → Bool) {p : (Fin n → F) → ℝ} (hp : ∀ k, 0 ≤ p k) (i j : Fin n)
    (x : Fin n → Q) (a : Fin n → Bool) (f g : F) : 0 ≤ pairOf e p i j x a f g :=
  Finset.sum_nonneg fun k _ => by
    split_ifs
    exacts [hp k, le_rfl, le_rfl, le_rfl]

/-! ## A step that rearranges the pairs of faces -/

/-- The faces at `i` and `j` are rearranged as `π` says. The others stay. -/
def turnAt (π : Equiv.Perm (F × F)) (i j : Fin n) (k : Fin n → F) : Fin n → F :=
  Function.update (Function.update k i (π (k i, k j)).1) j (π (k i, k j)).2

omit [Fintype F] [DecidableEq F] in
theorem turnAt_i (π : Equiv.Perm (F × F)) {i j : Fin n} (hij : i ≠ j) (k : Fin n → F) :
    turnAt π i j k i = (π (k i, k j)).1 := by
  rw [turnAt, Function.update_of_ne hij, Function.update_self]

omit [Fintype F] [DecidableEq F] in
theorem turnAt_j (π : Equiv.Perm (F × F)) (i j : Fin n) (k : Fin n → F) :
    turnAt π i j k j = (π (k i, k j)).2 := by
  rw [turnAt, Function.update_self]

omit [Fintype F] [DecidableEq F] in
theorem turnAt_else (π : Equiv.Perm (F × F)) {i j m : Fin n} (hi : m ≠ i) (hj : m ≠ j)
    (k : Fin n → F) : turnAt π i j k m = k m := by
  rw [turnAt, Function.update_of_ne hj, Function.update_of_ne hi]

omit [Fintype F] [DecidableEq F] in
theorem turnAt_back (π : Equiv.Perm (F × F)) {i j : Fin n} (hij : i ≠ j) (k : Fin n → F) :
    turnAt π.symm i j (turnAt π i j k) = k := by
  rw [turnAt, turnAt_i π hij, turnAt_j, Prod.mk.eta, Equiv.symm_apply_apply, turnAt,
    update_two_two k hij, updated_back]

/-- The faces at `i` and `j` are rearranged: this can be undone. -/
def turnEquiv (π : Equiv.Perm (F × F)) {i j : Fin n} (hij : i ≠ j) : Equiv.Perm (Fin n → F) where
  toFun := turnAt π i j
  invFun := turnAt π.symm i j
  left_inv := turnAt_back π hij
  right_inv := fun k => by
    have h := turnAt_back π.symm hij k
    rwa [Equiv.symm_symm] at h

theorem pairOf_turn (e : Q → F → Bool) (p : (Fin n → F) → ℝ) (π : Equiv.Perm (F × F))
    {i j : Fin n} (hij : i ≠ j) (x : Fin n → Q) (a : Fin n → Bool) (f g : F) :
    pairOf e (fun k => p (turnAt π i j k)) i j x a f g =
      pairOf e p i j x a (π (f, g)).1 (π (f, g)).2 := by
  symm
  rw [pairOf, ← Equiv.sum_comp (turnEquiv π hij)]
  symm
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = if turnAt π i j k i = _ then if turnAt π i j k j = _ then
    if ∀ m, m ≠ i → m ≠ j → e (x m) (turnAt π i j k m) = a m then p (turnAt π i j k) else 0 else 0
      else 0
  have h1 : (∀ m, m ≠ i → m ≠ j → e (x m) (turnAt π i j k m) = a m) ↔
      ∀ m, m ≠ i → m ≠ j → e (x m) (k m) = a m :=
    forall_congr' fun m => forall_congr' fun hi => forall_congr' fun hj => by
      rw [turnAt_else π hi hj]
  simp only [h1]
  have h3 : ∀ (A B : Prop) [Decidable A] [Decidable B] (c : ℝ),
      (if A then if B then c else 0 else 0) = if A ∧ B then c else 0 := by
    intro A B _ _ c
    rw [ite_and]
  rw [h3 (k i = f) (k j = g),
    h3 (turnAt π i j k i = (π (f, g)).1) (turnAt π i j k j = (π (f, g)).2)]
  have h2 : (turnAt π i j k i = (π (f, g)).1 ∧ turnAt π i j k j = (π (f, g)).2) ↔
      (k i = f ∧ k j = g) := by
    rw [turnAt_i π hij, turnAt_j, ← Prod.ext_iff, π.apply_eq_iff_eq, Prod.mk.injEq]
  simp only [h2]

/-- **A step of two dice among many.** Let the dice be told by faces, none with a chance below
nought, and let the step of two rearrange the pairs of faces as `π` says, whatever chances not below
nought these have. Then a step of two different ones among many rearranges the faces of these two in
the same manner, whatever else there is. -/
theorem stepOfTwo_told (e : Q → F → Bool) {step : Both Q → Both Q} (π : Equiv.Perm (F × F))
    (h : ∀ P : F → F → ℝ, (∀ f g, 0 ≤ P f g) →
      step (toldTwo e P) = toldTwo e fun f g => P (π (f, g)).1 (π (f, g)).2)
    {p : (Fin n → F) → ℝ} (hp : ∀ k, 0 ≤ p k) {i j : Fin n} (hij : i ≠ j) :
    stepOfTwo step i j (told e p) = told e fun k => p (turnAt π i j k) := by
  funext x a
  have h0 := pairOf_nonneg e hp i j x a
  have hsum := othersAnswer_told e p hij x a
  rw [stepOfTwo, told_of_two e (fun k => p (turnAt π i j k)) hij, theTwoAt_told e p hij]
  have e1 : (fun f g => pairOf e (fun k => p (turnAt π i j k)) i j x a f g) =
      fun f g => pairOf e p i j x a (π (f, g)).1 (π (f, g)).2 :=
    funext fun f => funext fun g => pairOf_turn e p π hij x a f g
  rw [show pairOf e (fun k => p (turnAt π i j k)) i j x a = _ from e1]
  obtain ⟨m, hm⟩ : ∃ m, m = othersAnswer (told e p) i j x a := ⟨_, rfl⟩
  rw [← hm] at hsum ⊢
  have hm0 : 0 ≤ m := by
    rw [hsum]
    exact Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ => h0 f g
  have e2 : (fun p₀ b q₀ d => toldTwo e (pairOf e p i j x a) p₀ b q₀ d / m) =
      toldTwo e fun f g => pairOf e p i j x a f g / m := by
    funext p₀ b q₀ d
    simp only [toldTwo, Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
  rw [e2, h _ fun f g => div_nonneg (h0 f g) hm0]
  by_cases hz : m = 0
  · have h1 : ∀ f g, pairOf e p i j x a f g = 0 := by
      intro f g
      rw [hz] at hsum
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        fun f _ => Finset.sum_nonneg fun g _ => h0 f g).mp hsum.symm f (Finset.mem_univ f)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun g _ => h0 f g).mp h2 g (Finset.mem_univ g)
    rw [hz, zero_mul]
    simp only [toldTwo, h1, ite_self, Finset.sum_const_zero]
  · simp only [toldTwo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    split_ifs
    · exact mul_div_cancel₀ _ hz
    all_goals exact mul_zero _

end HalfATrade.AnyNumber.CanBe
