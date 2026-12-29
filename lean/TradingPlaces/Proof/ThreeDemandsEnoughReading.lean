import TradingPlaces.Proof.ThreeDemandsEnoughSlices

/-!
# Three demands are enough: reading with some of the questions (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is a part of step 11 (d) and (g) of the argument by hand (a note that is not here). The list
`Q` of questions may hold questions that are told by the others. Then it is enough to ask those of a
shorter list `P`. The map `ι` says which question of `Q` each question of `P` is.

* `readBy ι` keeps of a row only what is asked with the short list, at each place.
* `spread k` goes the other way. The numbers `k q b p c` say how the chance of the answer `b` to a
  question `q` of the long list is a sum of the chances of the answers `c` to the questions `p` of
  the short list. `spread k` does this at each place.
* `Told ι k V` says that these sums come out right for all lists of numbers in the space `V`.

What is proved here, in plain words:

* `spread_read`: if the sums come out right for all lists in `V`, and if each slice of a row lies in
  `V`, then nothing is lost by reading the row with the short list only: `spread k` brings it back.
* (That a step of two among others goes along with reading is `stepAmong_readBy` in
  `ThreeDemandsEnoughPairs.lean`.)
-/

namespace HalfATrade

open AnyNumber Gather

namespace Three

variable {Q P : Type*} {n : ℕ}

/-! ## Reading with some of the questions -/

/-- A way of one thing, read with the questions `ι p` only. -/
def readWay (ι : P → Q) : Way Q →ₗ[ℝ] Way P where
  toFun x := fun p b => x (ι p) b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A way of two things, each of them read with the questions `ι p` only. -/
def readPair (ι : P → Q) : Both Q →ₗ[ℝ] Both P where
  toFun s := fun p b q d => s (ι p) b (ι q) d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A row of `n` things, each of them read with the questions `ι p` only. -/
def readBy (ι : P → Q) {n : ℕ} : Row Q n →ₗ[ℝ] Row P n where
  toFun w := fun y a => w (fun i => ι (y i)) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readWay_apply (ι : P → Q) (x : Way Q) (p : P) (b : Bool) :
    readWay ι x p b = x (ι p) b := rfl

theorem readPair_apply (ι : P → Q) (s : Both Q) (p : P) (b : Bool) (q : P) (d : Bool) :
    readPair ι s p b q d = s (ι p) b (ι q) d := rfl

theorem readBy_apply (ι : P → Q) (w : Row Q n) (y : Fin n → P) (a : Fin n → Bool) :
    readBy ι w y a = w (fun i => ι (y i)) a := rfl

theorem readBy_one (ι : P → Q) (x : Way Q) : readBy ι (rowOfOne x) = rowOfOne (readWay ι x) := rfl

theorem readBy_two (ι : P → Q) (s : Both Q) : readBy ι (rowOfTwo s) = rowOfTwo (readPair ι s) := rfl

theorem readPair_own (ι : P → Q) (x y : Way Q) :
    readPair ι (onTheirOwn x y) = onTheirOwn (readWay ι x) (readWay ι y) := rfl

theorem readPair_trade (ι : P → Q) (s : Both Q) : readPair ι (trade s) = trade (readPair ι s) := rfl

theorem read_update (ι : P → Q) (y : Fin n → P) (i : Fin n) (p : P) :
    (fun j => ι (Function.update y i p j)) = Function.update (fun j => ι (y j)) i (ι p) := by
  funext j
  by_cases h : j = i
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem read_insertNth (ι : P → Q) (y : Fin n → P) (i : Fin (n + 1)) (p : P) :
    (fun j => ι (Fin.insertNth (α := fun _ => P) i p y j)) =
      Fin.insertNth (α := fun _ => Q) i (ι p) fun j => ι (y j) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- To hear one goes along with reading. -/
theorem readBy_heard (ι : P → Q) (i : Fin (n + 1)) (w : Row Q (n + 1)) (p : P) (b : Bool) :
    andTheOneAt i (readBy ι w) p b = readBy ι (andTheOneAt i w (ι p) b) := by
  funext y a
  simp only [andTheOneAt, readBy_apply, read_insertNth]

/-- The two at `i` and `j` among others, read with some of the questions. -/
theorem readBy_theTwoAt (ι : P → Q) (w : Row Q n) (i j : Fin n) (y : Fin n → P) (a : Fin n → Bool) :
    theTwoAt (readBy ι w) i j y a = readPair ι (theTwoAt w i j (fun m => ι (y m)) a) := by
  funext p b q d
  simp only [theTwoAt, readBy_apply, readPair_apply, read_update]

/-! ## The sums that bring the long list back -/

variable [Fintype P]

/-- The answers to all questions of the long list, made of those to the questions of the short list,
for one thing. -/
def spreadWay (k : Q → Bool → P → Bool → ℝ) : Way P →ₗ[ℝ] Way Q where
  toFun x := fun q b => ∑ p, ∑ c, k q b p c * x p c
  map_add' x y := by
    funext q b
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    funext q b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

/-- The same for a row of `n` things: the sums are done at each place. -/
def spread (k : Q → Bool → P → Bool → ℝ) {n : ℕ} : Row P n →ₗ[ℝ] Row Q n where
  toFun w := fun y a => ∑ z : Fin n → P, ∑ c : Fin n → Bool,
    (∏ i, k (y i) (a i) (z i) (c i)) * w z c
  map_add' w v := by
    funext y a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t w := by
    funext y a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

theorem spreadWay_apply (k : Q → Bool → P → Bool → ℝ) (x : Way P) (q : Q) (b : Bool) :
    spreadWay k x q b = ∑ p, ∑ c, k q b p c * x p c := rfl

theorem spread_apply (k : Q → Bool → P → Bool → ℝ) (w : Row P n) (y : Fin n → Q)
    (a : Fin n → Bool) : spread k w y a = ∑ z : Fin n → P, ∑ c : Fin n → Bool,
      (∏ i, k (y i) (a i) (z i) (c i)) * w z c := rfl

theorem sum_insertNth {α M : Type*} [Fintype α] [AddCommMonoid M] (i : Fin (n + 1))
    (F : (Fin (n + 1) → α) → M) :
    ∑ y, F y = ∑ p, ∑ z, F (Fin.insertNth (α := fun _ => α) i p z) := by
  rw [← (Fin.insertNthEquiv (fun _ => α) i).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The sums at all places are those at the first place, done to the sums at the others. -/
theorem spread_succ (k : Q → Bool → P → Bool → ℝ) (w : Row P (n + 1)) (y : Fin (n + 1) → Q)
    (a : Fin (n + 1) → Bool) : spread k w y a = ∑ p, ∑ c, k (y 0) (a 0) p c *
      spread k (andTheOneAt 0 w p c) (fun j => y ((0 : Fin (n + 1)).succAbove j))
        fun j => a ((0 : Fin (n + 1)).succAbove j) := by
  rw [spread_apply, sum_insertNth 0]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [sum_insertNth (0 : Fin (n + 1)) (α := Bool)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [spread_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_succAbove _ 0]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, andTheOneAt, mul_assoc]

/-- For a row of one the sums are those for the one. -/
theorem spread_one (k : Q → Bool → P → Bool → ℝ) (x : Way P) :
    spread k (rowOfOne x) = rowOfOne (spreadWay k x) := by
  funext y a
  rw [spread_apply, ← (Equiv.funUnique (Fin 1) P).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_one]
  rfl

/-- **The short list tells the long one:** for each list of numbers in `V` the sums with the numbers
`k` bring all of it back from what is asked with the short list. -/
def Told (ι : P → Q) (k : Q → Bool → P → Bool → ℝ) (V : Submodule ℝ (Way Q)) : Prop :=
  ∀ x ∈ V, spreadWay k (readWay ι x) = x

/-- **Nothing is lost.** Conditions: the short list tells the long one for each list of numbers in
`V`, and each slice of the row lies in `V`. Then the sums bring the row back from what is asked with
the short list at each place. -/
theorem spread_read {ι : P → Q} {k : Q → Bool → P → Bool → ℝ} {V : Submodule ℝ (Way Q)}
    (hk : Told ι k V) : ∀ {n : ℕ} {w : Row Q n}, Sliced V w → spread k (readBy ι w) = w
  | 0, w, _ => by
    funext y a
    rw [spread_apply, Fintype.sum_unique, Fintype.sum_unique, Fin.prod_univ_zero, one_mul,
      readBy_apply]
    exact congrArg₂ w (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | n + 1, w, hw => by
    funext y a
    have h1 : ∀ p c, spread k (andTheOneAt 0 (readBy ι w) p c) = andTheOneAt 0 w (ι p) c :=
      fun p c => by rw [readBy_heard, spread_read hk (sliced_heard hw 0 (ι p) c)]
    have h2 : ∀ p c, andTheOneAt 0 w (ι p) c (fun j => y ((0 : Fin (n + 1)).succAbove j))
        (fun j => a ((0 : Fin (n + 1)).succAbove j)) = readWay ι (slice w 0 y a) p c := by
      intro p c
      have e1 := Fin.insertNth_removeNth (α := fun _ => Q) (0 : Fin (n + 1)) (ι p) y
      have e2 := Fin.insertNth_removeNth (α := fun _ => Bool) (0 : Fin (n + 1)) c a
      exact congrArg₂ w e1 e2
    rw [spread_succ]
    simp only [h1, h2]
    have h3 := congrFun (congrFun (hk _ (hw 0 y a)) (y 0)) (a 0)
    rw [spreadWay_apply] at h3
    rw [h3, slice, Function.update_eq_self, Function.update_eq_self]

end Three

end HalfATrade
