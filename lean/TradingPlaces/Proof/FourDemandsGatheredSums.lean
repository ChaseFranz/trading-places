import TradingPlaces.Proof.AnyNumberTableHeard
import TradingPlaces.Proof.FourDemandsWords

/-!
# Four demands are enough: lists and tables with steady sums (part 5, part one)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

This is step 1 of the argument by hand (a note that is not here). A way of one thing has for each
question the same sum of the chances of yes and of no. The lists of numbers with this property are
a space, `steadySums`, and the tables of two that have it in each of the two places are a space,
too, `steadyPairs`.

What is proved here, in plain words:

* `ways_span`: if each question asks for something of its own, and in each way the chances add up
  to one, then each list in `steadySums` is a sum of ways, each times a number.
* `pairs_span`: and each table in `steadyPairs` is a sum of tables of two that are each on their
  own.
* `agree_on_pairs`: so two rules that go along with sums and say the same of two that are each on
  their own say the same of each table in `steadyPairs`.

The way: the difference of two ways that differ in one question alone is a multiple of the
direction of this question, and one way and the directions together make up all.
-/

namespace HalfATrade

variable {Q : Type*}

/-! ## The two spaces -/

/-- **Steady sums.** All lists of numbers for one thing in which yes and no have the same sum for
each question. -/
def steadySums (Q : Type*) : Submodule ℝ (Way Q) where
  carrier := {x | ∀ p q, x p true + x p false = x q true + x q false}
  zero_mem' := by intro p q; simp
  add_mem' := by
    intro x y hx hy p q
    have h1 := hx p q
    have h2 := hy p q
    simp only [Pi.add_apply]
    linarith
  smul_mem' := by
    intro c x hx p q
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    rw [hx p q]

/-- **Steady pairs.** All tables of numbers for two things in which how much an answer of the one
has in all does not hang on what the other is asked, both ways round. -/
def steadyPairs (Q : Type*) : Submodule ℝ (Both Q) where
  carrier := {s | (∀ p a q r, s p a q true + s p a q false = s p a r true + s p a r false) ∧
    ∀ q b p r, s p true q b + s p false q b = s r true q b + s r false q b}
  zero_mem' := by constructor <;> · intros; simp
  add_mem' := by
    rintro s t ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor
    · intro p a q r
      have e1 := h1 p a q r
      have e2 := h3 p a q r
      simp only [Pi.add_apply]
      linarith
    · intro q b p r
      have e1 := h2 q b p r
      have e2 := h4 q b p r
      simp only [Pi.add_apply]
      linarith
  smul_mem' := by
    rintro c s ⟨h1, h2⟩
    constructor
    · intro p a q r
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
      rw [h1 p a q r]
    · intro q b p r
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
      rw [h2 q b p r]

namespace Gather

theorem mem_steadyPairs {s : Both Q} : s ∈ steadyPairs Q ↔
    (∀ p a q r, s p a q true + s p a q false = s p a r true + s p a r false) ∧
      ∀ q b p r, s p true q b + s p false q b = s r true q b + s r false q b := Iff.rfl

/-- Two that are each on their own, as a rule that goes along with sums in each of the two. -/
def ownMap (Q : Type*) : Way Q →ₗ[ℝ] Way Q →ₗ[ℝ] Both Q :=
  LinearMap.mk₂ ℝ onTheirOwn
    (by intro x x' y; funext p a q b; simp [onTheirOwn, add_mul])
    (by intro c x y; funext p a q b; simp [onTheirOwn, mul_assoc])
    (by intro x y y'; funext p a q b; simp [onTheirOwn, mul_add])
    (by intro c x y; funext p a q b; simp [onTheirOwn, mul_left_comm])

theorem ownMap_apply (x y : Way Q) : ownMap Q x y = onTheirOwn x y := rfl

/-- The trade, as a rule that goes along with sums. -/
def tradeMap (Q : Type*) : Both Q →ₗ[ℝ] Both Q where
  toFun := trade
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tradeMap_apply (s : Both Q) : tradeMap Q s = trade s := rfl

theorem trade_own (x y : Way Q) : trade (onTheirOwn x y) = onTheirOwn y x := by
  funext p a q b
  simp [trade, onTheirOwn, mul_comm]

/-- If each of the two has steady sums, then the two, each on its own, are a steady pair. -/
theorem own_mem {x y : Way Q} (hx : x ∈ steadySums Q) (hy : y ∈ steadySums Q) :
    onTheirOwn x y ∈ steadyPairs Q := by
  constructor
  · intro p a q r
    simp only [onTheirOwn, ← mul_add]
    rw [hy q r]
  · intro q b p r
    simp only [onTheirOwn, ← add_mul]
    rw [hx p r]

/-- The trade of a steady pair is a steady pair. -/
theorem trade_mem {s : Both Q} (hs : s ∈ steadyPairs Q) : trade s ∈ steadyPairs Q :=
  ⟨fun p a q r => hs.2 p a q r, fun q b p r => hs.1 q b p r⟩

/-! ## One way and the directions make up all -/

section Directions

variable [DecidableEq Q]

/-- The direction of a question: one more for yes and one less for no, and nothing for any other. -/
def direction (q : Q) : Way Q := fun p a => if p = q then (if a then 1 else -1) else 0

theorem direction_mem (q : Q) : direction q ∈ steadySums Q := by
  intro p r
  by_cases hp : p = q <;> by_cases hr : r = q <;> simp [direction, hp, hr]

/-- Each list with steady sums is its sum times one way, and for each question a multiple of the
direction of this question. -/
theorem made_of_directions [Fintype Q] {x₀ v : Way Q} (h₀ : ∀ q, x₀ q true + x₀ q false = 1)
    (hv : v ∈ steadySums Q) (r : Q) :
    v = (v r true + v r false) • x₀ +
      ∑ q, (v q true - (v r true + v r false) * x₀ q true) • direction q := by
  funext p a
  have key : (∑ q, (v q true - (v r true + v r false) * x₀ q true) • direction q) p a =
      (v p true - (v r true + v r false) * x₀ p true) * (if a then 1 else -1) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, direction]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [hq.symm]
    · simp
  rw [Pi.add_apply, Pi.add_apply, key]
  have h1 := hv r p
  have h2 := h₀ p
  cases a
  · simp only [Pi.smul_apply, smul_eq_mul]
    simp only [Bool.false_eq_true, ite_false]
    have h3 : x₀ p false = 1 - x₀ p true := by linarith
    rw [h1, h3]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, ite_true]
    ring

end Directions

/-- **The ways make up all steady sums.** Conditions: a finite list of questions, one at least; in
each way of the set `X` the chances of yes and of no add up to one for each question; and for each
question there are two ways in `X` that differ in this question alone. -/
theorem ways_span [Fintype Q] [Nonempty Q] {X : Set (Way Q)}
    (h1 : ∀ x ∈ X, ∀ q, x q true + x q false = 1)
    (h2 : ∀ q, ∃ x ∈ X, ∃ y ∈ X, x q ≠ y q ∧ ∀ p, p ≠ q → x p = y p) :
    steadySums Q ≤ Submodule.span ℝ X := by
  classical
  have hdir : ∀ q, direction q ∈ Submodule.span ℝ X := by
    intro q
    obtain ⟨x, hx, y, hy, hne, hsame⟩ := h2 q
    have ht : x q true - y q true ≠ 0 := by
      intro h
      apply hne
      funext a
      have e1 := h1 x hx q
      have e2 := h1 y hy q
      cases a <;> linarith
    have e : direction q = (x q true - y q true)⁻¹ • (x - y) := by
      funext p a
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, direction]
      by_cases hp : p = q
      · subst hp
        have e1 := h1 x hx p
        have e2 := h1 y hy p
        cases a
        · simp only [ite_true, Bool.false_eq_true, ite_false]
          rw [eq_comm, inv_mul_eq_iff_eq_mul₀ ht]
          linarith
        · simp only [ite_true]
          rw [inv_mul_cancel₀ ht]
      · rw [hsame p hp]
        simp [hp]
    rw [e]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy))
  intro v hv
  obtain ⟨r⟩ := ‹Nonempty Q›
  obtain ⟨x, hx, -⟩ := h2 r
  rw [made_of_directions (h1 x hx) hv r]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hx))
    (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hdir q))

/-- If the set `X` makes up all steady sums, and there is a way in it whose chances add up to one,
then the tables of two of `X` that are each on their own make up all steady pairs. -/
theorem pairs_span [Fintype Q] [Nonempty Q] {X : Set (Way Q)}
    (hX : steadySums Q ≤ Submodule.span ℝ X)
    {x₀ : Way Q} (h₀ : ∀ q, x₀ q true + x₀ q false = 1) :
    steadyPairs Q ≤ Submodule.span ℝ {s | ∃ x ∈ X, ∃ y ∈ X, onTheirOwn x y = s} := by
  classical
  intro s hs
  obtain ⟨r⟩ := ‹Nonempty Q›
  -- the other thing's part of the table, for each question of the one
  have hside : ∀ p a, (fun q b => s p a q b) ∈ steadySums Q := fun p a q q' => hs.1 p a q q'
  set u : Way Q := fun q b => s r true q b + s r false q b with hu
  have hu' : u ∈ steadySums Q := Submodule.add_mem _ (hside r true) (hside r false)
  have hy : ∀ p, (fun q b => s p true q b) - x₀ p true • u ∈ steadySums Q := fun p =>
    Submodule.sub_mem _ (hside p true) (Submodule.smul_mem _ _ hu')
  have h₀' : x₀ ∈ steadySums Q := fun p q => by rw [h₀, h₀]
  have hbil : ∀ x ∈ steadySums Q, ∀ y ∈ steadySums Q,
      onTheirOwn x y ∈ Submodule.span ℝ {s | ∃ x ∈ X, ∃ y ∈ X, onTheirOwn x y = s} := by
    intro x hx y hy
    exact LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (Submodule.span ℝ {s | ∃ x ∈ X, ∃ y ∈ X, onTheirOwn x y = s}) X X (ownMap Q)
      (fun x hx y hy => Submodule.subset_span ⟨x, hx, y, hy, rfl⟩) x y (hX hx) (hX hy)
  have e : s = onTheirOwn x₀ u +
      ∑ p, onTheirOwn (direction p) ((fun q b => s p true q b) - x₀ p true • u) := by
    funext p a q b
    have hv : (fun p a => s p a q b) ∈ steadySums Q := fun p p' => hs.2 q b p p'
    have h := congrFun (congrFun (made_of_directions h₀ hv r) p) a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
    simp only [Pi.add_apply, Finset.sum_apply, onTheirOwn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    congr 1
    · rw [mul_comm]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_comm (direction m p a), mul_comm (x₀ m true)]
  rw [e]
  exact Submodule.add_mem _ (hbil _ h₀' _ hu')
    (Submodule.sum_mem _ fun p _ => hbil _ (direction_mem p) _ (hy p))

/-- **Two rules that say the same of two that are each on their own** say the same of each steady
pair, if both go along with sums and if the tables of two that are each on their own make up all
steady pairs. -/
theorem agree_on_pairs {X : Set (Way Q)} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hX : steadyPairs Q ≤ Submodule.span ℝ {s | ∃ x ∈ X, ∃ y ∈ X, onTheirOwn x y = s})
    {f g : Both Q →ₗ[ℝ] V} (h : ∀ x ∈ X, ∀ y ∈ X, f (onTheirOwn x y) = g (onTheirOwn x y)) :
    ∀ s ∈ steadyPairs Q, f s = g s := by
  intro s hs
  refine LinearMap.eqOn_span' (s := {s | ∃ x ∈ X, ∃ y ∈ X, onTheirOwn x y = s}) ?_ (hX hs)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

end Gather

end HalfATrade
