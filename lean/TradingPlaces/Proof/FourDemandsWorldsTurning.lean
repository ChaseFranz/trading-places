import TradingPlaces.Proof.FourDemandsWorldsApart

/-!
# Four demands: a step that moves only what sets the two apart keeps the squares (part 5)

**What is proved here.** Rows of dice are told by numbers for the rows of faces, which need not be
odds. A step of the kind `apartKind g`, taken by the dice at `i` and `j`, makes other numbers of
them (`turned`). The new numbers have the same sum (`sum_turned`) and the same sum of squares
(`sum_sq_turned`), and even numbers stay as they are (`turned_even`).

**The way, in plain words.** Let `s` trade the two faces at `i` and `j`, and let `t` move them by
the rule, so that twice `t` is `s`. What a row and its trade have in common stays, and what sets
them apart is moved by `t`, which only gives the rows other places. The common part and the part
that sets apart are at right angles to each other, before and after. So the length stays.
-/

namespace HalfATrade

/-! ## Numbers for the elements of a finite set, and two ways to move them -/

section Turning

variable {X : Type*} {s t : X → X}

/-- What a step makes of the numbers `m`: half of what `m` and its trade have in common, and half
of what sets them apart, moved. -/
noncomputable def turned (s t : X → X) (m : X → ℝ) : X → ℝ :=
  fun e => (m e + m (s e) + m (s (t e)) - m (t e)) / 2

/-- If `s` is `t` done twice, it does not matter which is done first. -/
theorem move_trade (h : ∀ e, t (t e) = s e) (e : X) : t (s e) = s (t e) := by
  rw [← h, h (t e)]

theorem trade_bijective (hs : ∀ e, s (s e) = e) : Function.Bijective s :=
  Function.Involutive.bijective hs

theorem move_bijective (hs : ∀ e, s (s e) = e) (h : ∀ e, t (t e) = s e) :
    Function.Bijective t := by
  refine ⟨fun a b hab => ?_, fun e => ⟨s (t e), ?_⟩⟩
  · rw [← hs a, ← h a, hab, h b, hs b]
  · rw [move_trade h, h, hs]

/-- Numbers that are all the same stay as they are. -/
theorem turned_even (s t : X → X) (m : X → ℝ) (u : ℝ) (e : X) :
    turned s t m e - u = turned s t (fun f => m f - u) e := by
  simp only [turned]
  ring

variable [Fintype X]

/-- The sum of the numbers stays. -/
theorem sum_turned (hs : ∀ e, s (s e) = e) (h : ∀ e, t (t e) = s e) (m : X → ℝ) :
    ∑ e, turned s t m e = ∑ e, m e := by
  have a1 : ∑ e, m (s e) = ∑ e, m e := (trade_bijective hs).sum_comp m
  have a2 : ∑ e, m (t e) = ∑ e, m e := (move_bijective hs h).sum_comp m
  have a3 : ∑ e, m (s (t e)) = ∑ e, m e := by
    rw [(move_bijective hs h).sum_comp fun e => m (s e), a1]
  simp only [turned]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, a1,
    a2, a3]
  ring

/-- **The sum of the squares stays.** -/
theorem sum_sq_turned (hs : ∀ e, s (s e) = e) (h : ∀ e, t (t e) = s e) (m : X → ℝ) :
    ∑ e, turned s t m e ^ 2 = ∑ e, m e ^ 2 := by
  have hsb := trade_bijective hs
  have htb := move_bijective hs h
  have a1 : ∑ e, m (s e) ^ 2 = ∑ e, m e ^ 2 := hsb.sum_comp fun e => m e ^ 2
  have a2 : ∑ e, m (t e) ^ 2 = ∑ e, m e ^ 2 := htb.sum_comp fun e => m e ^ 2
  have a3 : ∑ e, m (s (t e)) ^ 2 = ∑ e, m e ^ 2 := by
    rw [htb.sum_comp fun e => m (s e) ^ 2, a1]
  have b1 : ∑ e, m (s (t e)) * m (t e) = ∑ e, m e * m (s e) := by
    rw [htb.sum_comp fun e => m (s e) * m e]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have b2 : ∑ e, m (s e) * m (t e) = ∑ e, m e * m (s (t e)) := by
    rw [← hsb.sum_comp fun e => m (s e) * m (t e)]
    exact Finset.sum_congr rfl fun e _ => by rw [hs, move_trade h]
  have b3 : ∑ e, m (s e) * m (s (t e)) = ∑ e, m e * m (t e) := by
    rw [← hsb.sum_comp fun e => m (s e) * m (s (t e))]
    exact Finset.sum_congr rfl fun e _ => by rw [hs, move_trade h, hs]
  have e1 : ∀ e, turned s t m e ^ 2 = (m e ^ 2 + m (s e) ^ 2 + m (s (t e)) ^ 2 + m (t e) ^ 2) / 4 +
      (m e * m (s e) - m (s (t e)) * m (t e)) / 2 +
        (m e * m (s (t e)) - m (s e) * m (t e)) / 2 +
          (m (s e) * m (s (t e)) - m e * m (t e)) / 2 := by
    intro e
    simp only [turned]
    ring
  rw [Finset.sum_congr rfl fun e _ => e1 e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [a1, a2, a3, b1, b2, b3]
  ring

/-- What the new numbers give is what the step gives, taken one by one. -/
theorem sum_turned_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (hs : ∀ e, s (s e) = e)
    (h : ∀ e, t (t e) = s e) (m : X → ℝ) (S : X → V) :
    ∑ e, turned s t m e • S e =
      ∑ e, m e • ((1 / 2 : ℝ) • (S e + S (s e)) + (1 / 2 : ℝ) • (S (t e) - S (s (t e)))) := by
  have hsb := trade_bijective hs
  have htb := move_bijective hs h
  have a1 : ∑ e, m (s e) • S e = ∑ e, m e • S (s e) := by
    rw [← hsb.sum_comp fun e => m (s e) • S e]
    exact Finset.sum_congr rfl fun e _ => by rw [hs]
  have a2 : ∑ e, m (s (t e)) • S e = ∑ e, m e • S (t e) := by
    rw [← htb.sum_comp fun e => m (s (t e)) • S e]
    exact Finset.sum_congr rfl fun e _ => by rw [h, hs]
  have a3 : ∑ e, m (t e) • S e = ∑ e, m e • S (s (t e)) := by
    rw [← (hsb.comp htb).sum_comp fun e => m (t e) • S e]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Function.comp_apply]
    rw [move_trade h, h, hs]
  have e1 : ∀ e, turned s t m e • S e = (1 / 2 : ℝ) • (m e • S e) + (1 / 2 : ℝ) • (m (s e) • S e) +
      (1 / 2 : ℝ) • (m (s (t e)) • S e) - (1 / 2 : ℝ) • (m (t e) • S e) := by
    intro e
    simp only [turned]
    module
  have e2 : ∀ e, m e • ((1 / 2 : ℝ) • (S e + S (s e)) + (1 / 2 : ℝ) • (S (t e) - S (s (t e)))) =
      (1 / 2 : ℝ) • (m e • S e) + (1 / 2 : ℝ) • (m e • S (s e)) +
        (1 / 2 : ℝ) • (m e • S (t e)) - (1 / 2 : ℝ) • (m e • S (s (t e))) := by
    intro e
    module
  rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_congr rfl fun e _ => e2 e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [a1, a2, a3]

end Turning

/-! ## Rows of faces -/

variable {d n : ℕ} {g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)}

/-- The row of faces in which the dice at `i` and `j` have traded their faces. -/
def tradedFaces (i j : Fin n) (f : Fin n → Fin (d + 2)) : Fin n → Fin (d + 2) :=
  Function.update (Function.update f i (f j)) j (f i)

/-- What is written twice at two different places is what was written last. -/
theorem written_twice {α : Type*} (f : Fin n → α) {i j : Fin n} (hij : i ≠ j) (a b a' b' : α) :
    Function.update (Function.update (Function.update (Function.update f i a) j b) i a') j b' =
      Function.update (Function.update f i a') j b' := by
  rw [Function.update_comm hij.symm, Function.update_idem, Function.update_idem]

theorem movedFaces_first (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) {i j : Fin n} (hij : i ≠ j)
    (f : Fin n → Fin (d + 2)) : movedFaces g i j f i = g (f i) (f j) := by
  rw [movedFaces, Function.update_of_ne hij, Function.update_self]

theorem movedFaces_second (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) (i j : Fin n)
    (f : Fin n → Fin (d + 2)) : movedFaces g i j f j = g (f j) (f i) := by
  rw [movedFaces, Function.update_self]

theorem tradedFaces_first {i j : Fin n} (hij : i ≠ j) (f : Fin n → Fin (d + 2)) :
    tradedFaces i j f i = f j := by
  rw [tradedFaces, Function.update_of_ne hij, Function.update_self]

theorem tradedFaces_second (i j : Fin n) (f : Fin n → Fin (d + 2)) :
    tradedFaces i j f j = f i := by
  rw [tradedFaces, Function.update_self]

/-- If two moves by the rule are the trade, moving the faces at two different places twice trades
them. -/
theorem movedFaces_twice (hg : ∀ k l, g (g k l) (g l k) = l) {i j : Fin n} (hij : i ≠ j)
    (f : Fin n → Fin (d + 2)) :
    movedFaces g i j (movedFaces g i j f) = tradedFaces i j f := by
  rw [movedFaces, movedFaces_first g hij, movedFaces_second, hg, hg, movedFaces,
    written_twice f hij, tradedFaces]

theorem tradedFaces_twice {i j : Fin n} (hij : i ≠ j) (f : Fin n → Fin (d + 2)) :
    tradedFaces i j (tradedFaces i j f) = f := by
  rw [tradedFaces, tradedFaces_first hij, tradedFaces_second, tradedFaces, written_twice f hij,
    written_again]

theorem tradedFaces_moved (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) {i j : Fin n} (hij : i ≠ j)
    (f : Fin n → Fin (d + 2)) : tradedFaces i j (movedFaces g i j f) =
      Function.update (Function.update f i (g (f j) (f i))) j (g (f i) (f j)) := by
  rw [tradedFaces, movedFaces_first g hij, movedFaces_second, movedFaces, written_twice f hij]

/-- A row of sure faces with the faces `k` and `l` at two different places `i` and `j`: the two,
times the others. -/
theorem sure_updated {i j : Fin n} (hij : i ≠ j) (f : Fin n → Fin (d + 2)) (k l : Fin (d + 2))
    (y : Fin n → Fin (d + 1)) (a : Fin n → Bool) :
    allApart (fun m => faceUp (Function.update (Function.update f i k) j l m)) y a =
      (∏ m ∈ (Finset.univ.erase i).erase j, faceUp (f m) (y m) (a m)) *
        onTheirOwn (faceUp k) (faceUp l) (y i) (a i) (y j) (a j) := by
  rw [allApart, prod_two_apart hij, Function.update_self, Function.update_of_ne hij,
    Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have h1 := Finset.ne_of_mem_erase hm
  have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

/-- **A step that moves only what sets the two apart, among other dice.** The dice show the faces
`f`, for sure, and the places `i` and `j` are different. Half of the row and of the traded row
stays, and half of what sets them apart is moved by the rule. -/
theorem stepAmong_apart (g : Fin (d + 2) → Fin (d + 2) → Fin (d + 2)) {i j : Fin n} (hij : i ≠ j)
    (f : Fin n → Fin (d + 2)) :
    stepAmong (apartStep g) i j (allApart fun m => faceUp (f m)) =
      (1 / 2 : ℝ) • ((allApart fun m => faceUp (f m)) +
        allApart fun m => faceUp (tradedFaces i j f m)) +
      (1 / 2 : ℝ) • ((allApart fun m => faceUp (movedFaces g i j f m)) -
        allApart fun m => faceUp (tradedFaces i j (movedFaces g i j f) m)) := by
  funext y a
  have e0 := sure_updated hij f (f i) (f j) y a
  rw [written_again] at e0
  rw [stepAmong, theTwoAt_allApart (fun m => faceUp (f m)) hij, map_smul, apartStep_sure,
    tradedFaces_moved g hij]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [e0, tradedFaces, movedFaces, sure_updated hij, sure_updated hij, sure_updated hij]
  ring

end HalfATrade
