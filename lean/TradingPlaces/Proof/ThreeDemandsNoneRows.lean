import TradingPlaces.Proof.ThreeDemandsWords
import TradingPlaces.Proof.FourDemandsGatheredWorld

/-!
# Three demands: rows side by side, and what always holds (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

Helpers for `ThreeDemandsNone.lean` and the files after it. The words are in
`ThreeDemandsWords.lean`.

**What is proved here,** for any beginning, that is for any groups that are there and any step:

* `chances_beside`, `chances_tossed`, `chances_heard`: if groups come by chance, so do two of them
  side by side, a toss between two of them, and what is left when one of the things has answered.
* `steady_of_groups`: call a row steady if its numbers add up to one for each row of questions, and
  if how likely the answers of the others are does not hang on what the one is asked. (Numbers below
  nought are not ruled out.) If all groups that are there are steady, and if the step keeps such
  sums, then all that can come about is steady.
* `comes_about_of_singles`: if there are single things only at the beginning, those of a kind of
  thing, then what can come about is what comes about with this kind in the sense of the four
  demands.

**The way, in plain words.** Each time one goes through the ways in which something can come about.
-/

namespace HalfATrade
namespace Three.LeftOut

open AnyNumber Gather

variable {Q : Type*} {n m : ℕ}

/-! ## One thing, written as a row -/

theorem rowOfOne_byItself (w : Row Q 1) : rowOfOne (byItself w) = w := by
  funext y a
  have hy : (fun _ => y 0) = y := funext fun i => congrArg y (Subsingleton.elim 0 i)
  have ha : (fun _ => a 0) = a := funext fun i => congrArg a (Subsingleton.elim 0 i)
  simp only [rowOfOne, byItself, hy, ha]

theorem byItself_rowOfOne (x : Way Q) : byItself (rowOfOne x) = x := rfl

/-! ## Two groups side by side -/

/-- The first `n` places and the `m` places after them fill a row, each place once. -/
theorem fill_add (n m : ℕ) : Fill (Fin.castAdd m : Fin n → Fin (n + m)) (Fin.natAdd n) := by
  have e : Sum.elim (Fin.castAdd m) (Fin.natAdd n) =
      (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)) := by
    funext s
    cases s <;> rfl
  rw [Fill, e]
  exact finSumFinEquiv.bijective

theorem beside_eq (w : Row Q n) (v : Row Q m) :
    sideBySideRows w v = sideBySide (Fin.castAdd m) (Fin.natAdd n) w v := rfl

/-- A place of the one group is filled anew: what the one group reads. -/
theorem reads_same {k : ℕ} {f : Fin n → Fin k} {g : Fin m → Fin k} {γ : Type*} (h : Fill f g)
    (z : Fin k → γ) (i : Fin n) (c : γ) :
    (fun l => Function.update z (f i) c (f l)) = Function.update (fun l => z (f l)) i c :=
  Function.update_comp_eq_of_injective z h.left i c

/-- A place of the one group is filled anew: the other group reads what was there. -/
theorem reads_other {k : ℕ} {f : Fin n → Fin k} {g : Fin m → Fin k} {γ : Type*} (h : Fill f g)
    (z : Fin k → γ) (i : Fin n) (c : γ) :
    (fun l => Function.update z (f i) c (g l)) = fun l => z (g l) :=
  funext fun l => Function.update_of_ne (h.ne i l).symm _ _

/-- Two groups side by side: how likely the answers of the others are does not hang on what the one
is asked, if this is so in each of the two groups. -/
theorem others_side {k : ℕ} {f : Fin n → Fin k} {g : Fin m → Fin k} (h : Fill f g) {w : Row Q n}
    {v : Row Q m} (hw : OthersByThemselves w) (hv : OthersByThemselves v) :
    OthersByThemselves (sideBySide f g w v) := by
  have key : ∀ {n m : ℕ} {f : Fin n → Fin k} {g : Fin m → Fin k}, Fill f g → ∀ {w : Row Q n}
      (v : Row Q m), OthersByThemselves w → ∀ i x a q,
        ∑ b, sideBySide f g w v (Function.update x (f i) q) (Function.update a (f i) b) =
          ∑ b, sideBySide f g w v x (Function.update a (f i) b) := by
    intro n m f g h w v hw i x a q
    simp only [sideBySide, reads_same h, reads_other h, ← Finset.sum_mul]
    rw [hw]
  intro l x a q
  obtain ⟨s, rfl⟩ := h.2 l
  cases s with
  | inl i => exact key h v hw i x a q
  | inr j =>
    rw [sideBySide_comm]
    exact key h.comm w hv j x a q

theorem others_beside {w : Row Q n} {v : Row Q m} (hw : OthersByThemselves w)
    (hv : OthersByThemselves v) : OthersByThemselves (sideBySideRows w v) :=
  others_side (fill_add n m) hw hv

/-- The numbers of two groups side by side: the sum is the product of the two sums. -/
theorem sum_beside (w : Row Q n) (v : Row Q m) (y : Fin (n + m) → Q) :
    ∑ a, sideBySideRows w v y a = (∑ a, w (fun i => y (Fin.castAdd m i)) a) *
      ∑ a, v (fun j => y (Fin.natAdd n j)) a :=
  sum_sideBySide (fill_add n m) w v y

/-! ## By chance -/

/-- **Side by side.** If two groups come by chance, so do the two side by side. -/
theorem chances_beside {w : Row Q n} {v : Row Q m} (hw : ChancesOfRow w) (hv : ChancesOfRow v) :
    ChancesOfRow (sideBySideRows w v) where
  not_below _ _ := mul_nonneg (hw.not_below _ _) (hv.not_below _ _)
  add_up y := by rw [sum_beside, hw.add_up, hv.add_up, one_mul]
  others_by_themselves := others_beside hw.others_by_themselves hv.others_by_themselves

/-- **A toss.** If two ways come by chance, so does a toss between them. -/
theorem chances_tossed {w v : Row Q n} (hw : ChancesOfRow w) (hv : ChancesOfRow v) {c : ℝ}
    (h0 : 0 ≤ c) (h1 : c ≤ 1) : ChancesOfRow (tossRow c w v) where
  not_below y a := add_nonneg (mul_nonneg h0 (hw.not_below y a))
    (mul_nonneg (sub_nonneg.mpr h1) (hv.not_below y a))
  add_up y := by
    simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hw.add_up, hv.add_up]
    ring
  others_by_themselves i x a q := by
    simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hw.others_by_themselves, hv.others_by_themselves]

/-- **One has answered.** If all answers come by chance, so do those of the others once one of the
things has answered. -/
theorem chances_heard {w : Row Q (n + 1)} (hw : ChancesOfRow w) (i : Fin (n + 1)) (q : Q) (b : Bool)
    {M : ℝ} (hM : M ≠ 0) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = M) :
    ChancesOfRow fun x a => andTheOneAt i w q b x a / M where
  not_below y a := by
    refine div_nonneg (hw.not_below _ _) ?_
    rw [← hs y]
    exact Finset.sum_nonneg fun a _ => hw.not_below _ _
  add_up y := by rw [← Finset.sum_div, hs, div_self hM]
  others_by_themselves j x a p := by
    simp only [← Finset.sum_div]
    rw [others_andTheOneAt hw.others_by_themselves i q b j x a p]

/-! ## Steady rows -/

/-- **Steady:** the numbers of the row add up to one for each row of questions, and how likely the
answers of the others are does not hang on what the one is asked. (Numbers below nought are not
ruled out.) -/
def Steady (w : Row Q n) : Prop := OthersByThemselves w ∧ ∀ y, ∑ a, w y a = 1

theorem steady_of_chances {w : Row Q n} (h : ChancesOfRow w) : Steady w :=
  ⟨h.others_by_themselves, h.add_up⟩

/-- **All that can come about is steady,** if all groups that are there at the beginning are, and
if the step keeps sums. -/
theorem steady_of_groups {W : Beginning Q} (hT : KeepsSums W.step)
    (hg : ∀ n, ∀ w ∈ W.groups n, Steady w) {n : ℕ} {w : Row Q n} (h : CanComeAbout W n w) :
    Steady w := by
  induction h with
  | there h => exact hg _ _ h
  | beside _ _ ihw ihv =>
    exact ⟨others_beside ihw.1 ihv.1, fun y => by rw [sum_beside, ihw.2, ihv.2, one_mul]⟩
  | step i j hij _ ih =>
    exact ⟨others_stepAmong hT.steady ih.1 hij, fun y => by rw [total_stepAmong hT ih.1 hij, ih.2]⟩
  | toss c _ _ _ _ ih1 ih2 =>
    refine ⟨fun i x a q => ?_, fun y => ?_⟩
    · simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [ih1.1 i x a q, ih2.1 i x a q]
    · simp only [tossRow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [ih1.2, ih2.2]
      ring
  | heard i q b m hm _ hs ih =>
    refine ⟨fun j x a p => ?_, fun y => ?_⟩
    · simp only [← Finset.sum_div]
      rw [others_andTheOneAt ih.1 i q b j x a p]
    · rw [← Finset.sum_div, hs, div_self hm]

/-- A steady row of one is a way whose chances of yes and no add up to one for each question. -/
theorem byItself_steady {w : Row Q 1} (h : Steady w) (q : Q) :
    byItself w q true + byItself w q false = 1 := by
  have h1 := h.2 fun _ => q
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at h1
  exact h1

/-! ## A kind of thing as a beginning, and the other way round -/

/-- **A beginning with single things only:** those of the kind `K`, and no other group. -/
def singles (K : KindOfThing Q) : Beginning Q where
  groups
    | 1 => {w | byItself w ∈ K.ways}
    | _ => ∅
  step := K.step

theorem singles_there {K : KindOfThing Q} {n : ℕ} {w : Row Q n} (h : w ∈ (singles K).groups n) :
    ∃ x ∈ K.ways, ∃ e : n = 1, w = e ▸ rowOfOne x := by
  match n, w, h with
  | 0, _, h => exact h.elim
  | 1, w, h => exact ⟨byItself w, h, rfl, (rowOfOne_byItself w).symm⟩
  | _ + 2, _, h => exact h.elim

/-- To show something of all groups that are there at the beginning with single things only, it is
enough to show it for the single things. -/
theorem singles_all {K : KindOfThing Q} {P : ∀ n, Row Q n → Prop}
    (h : ∀ x ∈ K.ways, P 1 (rowOfOne x)) : ∀ n, ∀ w ∈ (singles K).groups n, P n w := by
  intro n w hw
  obtain ⟨x, hx, rfl, rfl⟩ := singles_there hw
  exact h x hx

/-- Each way of the kind can come about. -/
theorem single_comes_about {K : KindOfThing Q} {x : Way Q} (hx : x ∈ K.ways) :
    CanComeAbout (singles K) 1 (rowOfOne x) :=
  .there (n := 1) (w := rowOfOne x) hx

/-- **From the three demands back to the four.** Let there be single things only at the beginning,
those of the kind `K`. What can come about then comes about with the kind `K` in the sense of the
four demands (`ComesAbout`). Condition: in each row that comes about with `K` the chances add up to
one. -/
theorem comes_about_of_singles {K : KindOfThing Q}
    (h1 : ∀ (n : ℕ) (w : Row Q n), ComesAbout K n w → ∀ y, ∑ a, w y a = 1) {n : ℕ} {w : Row Q n}
    (h : CanComeAbout (singles K) n w) : ComesAbout K n w := by
  induction h with
  | there h =>
    obtain ⟨x, hx, rfl, rfl⟩ := singles_there h
    exact way_comes_about hx
  | beside _ _ h2 h3 => exact side_by_side_comes_about h1 h2 h3 _ _ (fill_add _ _)
  | step i j hij _ ih => exact .step i j hij ih
  | toss c h0 h1 _ _ h2 h3 => exact .toss c h0 h1 h2 h3
  | heard i q b m hm _ hs ih => exact .heard i q b m hm ih hs

end Three.LeftOut
end HalfATrade
