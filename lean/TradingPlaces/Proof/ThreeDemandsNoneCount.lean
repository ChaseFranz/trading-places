import TradingPlaces.Proof.ThreeDemandsNoneRows

/-!
# Three demands: what can come about with so many things in all (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

**What is said and proved here.**

* `WithNoMoreThan W k n w`: the group of `n` things can come to be in the way `w`, and no more than
  `k` things are used for it in all. Those that have been asked on the way and are gone still count.
* `count_iff`: something can come about if and only if it can come about with no more than so many
  things in all, for some number.
* `not_below_with`: begin with single things of some kind. If no chance falls below nought for up to
  `k` things that begin each on its own and then take steps, any two of them, as often as one likes,
  then no chance falls below nought in anything that can come about with no more than `k` things in
  all, by steps, by tosses, by putting side by side and by asking.

**The way, in plain words.** Whatever comes about with `k` things in all is a sum of parts of rows
that come of steps alone with no more than `k` things: first take all the steps, then let some of
the things answer (`GatheredWithin`). No part of a row has a number below nought if the row has
none.
-/

namespace HalfATrade

open AnyNumber Gather

variable {Q : Type*}

/-- **What can come about if no more than `k` things are used in all.** This is as in
`CanComeAbout`, but one counts the things. A group that is there from the beginning uses as many
things as it holds. Two groups side by side use the things of the one and those of the other. A step
uses no more things, nor does asking: the one that has been asked was counted before. For a toss
each of the two ways may use up to `k` things, for only one of the two has to be made. -/
inductive WithNoMoreThan (W : Beginning Q) : (k n : ℕ) → Row Q n → Prop
  | there {k n : ℕ} {w : Row Q n} (h : w ∈ W.groups n) (hk : n ≤ k) : WithNoMoreThan W k n w
  | beside {k l n m : ℕ} {w : Row Q n} {v : Row Q m} (hw : WithNoMoreThan W k n w)
      (hv : WithNoMoreThan W l m v) : WithNoMoreThan W (k + l) (n + m) (sideBySideRows w v)
  | step {k n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : WithNoMoreThan W k n w) :
      WithNoMoreThan W k n (stepAmong W.step i j w)
  | toss {k n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : WithNoMoreThan W k n w)
      (hv : WithNoMoreThan W k n v) : WithNoMoreThan W k n (tossRow c w v)
  | heard {k n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : WithNoMoreThan W k (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      WithNoMoreThan W k n fun x a => andTheOneAt i w q b x a / m

namespace Three.LeftOut

variable {W : Beginning Q} {K : KindOfThing Q} {k l n m : ℕ}

/-- If more things may be used, all that could come about before still can. -/
theorem count_mono {w : Row Q n} (h : WithNoMoreThan W k n w) : ∀ {l : ℕ}, k ≤ l →
    WithNoMoreThan W l n w := by
  induction h with
  | there h hk => exact fun hl => .there h (hk.trans hl)
  | @beside k l n m w v _ _ ih1 ih2 =>
    intro l' hl
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hl
    have h1 := (ih1 (le_refl k)).beside (ih2 (Nat.le_add_right l c))
    rwa [← Nat.add_assoc] at h1
  | step i j hij _ ih => exact fun hl => .step i j hij (ih hl)
  | toss c h0 h1 _ _ ih1 ih2 => exact fun hl => .toss c h0 h1 (ih1 hl) (ih2 hl)
  | heard i q b m hm _ hs ih => exact fun hl => .heard i q b m hm (ih hl) hs

/-- **Each thing that can come about does so with some number of things in all,** and the other way
round. -/
theorem count_iff {w : Row Q n} : CanComeAbout W n w ↔ ∃ k, WithNoMoreThan W k n w := by
  constructor
  · intro h
    induction h with
    | @there n w h => exact ⟨n, .there h le_rfl⟩
    | beside _ _ ih1 ih2 =>
      obtain ⟨k, h1⟩ := ih1
      obtain ⟨l, h2⟩ := ih2
      exact ⟨k + l, .beside h1 h2⟩
    | step i j hij _ ih =>
      obtain ⟨k, h1⟩ := ih
      exact ⟨k, .step i j hij h1⟩
    | toss c h0 h1 _ _ ih1 ih2 =>
      obtain ⟨k, h2⟩ := ih1
      obtain ⟨l, h3⟩ := ih2
      exact ⟨max k l, .toss c h0 h1 (count_mono h2 (le_max_left k l))
        (count_mono h3 (le_max_right k l))⟩
    | heard i q b m hm _ hs ih =>
      obtain ⟨k, h1⟩ := ih
      exact ⟨k, .heard i q b m hm h1 hs⟩
  · rintro ⟨k, h⟩
    induction h with
    | there h _ => exact .there h
    | beside _ _ ih1 ih2 => exact .beside ih1 ih2
    | step i j hij _ ih => exact .step i j hij ih
    | toss c h0 h1 _ _ ih1 ih2 => exact .toss c h0 h1 ih1 ih2
    | heard i q b m hm _ hs ih => exact .heard i q b m hm ih hs

/-! ## Steps alone, side by side -/

/-- Things that are each on their own, side by side with others that are each on their own. -/
theorem apart_beside (x : Fin n → Way Q) (x' : Fin m → Way Q) :
    sideBySideRows (allApart x) (allApart x') = allApart (Fin.append x x') := by
  funext y a
  simp only [sideBySideRows, allApart, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- **Steps in two groups side by side.** If each of two groups comes of steps alone, so do the two
side by side: first take the steps of the one group, then those of the other. -/
theorem steps_beside {w : Row Q n} {v : Row Q m} (hw : ComesOfSteps K w) (hv : ComesOfSteps K v) :
    ComesOfSteps K (sideBySideRows w v) := by
  induction hw with
  | apart x hx =>
    induction hv with
    | apart x' hx' =>
      rw [apart_beside]
      refine .apart _ fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact hx i
      · rw [Fin.append_right]
        exact hx' j
    | step i j hij _ ih =>
      rw [beside_eq, sideBySide_comm, step_sideBySide (fill_add n m).comm, sideBySide_comm]
      exact .step _ _ ((fill_add n m).right.ne hij) ih
  | step i j hij _ ih =>
    rw [beside_eq, step_sideBySide (fill_add n m)]
    exact .step _ _ ((fill_add n m).left.ne hij) ih

/-! ## Parts of rows that come of steps with no more than so many things -/

/-- **What is gathered from no more than `k` things:** the parts of rows that come of steps, for `k`
things at most, and all that sums and factors from nought on make of them. -/
inductive GatheredWithin (K : KindOfThing Q) (k : ℕ) {n : ℕ} : Row Q n → Prop
  | part {m : ℕ} (hm : m ≤ k) (e : Fin n → Fin m) (he : Function.Injective e) {v : Row Q m}
      (hv : ComesOfSteps K v) (y : Fin m → Q) (a : Fin m → Bool) :
      GatheredWithin K k (partOf e v y a)
  | sum {w v : Row Q n} (hw : GatheredWithin K k w) (hv : GatheredWithin K k v) :
      GatheredWithin K k (w + v)
  | size {w : Row Q n} (t : ℝ) (ht : 0 ≤ t) (hw : GatheredWithin K k w) : GatheredWithin K k (t • w)

/-- If more things may be used, what was gathered before still is. -/
theorem within_mono {w : Row Q n} (h : GatheredWithin K k w) (hl : k ≤ l) :
    GatheredWithin K l w := by
  induction h with
  | part hm e he hv y a => exact .part (hm.trans hl) e he hv y a
  | sum _ _ h1 h2 => exact .sum h1 h2
  | size t ht _ h1 => exact .size t ht h1

/-- What comes of steps with no more than `k` things is gathered from `k` things. -/
theorem within_of_steps {w : Row Q n} (h : ComesOfSteps K w) (hn : n ≤ k) (q : Q) :
    GatheredWithin K k w := by
  have e : partOf id w (fun _ => q) (fun _ => true) = w := by
    funext y a
    simp only [partOf, Function.extend_id]
  rw [← e]
  exact .part hn id Function.injective_id h _ _

theorem within_step {w : Row Q n} (h : GatheredWithin K k w) {i j : Fin n} (hij : i ≠ j) :
    GatheredWithin K k (stepAmong K.step i j w) := by
  induction h with
  | part hm e he hv y a =>
    rw [stepAmong_partOf K.step he]
    exact .part hm e he (.step _ _ (he.ne hij) hv) y a
  | sum _ _ h1 h2 =>
    rw [stepAmong_add]
    exact .sum h1 h2
  | size t ht _ h1 =>
    rw [stepAmong_smul]
    exact .size t ht h1

theorem within_heard {w : Row Q (n + 1)} (h : GatheredWithin K k w) (i : Fin (n + 1)) (q : Q)
    (b : Bool) : GatheredWithin K k (andTheOneAt i w q b) := by
  induction h with
  | @part m hm e he v hv y a =>
    have h1 : andTheOneAt i (partOf e v y a) q b = partOf (fun j => e (i.succAbove j)) v
        (Function.update y (e i) q) (Function.update a (e i) b) := by
      funext y' a'
      simp only [andTheOneAt, partOf, extend_insertNth he]
    rw [h1]
    exact .part hm _ (he.comp Fin.succAbove_right_injective) hv _ _
  | sum _ _ h1 h2 => exact .sum h1 h2
  | size t ht _ h1 => exact .size t ht h1

/-- The places of two parts, side by side. -/
def placesBeside {n m n' m' : ℕ} (e : Fin n → Fin m) (e' : Fin n' → Fin m') :
    Fin (n + n') → Fin (m + m') :=
  Fin.addCases (fun i => Fin.castAdd m' (e i)) fun j => Fin.natAdd m (e' j)

theorem placesBeside_injective {n m n' m' : ℕ} {e : Fin n → Fin m} {e' : Fin n' → Fin m'}
    (he : Function.Injective e) (he' : Function.Injective e') :
    Function.Injective (placesBeside e e') := by
  intro a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;>
      simp only [placesBeside, Fin.addCases_left, Fin.addCases_right] <;> intro h
  · rw [he (Fin.castAdd_injective m m' h)]
  · exact absurd h ((fill_add m m').ne _ _)
  · exact absurd h.symm ((fill_add m m').ne _ _)
  · rw [he' (Fin.natAdd_injective m' m h)]

/-- What the first group reads at the places of two parts side by side. -/
theorem read_first {γ : Type*} {n m n' m' : ℕ} {e : Fin n → Fin m} {e' : Fin n' → Fin m'}
    (he : Function.Injective e) (he' : Function.Injective e') (z : Fin (n + n') → γ) (y : Fin m → γ)
    (y' : Fin m' → γ) :
    (fun i => Function.extend (placesBeside e e') z (Fin.append y y') (Fin.castAdd m' i)) =
      Function.extend e (fun i => z (Fin.castAdd n' i)) y := by
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    have h1 : Fin.castAdd m' (e j) = placesBeside e e' (Fin.castAdd n' j) := by
      simp only [placesBeside, Fin.addCases_left]
    rw [h1, (placesBeside_injective he he').extend_apply, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply', Fin.append_left]
    rintro ⟨a, ha⟩
    revert ha
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp only [placesBeside, Fin.addCases_left, Fin.addCases_right] <;> intro ha
    · exact hi ⟨j, Fin.castAdd_injective m m' ha⟩
    · exact (fill_add m m').ne _ _ ha.symm

/-- What the second group reads at the places of two parts side by side. -/
theorem read_second {γ : Type*} {n m n' m' : ℕ} {e : Fin n → Fin m} {e' : Fin n' → Fin m'}
    (he : Function.Injective e) (he' : Function.Injective e') (z : Fin (n + n') → γ) (y : Fin m → γ)
    (y' : Fin m' → γ) :
    (fun i => Function.extend (placesBeside e e') z (Fin.append y y') (Fin.natAdd m i)) =
      Function.extend e' (fun i => z (Fin.natAdd n i)) y' := by
  funext i
  by_cases hi : ∃ j, e' j = i
  · obtain ⟨j, rfl⟩ := hi
    have h1 : Fin.natAdd m (e' j) = placesBeside e e' (Fin.natAdd n j) := by
      simp only [placesBeside, Fin.addCases_right]
    rw [h1, (placesBeside_injective he he').extend_apply, he'.extend_apply]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply', Fin.append_right]
    rintro ⟨a, ha⟩
    revert ha
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp only [placesBeside, Fin.addCases_left, Fin.addCases_right] <;> intro ha
    · exact (fill_add m m').ne _ _ ha
    · exact hi ⟨j, Fin.natAdd_injective m' m ha⟩

/-- **Two gathered groups side by side.** If the one is gathered from no more than `k` things and
the other from no more than `l`, then the two side by side are gathered from no more than `k + l`.
-/
theorem within_beside {w : Row Q n} {v : Row Q m} (hw : GatheredWithin K k w)
    (hv : GatheredWithin K l v) : GatheredWithin K (k + l) (sideBySideRows w v) := by
  induction hw with
  | part hm e he hu y a =>
    induction hv with
    | part hm' e' he' hu' y' a' =>
      have h1 : ∀ {m1 m2 : ℕ} (e : Fin n → Fin m1) (e' : Fin m → Fin m2) (u : Row Q m1)
          (u' : Row Q m2) (y : Fin m1 → Q) (a : Fin m1 → Bool) (y' : Fin m2 → Q)
          (a' : Fin m2 → Bool),
          Function.Injective e → Function.Injective e' →
            sideBySideRows (partOf e u y a) (partOf e' u' y' a') = partOf (placesBeside e e')
              (sideBySideRows u u') (Fin.append y y') (Fin.append a a') := by
        intro m1 m2 e e' u u' y a y' a' he he'
        funext z c
        simp only [sideBySideRows, partOf, read_first he he', read_second he he']
      rw [h1 _ _ _ _ _ _ _ _ he he']
      exact .part (Nat.add_le_add hm hm') _ (placesBeside_injective he he')
        (steps_beside hu hu') _ _
    | @sum v v' _ _ h1 h2 =>
      have e1 : ∀ u : Row Q n, sideBySideRows u (v + v') =
          sideBySideRows u v + sideBySideRows u v' := by
        intro u
        funext y a
        simp only [sideBySideRows, Pi.add_apply]
        ring
      rw [e1]
      exact .sum h1 h2
    | @size v t ht _ h1 =>
      have e1 : ∀ u : Row Q n, sideBySideRows u (t • v) = t • sideBySideRows u v := by
        intro u
        funext y a
        simp only [sideBySideRows, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e1]
      exact .size t ht h1
  | @sum w w' _ _ h1 h2 =>
    have e1 : sideBySideRows (w + w') v = sideBySideRows w v + sideBySideRows w' v := by
      funext y a
      simp only [sideBySideRows, Pi.add_apply]
      ring
    rw [e1]
    exact .sum h1 h2
  | @size w t ht _ h1 =>
    have e1 : sideBySideRows (t • w) v = t • sideBySideRows w v := by
      funext y a
      simp only [sideBySideRows, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1]
    exact .size t ht h1

/-- No number of what is gathered from `k` things is below nought, if this is so for the rows that
come of steps with no more than `k` things. -/
theorem not_below_of_within (h0 : ∀ m ≤ k, ∀ v : Row Q m, ComesOfSteps K v → ∀ y a, 0 ≤ v y a)
    {w : Row Q n} (h : GatheredWithin K k w) : ∀ y a, 0 ≤ w y a := by
  induction h with
  | part hm e he hv y a => exact fun y' a' => h0 _ hm _ hv _ _
  | sum _ _ h1 h2 => exact fun y a => add_nonneg (h1 y a) (h2 y a)
  | size t ht _ h1 => exact fun y a => mul_nonneg ht (h1 y a)

/-- **What can come about with no more than `k` things in all is gathered from `k` things.** There
are single things only at the beginning, those of the kind `K`, and for up to `k` of them no chance
falls below nought by steps alone. -/
theorem within_of_count [Nonempty Q] {w : Row Q n} (h : WithNoMoreThan (singles K) k n w) :
    (∀ m ≤ k, ∀ v : Row Q m, ComesOfSteps K v → ∀ y a, 0 ≤ v y a) → GatheredWithin K k w := by
  induction h with
  | there h hk =>
    intro _
    obtain ⟨x, hx, rfl, rfl⟩ := singles_there h
    obtain ⟨q⟩ := ‹Nonempty Q›
    refine within_of_steps ?_ hk q
    rw [← allApart_one]
    exact .apart _ fun _ => hx
  | beside _ _ ih1 ih2 =>
    intro h0
    exact within_beside (ih1 fun m hm => h0 m (by omega)) (ih2 fun m hm => h0 m (by omega))
  | step i j hij _ ih => exact fun h0 => within_step (ih h0) hij
  | toss c hc hc' _ _ ih1 ih2 =>
    intro h0
    rw [tossRow_eq]
    exact .sum (.size c hc (ih1 h0)) (.size _ (sub_nonneg.mpr hc') (ih2 h0))
  | @heard k n w i q b m hm _ hs ih =>
    intro h0
    have h1 := within_heard (ih h0) i q b
    have h2 : 0 ≤ m := by
      rw [← hs fun _ => q]
      exact Finset.sum_nonneg fun a _ => not_below_of_within h0 h1 _ _
    have e : (fun x a => andTheOneAt i w q b x a / m) = m⁻¹ • andTheOneAt i w q b := by
      funext x a
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [e]
    exact .size _ (inv_nonneg.mpr h2) h1

/-- **No chance below nought with no more than `k` things in all.** Let there be single things only
at the beginning, those of the kind `K`, with one question at least. If no chance falls below nought
for up to `k` things that begin each on its own and take steps, any two of them, as often as one
likes, then no chance is below nought in anything that can come about with no more than `k` things
in all. -/
theorem not_below_with [Nonempty Q]
    (h0 : ∀ m ≤ k, ∀ v : Row Q m, ComesOfSteps K v → ∀ y a, 0 ≤ v y a) {w : Row Q n}
    (h : WithNoMoreThan (singles K) k n w) : ∀ y a, 0 ≤ w y a :=
  not_below_of_within h0 (within_of_count h h0)

end Three.LeftOut

end HalfATrade
