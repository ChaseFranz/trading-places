import TradingPlaces.Proof.FourDemandsSeveralRead
import TradingPlaces.Proof.FourDemandsSeveralRim

/-!
# Three demands: what is told of the groups tells what is told of the single things
(part 5, beside *things of things*)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

There are `m` groups of `n` things each. If one knows how likely each row of answers of the single
things is, one also knows how likely each row of answers of the groups is (`Several.readWholes`).

What is proved here, in plain words:

* `told_of_groups_tells`: nothing is lost by this. If two rows for the single things tell the same
  of the groups, they are the same, if in each of them how likely an answer of the others is does
  not hang on what the one is asked. The list of questions is any finite list with one question at
  least, and a group has one thing at least. Nothing is said of quantum things.

The way: this is known for quantum things that are asked a full list (`Several.readWholes_tells`).
There are full lists with as many questions as one likes. So give each question of the given list
one name or more among the questions of such a full list, so that each name stands for one question.
Then both rows are tables of Hermitian matrices, and they are the same.
-/

namespace HalfATrade

open Matrix Levels AnyNumber Several

namespace Three

section Names

variable {P Q : Type*} {k m n : ℕ}

/-- A row, if the questions have other names: `ρ` tells for which question a name stands. -/
def byNames (ρ : P → Q) (w : Row Q k) : Row P k := fun y a => w (fun i => ρ (y i)) a

/-- A question to a group, read by the names. -/
def groupByNames (ρ : P → Q) (o : OfSeveral P n) : OfSeveral Q n :=
  ⟨fun i => (o.1 i).map ρ, by
    obtain ⟨i, hi⟩ := o.2
    exact ⟨i, fun h => hi (Option.map_eq_none_iff.mp h)⟩⟩

/-- With other names for the questions, too, how likely an answer of the others is does not hang on
what the one is asked. -/
theorem others_byNames (ρ : P → Q) {w : Row Q k} (hw : OthersByThemselves w) :
    OthersByThemselves (byNames ρ w) := by
  intro i x a q
  have h : ∀ q', (fun j => ρ (Function.update x i q' j)) =
      Function.update (fun j => ρ (x j)) i (ρ q') := by
    intro q'
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  simp only [byNames, h]
  exact hw i _ a _

/-- What the single things tell of the groups goes along with the names, if the question that is
written down for those who are not asked is named by the one that is written down for them. -/
theorem read_byNames [Nonempty P] [Nonempty Q] {ρ : P → Q}
    (hρ : ρ (Classical.arbitrary P) = Classical.arbitrary Q) (w : Row Q (m * n))
    (o : Fin m → OfSeveral P n) (a : Fin m → Bool) :
    readWholes m n (byNames ρ w) o a = readWholes m n w (fun j => groupByNames ρ (o j)) a := by
  have h1 : ∀ u : Option P, ρ (u.getD (Classical.arbitrary P)) =
      (u.map ρ).getD (Classical.arbitrary Q) := by
    rintro (_ | q)
    · exact hρ
    · rfl
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 : (∀ j, (a j = true ↔ ∀ i, ((o j).1 i).isSome → c (finProdFinEquiv (j, i)) = true)) ↔
      ∀ j, (a j = true ↔ ∀ i, ((groupByNames ρ (o j)).1 i).isSome →
        c (finProdFinEquiv (j, i)) = true) := by
    simp only [groupByNames, Option.isSome_map]
  simp only [h2]
  split_ifs
  · exact congrArg (fun y => w y c) (funext fun t => h1 _)
  · rfl

end Names

section Tells

variable {Q : Type*} [Finite Q] [Nonempty Q] {m n : ℕ}

omit [Finite Q] in
/-- There is a full list, for some number of levels, whose questions can serve as names for those of
a given finite list. -/
theorem exists_names [Finite Q] : ∃ (N K : ℕ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ),
    FullList E ∧ ∃ _ : Nonempty (Fin K), ∃ ρ : Fin K → Q,
      Function.Surjective ρ ∧ ρ (Classical.arbitrary (Fin K)) = Classical.arbitrary Q := by
  classical
  have := Fintype.ofFinite Q
  let N := Fintype.card Q + 1
  obtain ⟨E, hE, -⟩ := exists_fullList N (Nat.succ_pos _)
  have h1 : Fintype.card Q ≤ N ^ 2 - 1 := by
    have h2 : N ^ 2 = Fintype.card Q * Fintype.card Q + 2 * Fintype.card Q + 1 := by
      simp only [N]
      ring
    omega
  have h3 : Nonempty (Fin (N ^ 2 - 1)) := ⟨⟨0, lt_of_lt_of_le Fintype.card_pos h1⟩⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (N ^ 2 - 1))
    (by rwa [Fintype.card_fin])
  let ρ₀ : Fin (N ^ 2 - 1) → Q := Function.invFun g
  let s : Q ≃ Q := Equiv.swap (ρ₀ (Classical.arbitrary _)) (Classical.arbitrary Q)
  refine ⟨N, _, E, hE, h3, s ∘ ρ₀, s.surjective.comp (Function.invFun_surjective g.injective), ?_⟩
  exact Equiv.swap_apply_left _ _

/-- **What is told of the groups tells what is told of the single things.** Conditions: a finite
list of questions, one at least; `m` groups of `n + 1` things each; and in both rows for the single
things how likely an answer of the others is does not hang on what the one is asked. If both rows
tell the same of the groups, they are the same. -/
theorem told_of_groups_tells {w v : Row Q (m * (n + 1))} (hw : OthersByThemselves w)
    (hv : OthersByThemselves v) (h : readWholes m (n + 1) w = readWholes m (n + 1) v) : w = v := by
  obtain ⟨N, K, E, hE, _, ρ, hρ, hρ0⟩ := exists_names (Q := Q)
  obtain ⟨R, hR, h1⟩ := exists_matrix hE _ (others_byNames ρ hw)
  obtain ⟨S, hS, h2⟩ := exists_matrix hE _ (others_byNames ρ hv)
  have h3 : readWholes m (n + 1) (byNames ρ w) = readWholes m (n + 1) (byNames ρ v) := by
    funext o a
    rw [read_byNames hρ0, read_byNames hρ0, h]
  rw [← h1, ← h2] at h3
  have h4 : byNames ρ w = byNames ρ v := by
    rw [← h1, ← h2, readWholes_tells hE hR hS h3]
  funext y a
  have h5 := congrFun (congrFun h4 fun i => Function.surjInv hρ (y i)) a
  simpa only [byNames, Function.surjInv_eq hρ] using h5

end Tells

end Three

end HalfATrade
