import TradingPlaces.Proof.FourDemandsBackKinds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Set.Card

/-!
# Four demands: how few ways of one thing are enough (part 5)

**What is proved here.** The claims S and U say that the ways of one thing are among those of a
quantum thing, and that there may be fewer. How few?

* `few_ways_will_do`: for each full list of questions for `N` levels there is a kind of thing with
  just `N` times `N` ways of one thing that is half traded and meets the four demands. And these
  ways can be as near to the middle as one likes, where all levels are equally likely.
* `ways_at_least`: fewer will not do. If each of finitely many questions asks for something of its
  own, one question at least, and yes and no add up to one, then there is one way more than there
  are questions, at least. For a full list that is `N` times `N`.

**The way, in plain words.** Begin with the middle, and for each question go a little way from
there in the direction in which only the answer to this question changes. For the second claim:
the ways, each written as a list of the chances of yes with a one before it, make all lists of
numbers of this length by sums and multiples. So there are at least as many of them as such a list
has places.
-/

namespace HalfATrade

open Matrix Levels
open scoped Kronecker ComplexOrder

variable {Q : Type*} {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}

/-- The middle: the density matrix in which all levels are equally likely. -/
noncomputable def middle (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem density_middle (hN : 0 < N) : Density (middle N) := by
  refine ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩
  rw [middle, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast hN.ne')

/-- **A little way from the middle, for one question alone.** For a full list, for each question
`q` and each distance `e` above nought there is a density matrix whose chances are those of the
middle for each other question, and differ from them for `q`, but by less than `e`. -/
theorem near_the_middle (hE : FullList E) (q : Q) {e : ℝ} (he : 0 < e) :
    ∃ r, Density r ∧ chances E (middle N) q ≠ chances E r q ∧
      (∀ p, p ≠ q → chances E (middle N) p = chances E r p) ∧
        ∀ p a, |chances E r p a - chances E (middle N) p a| < e := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr hE.nonempty
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨D, hD, h0, hq, hp⟩ := exists_direction hE q
  obtain ⟨c, hc, h1, -⟩ := exists_bound hD
  -- the length of the way
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t * c ≤ (N : ℝ)⁻¹ ∧ t * 2 < e := by
    have a1 : 0 < (N : ℝ)⁻¹ / c := by positivity
    refine ⟨min ((N : ℝ)⁻¹ / c) (e / 3), lt_min a1 (by positivity), ?_, ?_⟩
    · calc min ((N : ℝ)⁻¹ / c) (e / 3) * c ≤ (N : ℝ)⁻¹ / c * c :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hc.le
        _ = (N : ℝ)⁻¹ := div_mul_cancel₀ _ hc.ne'
    · have a2 := min_le_right ((N : ℝ)⁻¹ / c) (e / 3)
      linarith
  have hd : ∀ p a, chances E (middle N + t • D) p a =
      chances E (middle N) p a + t * (D * answer E p a).trace.re := by
    intro p a
    simp only [chances, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
  have hyes : (D * answer E q true).trace.re = 2 := by
    simp only [answer]
    rw [hq]
    rfl
  have hno : (D * answer E q false).trace.re = -2 := by
    simp only [answer]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, h0, hq, zero_sub]
    simp
  have hother : ∀ p, p ≠ q → ∀ a, (D * answer E p a).trace = 0 := by
    intro p hpq a
    cases a
    · simp only [answer]
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, h0, hp p hpq, sub_zero]
    · exact hp p hpq
  refine ⟨middle N + t • D, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have a1 : (((N : ℝ)⁻¹ - t * c) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht1)
    have a2 := a1.add (h1.smul ht.le)
    convert a2 using 1
    rw [middle]
    module
  · rw [Matrix.trace_add, (density_middle hN).trace_one, Matrix.trace_smul, h0, smul_zero, add_zero]
  · intro h
    have h2 := congrFun h true
    rw [hd, hyes] at h2
    linarith
  · intro p hpq
    funext a
    rw [hd, hother p hpq, Complex.zero_re, mul_zero, add_zero]
  · intro p a
    rw [hd, add_sub_cancel_left]
    by_cases hpq : p = q
    · subst hpq
      cases a
      · rw [hno, abs_lt]
        constructor <;> linarith
      · rw [hyes, abs_lt]
        constructor <;> linarith
    · rw [hother p hpq, Complex.zero_re, mul_zero, abs_zero]
      exact he

/-- **Few ways will do.** For each full list of finitely many questions for `N` levels, and for
each distance `e` above nought, there is a kind of thing that is half traded as quantum things are
and meets the four demands, in which there are just `N` times `N` ways of one thing. The chances
of all of them differ from those of the middle by less than `e`. -/
theorem few_ways_will_do [Finite Q] (hE : FullList E) {e : ℝ} (he : 0 < e) :
    ∃ K : KindOfThing Q, K.ways.ncard = N ^ 2 ∧
      (∀ x ∈ K.ways, ∀ q a, |x q a - chances E (middle N) q a| < e) ∧
        HalfTradedAs E K ∧ ∀ i, Asks K i := by
  have := Fintype.ofFinite Q
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr hE.nonempty
  choose r hr h1 h2 h3 using fun q => near_the_middle hE q he
  let x : Option Q → Way Q := fun o => o.elim (chances E (middle N)) fun q => chances E (r q)
  have hx : Function.Injective x := by
    rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd (congrFun h q) (h1 q)
    · exact absurd (congrFun h p).symm (h1 p)
    · by_contra hpq
      have h4 : p ≠ q := fun h5 => hpq (congrArg some h5)
      exact h1 p ((h2 q p h4).trans (congrFun h p).symm)
  let K : KindOfThing Q := ⟨Set.range x, (quantumKind hE).step⟩
  have hK : HalfTradedAs E K := by
    refine ⟨?_, (quantumKind_half hE).2⟩
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact ⟨_, density_middle hN, rfl⟩
    | some q => exact ⟨_, hr q, rfl⟩
  refine ⟨K, ?_, ?_, hK, demands_of_quantum hE hK fun q => ?_⟩
  · have h4 : (Set.range x).ncard = Fintype.card (Option Q) := by
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hx, Nat.card_eq_fintype_card]
    change (Set.range x).ncard = N ^ 2
    rw [h4, Fintype.card_option, hE.card_add_one, Fintype.card_fin]
  · rintro _ ⟨o, rfl⟩ q a
    cases o with
    | none =>
      change |chances E (middle N) q a - chances E (middle N) q a| < e
      rw [sub_self, abs_zero]
      exact he
    | some p => exact h3 p q a
  · exact ⟨_, ⟨none, rfl⟩, _, ⟨some q, rfl⟩, h1 q, h2 q⟩

/-- **Fewer will not do.** Take a kind of thing with finitely many questions, one at least, in
which yes and no add up to one for each way and each question. If each question asks for something
of its own (the demand 1), and there are finitely many ways of one thing, then there is one way
more than there are questions, at least. (Two steps, the trade and all other demands do not matter
here.) -/
theorem ways_at_least [Fintype Q] [Nonempty Q] {K : KindOfThing Q}
    (hc : ∀ x ∈ K.ways, ∀ q, x q true + x q false = 1) (h1 : Asks K 1) (hf : K.ways.Finite) :
    Fintype.card Q + 1 ≤ K.ways.ncard := by
  classical
  -- each way as a list of the chances of yes, with a one before it
  let v : Way Q → Option Q → ℝ := fun x o => o.elim 1 fun q => x q true
  have hsome : ∀ q, (Pi.single (some q) 1 : Option Q → ℝ) ∈ Submodule.span ℝ (v '' K.ways) := by
    intro q
    obtain ⟨x, hx, y, hy, hxy, h2⟩ := h1 q
    have a1 : x q true - y q true ≠ 0 := by
      intro h
      refine hxy (funext fun a => ?_)
      cases a
      · linarith [hc x hx q, hc y hy q]
      · linarith
    have a2 : (Pi.single (some q) 1 : Option Q → ℝ) = (x q true - y q true)⁻¹ • (v x - v y) := by
      funext o
      rcases o with _ | p
      · simp [v]
      · by_cases hpq : p = q
        · subst hpq
          simp [v, inv_mul_cancel₀ a1]
        · have a3 : (some p : Option Q) ≠ some q := fun h => hpq (Option.some.inj h)
          simp [v, h2 p hpq, a3]
    rw [a2]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      (Submodule.subset_span ⟨y, hy, rfl⟩))
  have htop : Submodule.span ℝ (v '' K.ways) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨q⟩ := ‹Nonempty Q›
    obtain ⟨x, hx, -⟩ := h1 q
    have a1 : z = z none • v x +
        ∑ p, (z (some p) - z none * x p true) • (Pi.single (some p) 1 : Option Q → ℝ) := by
      funext o
      rcases o with _ | p
      · simp [v]
      · simp [v, Finset.sum_apply, Pi.single_apply]
    rw [a1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩))
      (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hsome p))
  have hf' : (v '' K.ways).Finite := hf.image v
  have h3 := finrank_span_finset_le_card (R := ℝ) hf'.toFinset
  rw [hf'.coe_toFinset, Set.finrank, htop, finrank_top, Module.finrank_pi,
    Fintype.card_option] at h3
  calc Fintype.card Q + 1 ≤ hf'.toFinset.card := h3
    _ = (v '' K.ways).ncard := (Set.ncard_eq_toFinset_card _ hf').symm
    _ ≤ K.ways.ncard := Set.ncard_image_le hf

end HalfATrade
