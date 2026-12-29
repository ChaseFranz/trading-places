import TradingPlaces.Proof.FourDemandsSeveralOwnStep
import TradingPlaces.Proof.ThreeDemandsJustRows

/-!
# Three demands: what comes about makes up all matrices (part 5)

*The sentence as it stood then:* **Any two things can trade places in two equal steps, whatever else there is.**

What is proved here, in plain words:

* `real_span_of_hermitian`: if some Hermitian matrices make up all matrices by sums and multiples,
  then they make up all Hermitian matrices by sums and real multiples.
* `single_ways_enough`: if what can come about for one thing comes as near as one likes to each way
  of one quantum thing, then the density matrices of what can come about for one thing make up all
  matrices.
* `four_ways_enough`: and then four things side by side, each on its own in a way that can come
  about, make up all matrices for four things.
-/

namespace HalfATrade

open Matrix Levels AnyNumber Several
open scoped ComplexOrder

namespace Three

section Hermitian

variable {m : Type*} [Fintype m]

omit [Fintype m] in
/-- **Real multiples are enough for Hermitian matrices.** Conditions: all matrices in `P` are
Hermitian, and by sums and multiples they make up all matrices. -/
theorem real_span_of_hermitian {P : Set (Matrix m m ℂ)} (hP : ∀ R ∈ P, R.IsHermitian)
    (h : Submodule.span ℂ P = ⊤) {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    X ∈ Submodule.span ℝ P := by
  have key : ∀ Y ∈ Submodule.span ℂ P, Y + Yᴴ ∈ Submodule.span ℝ P ∧
      Complex.I • (Y - Yᴴ) ∈ Submodule.span ℝ P := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem R hR =>
      rw [(hP R hR).eq, sub_self, smul_zero]
      exact ⟨Submodule.add_mem _ (Submodule.subset_span hR) (Submodule.subset_span hR),
        Submodule.zero_mem _⟩
    | zero => simp
    | add Y Z _ _ hY hZ =>
      have a1 : Y + Z + (Y + Z)ᴴ = (Y + Yᴴ) + (Z + Zᴴ) := by
        rw [Matrix.conjTranspose_add]
        abel
      have a2 : Complex.I • (Y + Z - (Y + Z)ᴴ) =
          Complex.I • (Y - Yᴴ) + Complex.I • (Z - Zᴴ) := by
        rw [Matrix.conjTranspose_add, ← smul_add]
        congr 1
        abel
      rw [a1, a2]
      exact ⟨Submodule.add_mem _ hY.1 hZ.1, Submodule.add_mem _ hY.2 hZ.2⟩
    | smul c Y _ hY =>
      have a1 : c • Y + (c • Y)ᴴ = c.re • (Y + Yᴴ) + c.im • (Complex.I • (Y - Yᴴ)) := by
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
          Matrix.sub_apply, smul_eq_mul, star_mul', Complex.real_smul]
        have h1 := Complex.re_add_im c
        have h2 : star c = (c.re : ℂ) - c.im * Complex.I := by
          apply Complex.ext <;> simp
        rw [h2]
        nth_rewrite 1 [← h1]
        ring
      have a2 : Complex.I • (c • Y - (c • Y)ᴴ) =
          c.re • (Complex.I • (Y - Yᴴ)) + (-c.im) • (Y + Yᴴ) := by
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
          Matrix.sub_apply, smul_eq_mul, star_mul', Complex.real_smul]
        have h1 := Complex.re_add_im c
        have h2 : star c = (c.re : ℂ) - c.im * Complex.I := by
          apply Complex.ext <;> simp
        rw [h2]
        nth_rewrite 1 [← h1]
        push_cast
        linear_combination (c.im * (Y p q + star (Y q p))) * Complex.I_mul_I
      rw [a1, a2]
      exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hY.1) (Submodule.smul_mem _ _ hY.2),
        Submodule.add_mem _ (Submodule.smul_mem _ _ hY.2) (Submodule.smul_mem _ _ hY.1)⟩
  have h1 := (key X (h ▸ Submodule.mem_top)).1
  rw [hX.eq] at h1
  have h2 : X = (1 / 2 : ℝ) • (X + X) := by
    rw [← two_smul ℝ X, smul_smul]
    norm_num
  rw [h2]
  exact Submodule.smul_mem _ _ h1

end Hermitian

section Ways

variable {Q : Type*} [Nonempty Q] [Finite Q] {N : ℕ} {E : Q → Matrix (Fin N) (Fin N) ℂ}
  {W : Beginning Q}

/-- The density matrices whose chances can come about for one thing. -/
def singleOnes (W : Beginning Q) (E : Q → Matrix (Fin N) (Fin N) ℂ) :
    Set (Matrix (Fin N) (Fin N) ℂ) :=
  {r | Density r ∧ CanComeAbout W 1 (rowOfOne (chances E r))}

/-- **What can come about for one thing makes up all matrices.** Conditions: a finite list of
questions, one at least, that tells all, for one level at least; and what can come about for one
thing comes as near as one likes to each way of one quantum thing, and to no other. -/
theorem single_ways_enough (hE : TellsAll E) (hN : 1 ≤ N)
    (hc : closure {w | CanComeAbout W 1 w} = quantumRows E 1) :
    Submodule.span ℂ (singleOnes W E) = ⊤ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := Fintype.ofFinite Q
  -- each list that ways that come about make up is told by a matrix that theirs make up
  have key : ∀ v ∈ Submodule.span ℝ {w | CanComeAbout W 1 w}, ∃ a ∈ Submodule.span ℝ
      (singleOnes W E), a.IsHermitian ∧ rowOfOne (chances E a) = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨r, hr, h1⟩ := byItself_quantum (hc.subset (subset_closure hw))
      have h2 : rowOfOne (chances E r) = w := by
        rw [h1]
        exact rowOfOne_back w
      refine ⟨r, Submodule.subset_span ⟨hr, ?_⟩, hr.not_below.isHermitian, h2⟩
      rw [h2]
      exact hw
    | zero =>
      refine ⟨0, Submodule.zero_mem _, Matrix.isHermitian_zero, ?_⟩
      funext x a
      simp [rowOfOne, chances]
    | add v v' _ _ h h' =>
      obtain ⟨a, ha, ha', rfl⟩ := h
      obtain ⟨b, hb, hb', rfl⟩ := h'
      refine ⟨a + b, Submodule.add_mem _ ha hb, ha'.add hb', ?_⟩
      funext x c
      simp only [rowOfOne, chances, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Pi.add_apply]
    | smul c v _ h =>
      obtain ⟨a, ha, ha', rfl⟩ := h
      refine ⟨c • a, Submodule.smul_mem _ _ ha, ha'.smul (IsSelfAdjoint.all c), ?_⟩
      funext x b
      simp only [rowOfOne, chances, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
        Pi.smul_apply]
  rw [eq_top_iff, ← span_density (m := Fin N)]
  refine Submodule.span_le.mpr fun r hr => ?_
  have hr : Density r := hr
  have h1 : rowOfOne (chances E r) ∈ closure {w | CanComeAbout W 1 w} := by
    rw [hc, ← table_ofOne]
    exact ⟨_, ofOne_density.mpr hr, rfl⟩
  have h2 : closure {w | CanComeAbout W 1 w} ⊆
      (Submodule.span ℝ {w | CanComeAbout W 1 w} : Set (Row Q 1)) :=
    closure_minimal Submodule.subset_span (Submodule.isClosed_of_finiteDimensional _)
  obtain ⟨a, ha, ha', h3⟩ := key _ (h2 h1)
  have h4 : a = r := chances_tell hE ha' hr.not_below.isHermitian (rowOfOne_injective h3)
  rw [← h4]
  exact Submodule.span_subset_span ℝ ℂ _ ha


omit [Nonempty Q] [Finite Q] in
/-- **Four ways side by side make up all matrices for four things,** if the single ways that come
about make up all matrices for one thing. -/
theorem four_ways_enough (h : Submodule.span ℂ (singleOnes W E) = ⊤) :
    Submodule.span ℂ {R : Mat N 4 | ∃ r : Fin 4 → Matrix (Fin N) (Fin N) ℂ,
      (∀ i, r i ∈ singleOnes W E) ∧ R = product r} = ⊤ :=
  products_make_all h fun r hr => ⟨r, hr, rfl⟩

end Ways

end Three

end HalfATrade
