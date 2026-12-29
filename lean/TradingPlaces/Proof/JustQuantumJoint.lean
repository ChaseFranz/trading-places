import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Just the quantum things: the joints of the proof (part 2)

The proof is done in three parts. This file holds the two sentences at which they meet,
and no proof.

* `OneZero`: what follows for one way on the rim and one rule that is nought there. (Part one.)
* `CoreOfLists`: the claim in the terms of the field, for a closed pointed cone and a list of rules that
  tells all. (Part two takes `OneZero` and proves it.)
* Part three takes `CoreOfLists` and proves `JustTheQuantumThings`, in the words of `JustQuantumWords.lean`.
-/

namespace JustQuantum

open scoped RealInnerProductSpace TensorProduct Kronecker ComplexOrder
open Matrix

/-! ## For the first joint: a space with a scalar product, which plays no other part -/

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Four-linear forms. `J x y e f` stands for `J(x^y)(e,f)`; rules are written as vectors. -/
abbrev Four (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ

/-- A fixed orthonormal basis, used only for writing out `J J = -1`. -/
noncomputable abbrev bas (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] := stdOrthonormalBasis ℝ V

/-- Two cones, each the dual of the other, both with inner points. -/
structure Cones (C C' : Set V) : Prop where
  dual : ∀ y, y ∈ C ↔ ∀ e ∈ C', 0 ≤ ⟪e, y⟫
  dual' : ∀ e, e ∈ C' ↔ ∀ y ∈ C, 0 ≤ ⟪y, e⟫
  fat : ∃ u ∈ C, ∃ r > 0, ∀ y, ‖y - u‖ ≤ r → y ∈ C
  fat' : ∃ u ∈ C', ∃ r > 0, ∀ e, ‖e - u‖ ≤ r → e ∈ C'

/-- An extreme ray. -/
def Ray (C : Set V) (x : V) : Prop :=
  x ∈ C ∧ x ≠ 0 ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ s : ℝ, a + b = s • x → ∃ r : ℝ, a = r • x

/-- **A rule that is shown** by some way `p` on the rim: up to a factor it is the only rule that is nought
at `p`. -/
def Shown (C C' : Set V) (e : V) : Prop :=
  e ∈ C' ∧ e ≠ 0 ∧ ∃ p ∈ C, ⟪e, p⟫ = 0 ∧ ∀ g ∈ C', ⟪g, p⟫ = 0 → ∃ r : ℝ, g = r • e

/-- `J(x^y)(e,f) = c e(y) f(x)` for all `y` and `f`. -/
def Zp (J : Four V) (x e : V) (c : ℝ) : Prop := ∀ y f, J x y e f = c * ⟪e, y⟫ * ⟪f, x⟫

/-- What a step says of `J`: it changes its sign if the two things or the two rules are traded, done twice
it is minus one, and no chance is below nought if the one is met with *any* rule and the other with a rule
of the list `F`. The rules of the list tell all. (`J'` is the transpose of `J`.) -/
structure WithList (C C' F : Set V) (J J' : Four V) : Prop extends Cones C C' where
  tr : ∀ x y e f, J' e f x y = J x y e f
  skew : ∀ x y e f, J y x e f = - J x y e f
  skew' : ∀ x y e f, J x y f e = - J x y e f
  sq : ∀ x y e f, ∑ i, ∑ j, J x y (bas V i) (bas V j) * J (bas V i) (bas V j) e f
        = -2 * (⟪e, x⟫ * ⟪f, y⟫ - ⟪e, y⟫ * ⟪f, x⟫)
  of_rules : F ⊆ C'
  tells_all : Submodule.span ℝ F = ⊤
  bound : ∀ x ∈ C, ∀ y ∈ C, ∀ e ∈ C', ∀ f ∈ F, |J x y e f| ≤ ⟪e, x⟫ * ⟪f, y⟫ + ⟪f, x⟫ * ⟪e, y⟫

/-- **The first joint.** For each extreme ray `x` of the cone and each shown rule `e` that is nought at `x`
there is a number `c` with `J(x^y)(e,f) = c e(y) f(x)` for all `y` and `f`. -/
def OneZero : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C C' F : Set V) (J J' : Four V), WithList C C' F J J' →
    ∀ x e : V, Ray C x → Shown C C' e → ⟪e, x⟫ = 0 → ∃ c : ℝ, Zp J x e c

end Inner

/-! ## For the second joint: any real space of finite dimension -/

section Field

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- What two rules, one for each thing, give for a pair. -/
noncomputable def pairing (e f : W →ₗ[ℝ] ℝ) : W ⊗[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map e f

/-- A proper cone: closed, convex, pointed, with inner points. -/
structure IsProperCone [TopologicalSpace W] (C : Set W) : Prop where
  closed : IsClosed C
  add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C
  pointed : ∀ x ∈ C, -x ∈ C → x = 0
  inner : (interior C).Nonempty

/-- **Half a trade, with a list of rules.** Done twice, `T` is the trade; two that are alike stay as they
are; and after `T` of two that are each on their own the one is still in the cone when the other has been met
with a rule of the list. The rules of the list are not below nought on the cone, and they tell all. -/
structure HalfTradeWithList (C : Set W) (F : Set (W →ₗ[ℝ] ℝ)) (T : W ⊗[ℝ] W →ₗ[ℝ] W ⊗[ℝ] W) :
    Prop where
  rules : ∀ f ∈ F, ∀ z ∈ C, 0 ≤ f z
  tells_all : Submodule.span ℝ F = ⊤
  twice : ∀ w, T (T w) = TensorProduct.comm ℝ W W w
  alike : ∀ z ∈ C, T (z ⊗ₜ z) = z ⊗ₜ z
  still : ∀ x ∈ C, ∀ y ∈ C, ∀ e : W →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ e z) → ∀ f ∈ F,
    0 ≤ pairing e f (T (x ⊗ₜ y))

/-- The matrix that trades the two. -/
def Sw (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ := fun p q => if p.swap = q then 1 else 0

/-- Half of the trade: `(1 - i S)/√2`. -/
noncomputable def Uh (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : Matrix (n × n) (n × n) ℂ) - Complex.I • Sw n)

/-- `y ⊗ y'` as the matrix `Φ y ⊗ Φ y'`. -/
noncomputable def mat {N : ℕ} (Φ : W ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :
    W ⊗[ℝ] W →ₗ[ℝ] Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun y y' => (Φ y : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (Φ y' : Matrix (Fin N) (Fin N) ℂ))
    (fun a b c => by simp [Matrix.add_kronecker])
    (fun r a c => by simp [Matrix.smul_kronecker])
    (fun a b c => by simp [Matrix.kronecker_add])
    (fun r a c => by simp [Matrix.kronecker_smul]))

end Field

/-- **The second joint: the claim in the terms of the field, with a list of rules only.** Let `C` be a proper
cone in a real vector space `W` of finite dimension two or more, `F` a set of rules that tells all, and `T` a
half trade with this list. Then for some `N ≥ 2` there is a linear bijection of `W` onto the Hermitian `N` by
`N` matrices which takes `C` onto the positive semidefinite ones and `T` to conjugation by `(1 - i S)/√2`. -/
def CoreOfLists : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W] (C : Set W) (F : Set (W →ₗ[ℝ] ℝ))
    (T : W ⊗[ℝ] W →ₗ[ℝ] W ⊗[ℝ] W), IsProperCone C → 2 ≤ Module.finrank ℝ W → HalfTradeWithList C F T →
    ∃ N : ℕ, 2 ≤ N ∧ ∃ Φ : W ≃ₗ[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℂ),
      (∀ y, y ∈ C ↔ (Φ y : Matrix (Fin N) (Fin N) ℂ).PosSemidef) ∧
      ∀ w, mat Φ (T w) = Uh (Fin N) * mat Φ w * (Uh (Fin N))ᴴ

end JustQuantum
