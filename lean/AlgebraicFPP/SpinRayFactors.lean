import AlgebraicFPP.SpinAngularComparison
import AlgebraicFPP.RestrictLongIntertwiners

/-! The angular weights determine the variable factors in the normalized long operator. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {n c : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (τ : CompactType A)

inductive ProjectedLineFactor (U : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (τ : CompactType A) (d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) (v : ℝ)
    (D : LocalOperator) : ℝ → Prop
  | mixed {i j : Fin c} (hi : i ∈ I) (hj : j ∉ I)
      (hc : ExchangeCircle U τ D) {u : ℝ} (hu : u = move I x v i - move I x v j ∨
        u = move I x v i + move I x v j) : ProjectedLineFactor U τ d x I v D u
  | sum {i j : Fin c} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
      (hc : ExchangeCircle U τ D) : ProjectedLineFactor U τ d x I v D (move I x v i + move I x v j)
  | short {i : Fin c} (hi : i ∈ I) (hd : 0 < d)
      (hc : ShortCircle U τ D) :
      ProjectedLineFactor U τ d x I v D (move I x v i)

theorem projected_to_line (h : HasLineWeights D τ) (he : HasEndWeights D τ)
    {d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
    (v : ℝ) (E : LocalOperator) (u : ℝ) (hF : ProjectedLineFactor D τ d x I v E u) :
    LineFactor d x I v E u := by
  cases hF with
  | mixed hi hj r hu => exact .mixed hi hj (exchangeCircle_comparison D τ E h r) hu
  | sum hi hj hij r => exact .sum hi hj hij (exchangeCircle_comparison D τ E h r)
  | short hi hd r =>
    apply LineFactor.short hi hd
    rcases shortCircle_comparison D τ E he r with h₀ | h₀
    · exact Or.inl h₀
    exact Or.inr (Or.inr h₀)

end ClassicalFPP.SectionSeven.Axes
