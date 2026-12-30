import SharedGK.Modules.Basic
import AlgebraicFPP.RealSeriesEvaluation
import AlgebraicFPP.PlaneCoefficientBasis

/-! Ordinary induction from a direct sum of plane weight lines. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open ABPTV CategoryTheory Langlands.HarishChandra ClassicalFPP.SectionFour
open ClassicalFPP.OrdinaryInduction
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [R : P.pairCoordinates.Presentation]

/-- A subquotient of normalized ordinary induction from plane representations
with lowest degrees ℓ. The orientation of a weight is recorded by a sign
vector of product one. The index in each plane counts applications of its
raising operator. -/
def IsPlaneSubquotient (M : Matrices D (m+1) false) (ℓ : Fin (m+1) → ℕ)
    (X : GK.{0} R.pair) : Prop :=
  ∃ (B l : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : LieRing l) (_ : LieAlgebra ℂ l)
    (L : GKCoordinates B l) (_ : L.Presentation) (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (e : Module.Basis (Signs (m+1) × (Fin (m+1) → ℕ)) ℂ Z.V)
    (hle : ∀ H : D.h, H.val.val ∈ N.parabolicData.parabolic),
    N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ ∧
    (∀ (H : D.h) s b, (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
      ⟨H.val.val,hle H⟩ (e (s,b)) =
        (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * b i)) • e (s,b)) ∧
    X.IsSubquotient ((N.parameterFunctor χ P.preservesBracket).obj Z)

/-- Evaluation on the compact Cartan follows from the inducing weights. -/
theorem IsPlaneSubquotient.evaluation
    {M : Matrices D (m+1) false} {ℓ : Fin (m+1) → ℕ} {X : GK.{0} R.pair}
    (hs : M.IsPlaneSubquotient (R := R) ℓ X)
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (τ : CompactType A₀)
    (hτ : τ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := R) X)) :
    let T := P.compactTypePairLift hA τ
    ∃ f : T.V →ₗ[ℂ] Signs (m+1) → (Fin (m+1) → ℕ) → ℂ, f ≠ 0 ∧
      ∀ (H : D.h) v s b, f (T.action H.val v) s b =
        (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * b i)) * f v s b := by
  obtain ⟨B,l,cB,dB,cl,dl,L,rL,N,χ,Z,e,hle,hspan,hact,hsub⟩ := hs
  let ρ : D.h → Module.End ℂ Z.V := fun H ↦
    (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action ⟨H.val.val,hle H⟩
  obtain ⟨Φ,hΦ,hrot⟩ := joint_coordinate_maps e ρ
    (fun H s b ↦ ∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * b i)) hact
  exact plane_evaluation_of_series (R := R) N P.preservesBracket χ Z M ha hA hspan hle
    ℓ Φ hΦ hrot X hsub τ hτ

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
