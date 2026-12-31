import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallHeights
import AlgebraicFPP.PlaneLeviCoordinates

/-! The defining representation identifies the ambient Lie algebra with the orthogonal algebra. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace OrthogonalPlanes
open PairedLines Wall
variable {F : SplitMatrices P r J} {R : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
  (W : OrthogonalPlanes F R Θ)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

def toSkew : (G) →ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra Θ where
  toLinearMap := F.L.toLinearMap.codRestrict (skewAdjointMatricesLieSubalgebra Θ).toSubmodule
    (fun X ↦ (W.range _).mp ⟨X,rfl⟩)
  map_lie' := by intro X Y; exact Subtype.ext (F.L.map_lie X Y)

def skewEquiv : (G) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra Θ := by
  apply LieEquiv.ofBijective W.toSkew
  refine ⟨fun X Y h ↦ F.faithful (congrArg Subtype.val h),?_⟩
  intro X
  obtain ⟨Y,hY⟩ := (W.range X.val).mpr X.property
  exact ⟨Y,Subtype.ext hY⟩

theorem skew_apply (x : G) : (W.skewEquiv x).val = F.L x := rfl

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
theorem centralizer_range (z : Fin r → ℝ) (X : G) :
    (∃ Y, (SRV.elementCentralizer (F.H z)).incl Y = X) ↔ ⁅F.H z,X⁆ = 0 := by
  constructor
  · rintro ⟨Y,rfl⟩
    exact Y.property
  exact fun h ↦ ⟨⟨_,h⟩,rfl⟩

#print axioms skew_apply
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
