import ClassicalFPP.SectionTenCompactSwap
import ClassicalFPP.SectionTenProductSquare
import ClassicalFPP.SectionTenTensorSwap

/-! Reordering the given compact groups and Lie summands. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} [R.pairCoordinates.Presentation] {P : CartanPair A g} [P.pairCoordinates.Presentation] {S : CartanPair B h} [S.pairCoordinates.Presentation]

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


open RationalComodule
variable (F : RealFactors R P S)
local notation "K" => ℂ ⊗[ℝ] U
local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "G" => productPairCoordinates P.pairCoordinates S.pairCoordinates



namespace CompactFactors
open CategoryTheory
variable {F} (b : CompactFactors F)

theorem reverse_first (p : (K) →ₐ[ℂ] ℂ) :
    (p.comp b.swap.a.toBialgHom.toAlgHom).comp (productCoordinateInl B A).toAlgHom =
    (p.comp b.a.toBialgHom.toAlgHom).comp (productCoordinateInr A B).toAlgHom := by
  apply AlgHom.ext
  intro x
  change p (b.a (coordinateSwap B A (productCoordinateInl B A x))) =
    p (b.a (productCoordinateInr A B x))
  exact congrArg (fun z ↦ p (b.a z)) (DFunLike.congr_fun (coordinateSwap_left B A) x)

theorem reverse_second (p : (K) →ₐ[ℂ] ℂ) :
    (p.comp b.swap.a.toBialgHom.toAlgHom).comp (productCoordinateInr B A).toAlgHom =
    (p.comp b.a.toBialgHom.toAlgHom).comp (productCoordinateInl A B).toAlgHom := by
  apply AlgHom.ext
  intro x
  change p (b.a (coordinateSwap B A (productCoordinateInr B A x))) =
    p (b.a (productCoordinateInl A B x))
  exact congrArg (fun z ↦ p (b.a z)) (DFunLike.congr_fun (coordinateSwap_right B A) x)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]

def reverseTensor (hU : AlgebraicPointsSeparate (K)) (hJ : AlgebraicPointsSeparate (J))
    (hJ' : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] A)))
    (X : Representations.{0} P.pairCoordinates) (Y : Representations.{0} S.pairCoordinates) :
    b.identify.pull hU (productPairTensor P.pairCoordinates S.pairCoordinates hJ X Y) ≅
    b.swap.identify.pull hU (productPairTensor S.pairCoordinates P.pairCoordinates hJ' Y X) :=
  b.identify.tensorSwap hU hJ X Y b.swap.identify hJ' (fun _ ↦ rfl)
    b.reverse_first b.reverse_second

end CompactFactors
end ClassicalFPP.SectionTen
