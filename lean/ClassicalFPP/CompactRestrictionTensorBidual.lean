import ClassicalFPP.PairFiniteDualRestriction

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.GKModule
universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates C g} {Q : PairCoordinates B g}
  (r : PairCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : GKModule.{u} P) [FiniteDimensional ℂ T.V] (W : ModuleCat.{u} ℂ)

local instance restrictionTensorBidualFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "Tᵛ" => finiteDualModule hC T
local notation "T₀ᵛ" => finiteDualModule hB (restrictCompact r T)
local notation "G₀" => tensorRight (T₀ᵛ) hB

/-- For trivial left coefficients, the two ordinary restriction identifications agree. -/
theorem restrictCompactTrivialTensorDual :
    (restrictCompactTensorDualIso r hC hB T).hom.app (trivialCoefficients P W) ≫
        (G₀).map ((restrictCompactTrivialNatIso r hB).hom.app W) =
      (restrictCompactTrivialTensorIso r hB hC (Tᵛ)).hom.app W ≫
        tensorRightFactorMap hB (trivialCoefficients Q W)
          (restrictCompactFiniteDualIso r hC hB T).hom := by
  apply hom_ext
  apply TensorProduct.ext'
  intro w φ
  rfl

local instance restrictionTensorBidualDualFinite :
    FiniteDimensional ℂ (restrictCompact r (Tᵛ)).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))

/-- The ordinary restriction square respects evaluation into the bidual, including trivial coefficients. -/
theorem restrictCompactTrivialTensorBidual :
    (restrictCompactFunctor r).map
        (tensorRightFactorMap hC (trivialCoefficients P W) (finiteDualModuleBidualIso hC T).hom) ≫
        (restrictCompactTensorDualIso r hC hB (Tᵛ)).hom.app (trivialCoefficients P W) ≫
        (tensorRight (finiteDualModule hB (restrictCompact r (Tᵛ))) hB).map
          ((restrictCompactTrivialNatIso r hB).hom.app W) =
      (restrictCompactTrivialTensorIso r hB hC T).hom.app W ≫
        tensorRightFactorMap hB (trivialCoefficients Q W)
          (finiteDualModuleBidualIso hB (restrictCompact r T)).hom ≫
        tensorRightFactorMap hB (trivialCoefficients Q W)
          (finiteDualModuleMap hB (restrictCompactFiniteDualIso r hC hB T).hom) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro w t
  rfl

end ClassicalFPP.GKModule
