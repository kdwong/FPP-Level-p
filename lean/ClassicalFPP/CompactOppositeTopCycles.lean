import ClassicalFPP.CompactOppositeTopHomology
import ClassicalFPP.CompactTopHomologyCycles

set_option maxHeartbeats 300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

variable (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))
  [DecidableEq κ] (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "N" => Q.compactOppositeNilradical
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "ρN" => Y.action.toLinearMap.comp
  (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))
local notation "IY" => Q.compactOppositeNilradicalInvariants hC hB Y
local notation "cIY" => Q.compactOppositeNilradicalInvariantCoaction hC hB Y
local notation "K" => Q.compactOppositeNilradicalChainComplex hC hB Y

local instance oppositeTopCyclesExteriorAddCommGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains (N) E n) := TensorProduct.addCommGroup

/-- Every complete original nilradical top cycle has exactly the coefficient
representative prescribed by the actual inverse top-homology isomorphism. -/
theorem compactOppositeTopHomologyIso_inv_cycle :
    letI : TauCeti.Comodule ℂ B (Chains (N) (IY) Q.degree) :=
      rationalChainComodule (cN) (cIY) Q.degree
    ∀ ξ : (K).cycles Q.degree,
      ∃ q : Chains (N) (IY) Q.degree,
        (Q.compactOppositeTopHomologyIso hC hB Y S hS j₀ hj₀).inv
            ((K).homologyπ Q.degree ξ) = (CompactHecke.coinvariantRelations B _).mkQ q ∧
          (K).iCycles Q.degree ξ = compactAbsoluteChainProjection (cN) Y.coaction Q.degree
            (invariantChainInclusion (ρN) Q.degree q) := by
  unfold compactOppositeTopHomologyIso
  apply compactTopHomologyIso_inv_cycle


end ClassicalFPP.ProperThetaStableParabolic
