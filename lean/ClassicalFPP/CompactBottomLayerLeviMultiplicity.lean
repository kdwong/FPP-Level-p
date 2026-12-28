import ClassicalFPP.CompactOppositeCoinvariantDual
import ClassicalFPP.RationalCoinvariantTensorHom
import ClassicalFPP.RationalTensorMaps
import ClassicalFPP.RationalCoinvariantEquiv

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
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "N" => Q.compactOppositeNilradical
private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) := Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB
local notation "U" => Q.compactOppositeTypeCoefficient hC hB T
local notation "Udual" => Q.compactOppositeTypeDualCoefficient hC hB T
local notation "UQ" => Q.CompactOppositeNilradicalCoinvariants hC hB (U)
local notation "cQ" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (U)

local instance bottomLeviTypeCoinvariantAddCommGroup : AddCommGroup (UQ) :=
  Submodule.Quotient.addCommGroup _

local instance bottomLeviRestrictedTypeFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

variable (Z : Representations.{u} Q.leviPair)
local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z

/-- The actual compact determinant line tensored with the normalized Levi coefficient. -/
abbrev CompactOppositeDeterminantLeviSpace : Type u := (⋀[ℂ]^Q.degree (N)) ⊗[ℂ] (VZ).V

local instance bottomLeviDeterminantCoefficientAddCommGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup

/-- The rational compact Levi action on the actual determinant tensor coefficient. -/
abbrev compactOppositeDeterminantLeviCoaction :
    TauCeti.Comodule ℂ B (Q.CompactOppositeDeterminantLeviSpace hC hB Z) :=
  letI := exteriorPowerComodule (cN) Q.degree
  letI := (VZ).coaction
  tensor ℂ B (⋀[ℂ]^Q.degree (N)) (VZ).V

/-- The normalized Levi coefficient tensored with the ordinary dual of actual nilradical coinvariants. -/
abbrev compactOppositeLeviCoinvariantDualCoaction :
    TauCeti.Comodule ℂ B ((VZ).V ⊗[ℂ] Module.Dual ℂ (UQ)) :=
  letI := (VZ).coaction
  letI := finiteDual (cQ) hB
  tensor ℂ B (VZ).V (Module.Dual ℂ (UQ))

/-- Compact coinvariants of the determinant tensor, normalized Levi coefficient,
and the ordinary dual of nilradical coinvariants of the prescribed compact type. -/
abbrev CompactOppositeTopDualCoinvariants : Type u :=
  letI := rationalChainComodule (cN) (Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z) Q.degree
  CompactHecke.RationalCoinvariants (C := B)
    (V := Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (UQ)) Q.degree)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual contragredient duality extends through the normalized determinant tensor and compact coinvariants. -/
def compactOppositeTopTypeDualEquiv :
    Q.CompactOppositeTopDualCoinvariants hC hB T Z ≃ₗ[ℂ]
      Q.compactOppositeFactoredTopInvariantCoinvariants hC hB (Udual) Z := by
  let d₁ := Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z
  let d₂ := Q.compactOppositeTensorInvariantCoaction hC hB (Udual) Z
  letI := (VZ).coaction
  letI := finiteDual (cQ) hB
  letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (Udual)
  letI := d₁
  letI := d₂
  letI := rationalChainComodule (cN) d₁ Q.degree
  letI := rationalChainComodule (cN) d₂ Q.degree
  let a := Hom.tensorMap (Hom.id ℂ B (VZ).V) (Q.compactOppositeTypeCoinvariantDualHom hC hB T)
  let f := exteriorCoefficientHom (cN) d₁ d₂ a Q.degree
  let e := ((Q.compactOppositeTypeCoinvariantDualEquiv hC hB T).lTensor (VZ).V).lTensor
    (⋀[ℂ]^Q.degree (N))
  have hf : f.toLinearMap = e.toLinearMap := rfl
  exact CompactHecke.coinvariantEquivOfHomEquiv f e hf

variable [DecidableEq κ] (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant tensor coinvariants are the rational compact Levi intertwiners
from the actual nilradical coinvariant quotient of the prescribed compact type. -/
def compactOppositeTopDualHomEquiv :
    letI := cQ
    letI := Q.compactOppositeDeterminantLeviCoaction hC hB Z
    Q.CompactOppositeTopDualCoinvariants hC hB T Z ≃ₗ[ℂ]
      Hom ℂ B (UQ) (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := by
  letI := cQ
  letI := finiteDual (cQ) hB
  letI := (VZ).coaction
  letI := exteriorPowerComodule (cN) Q.degree
  letI := Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z
  letI := Q.compactOppositeDeterminantLeviCoaction hC hB Z
  letI := rationalChainComodule (cN) (Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z) Q.degree
  letI := tensor ℂ B (Q.CompactOppositeDeterminantLeviSpace hC hB Z) (Module.Dual ℂ (UQ))
  let f := tensorAssocInv (B := B) (X := ⋀[ℂ]^Q.degree (N)) (Y := (VZ).V) (Z := Module.Dual ℂ (UQ))
  let e := (TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) (VZ).V (Module.Dual ℂ (UQ))).symm
  have hf : f.toLinearMap = e.toLinearMap := rfl
  exact (CompactHecke.coinvariantEquivOfHomEquiv f e hf).trans
      (rightDualCoinvariantHomEquiv (W := UQ) («U» := Q.CompactOppositeDeterminantLeviSpace hC hB Z)
        (cQ) (Q.compactOppositeDeterminantLeviCoaction hC hB Z) hB S hS j₀ hj₀)

variable [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "eM" => PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "eO" => PairHecke.enoughProjectives S hS hSfin (Q.compactOppositeParabolicPair_preservesBracket hC hB)
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)

local instance bottomLeviRationalHomAddCommGroup {X Y : Type*}
    [AddCommMonoid X] [Module ℂ X] [TauCeti.Comodule ℂ B X]
    [AddCommMonoid Y] [Module ℂ Y] [TauCeti.Comodule ℂ B Y] :
    AddCommGroup (Hom ℂ B X Y) := Module.addCommMonoidToAddCommGroup ℂ

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual bottom-layer multiplicity in the induction degree is the compact Levi
Hom space from nilradical coinvariants to the determinant-twisted normalized inducing coefficient. -/
def compactBottomLayer_compactHomIsoLeviHom :
    letI := eM; letI := eO
    letI := cQ
    letI := Q.compactOppositeDeterminantLeviCoaction hC hB Z
    ModuleCat.of ℂ (T ⟶ ((DB) Q.degree).obj (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≅
      ModuleCat.of ℂ (Hom ℂ B (UQ) (Q.CompactOppositeDeterminantLeviSpace hC hB Z)) := by
  letI := eM
  letI := eO
  letI := cQ
  letI := Q.compactOppositeDeterminantLeviCoaction hC hB Z
  exact Q.compactBottomLayer_compactHomIsoFactoredInvariants hC hB S hS j₀ hj₀
      D hD hDfin hSfin i₀ h₀ T l hl h₁ Z ≪≫
    (Q.compactOppositeTopTypeDualEquiv hC hB T Z).symm.toModuleIso ≪≫
      (Q.compactOppositeTopDualHomEquiv hC hB T Z S hS j₀ hj₀).toModuleIso

end ClassicalFPP.ProperThetaStableParabolic
