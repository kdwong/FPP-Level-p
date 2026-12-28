import ClassicalFPP.CompactBottomLayerFiniteSumPositive
import ClassicalFPP.PairHomTensorRange

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ ℓ hℓ hℓ₁
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB
  (Q.compactOppositeTypeCoefficient hC hB T)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance compactRangeQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance compactRangeSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local instance compactRangeMultiplicityAddGroup :
    AddCommGroup (TauCeti.Comodule.Hom ℂ B (QT) (U)) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The actual Levi multiplicity tensor evaluates onto the full compact
isotypic image determined by the compact Hom space. -/
theorem compactBottomLayerLeviTensorEvaluation_range :
    LinearMap.range (Q.compactBottomLayerLeviTensorEvaluation D hD hDfin
      S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T) =
      LinearMap.range (homTensorEvaluation T ((BK).obj (UM))) := by
  change LinearMap.range (homTensorEvaluationAfter T ((BK).obj (UM))
    ((Phi).inv.hom)) = _
  exact range_homTensorEvaluationAfter T ((BK).obj (UM)) ((Phi).inv.hom)
    (fun f ↦ ⟨(Phi).hom f, by simpa using Iso.hom_inv_id_apply (Phi) f⟩)

end ClassicalFPP.ProperThetaStableParabolic
