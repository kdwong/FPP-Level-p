import AlgebraicFPP.Symplectic.QuaternionicParabolicDetection
import AlgebraicFPP.Symplectic.DetectionStatement
import ClassicalFPP.SectionFiveQuaternionicOriginalDetection
import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import AlgebraicFPP.Symplectic.ParameterFamilyDetection
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction

/-! The original detecting neighbour for every nonzero compact standard-module map. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

namespace ClassicalFPP.SectionFive
section
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  quaternionicResidualOrdinarySymmetricCoefficient

abbrev quaternionicStandardDetectionFamily :=
  @quaternionicDetectionOnParabolic s m d (Weight s) (Fin s → ℝ)
    (quaternionicResidualOrdinaryStandardParameters s m)
    (quaternionicResidualOrdinaryStandardParameters_value s m)
    (quaternionicResidualOrdinarySymmetricCoefficient s m)

end

variable (n m : ℕ)
local notation "s" => n + 1
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "g₀" => quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling _
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))

/-- Fixed-fibre Frobenius reciprocity transfers the constructed detecting
neighbour to every actual nonzero compact map into the original normalized
standard module. Evaluation is the prescribed induction evaluation. -/
abbrev quaternionicResidualOrdinaryStandardMap_exists_detecting_neighbor
    (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1) :=
  quaternionicStandardDetectionFamily s m δ.action μ
    (QuaternionicOriginalMovingDetected n m δ μ I)
    (quaternionicResidualOrdinaryHom_exists_detecting_neighbor n m δ μ hμ hδ I hI hdeg)

end ClassicalFPP.SectionFive
