import ClassicalFPP.SectionFiveQuaternionicSiegelHighest
import ClassicalFPP.SectionFiveQuaternionicSiegelBottomInput
import ClassicalFPP.LeviHighestWeightComparison

/-! Uniqueness of the compact type on the unitary factor of the quaternionic Siegel Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "φ" => quaternionicSiegelCompactHopfEquiv p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal compactUnitaryFactorCoordinates
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

theorem siegelCompact_unique (α : Weight p) (β : Weight q) (hα : Antitone α)
    (hβ : Antitone β) (i : Fin p ⊕ Fin q)
    (τ δ : CompactType (CompactUnitaryFactorAlgebra p q)) (μ : UnitaryWeight p q)
    (hτ : (compactUnitaryFactorCoordinates p q).HasHighestWeight τ μ)
    (hδ : (compactUnitaryFactorCoordinates p q).HasHighestWeight δ μ) :
    UnitaryMatrixCoordinates.CompactTypesEquivalent τ δ := by
  let C := quaternionicSiegelBottomLayerCartan α β hα hβ i
  let S := quaternionicSiegelLeviType p q τ
  let T := quaternionicSiegelLeviType p q δ
  letI := S.action
  letI := T.action
  obtain ⟨e,he⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight S.simple T.simple _
    (quaternionicSiegelLeviType_highest p q α β hα hβ i C τ μ hτ)
    (quaternionicSiegelLeviType_highest p q α β hα hβ i C δ μ hδ)
  exact ⟨e, ((corestrict_colinear_iff (φ).symm.toBialgHom.toCoalgHom
    (φ).symm.injective τ.action δ.action e.toLinearMap).mp he).symm⟩

end ClassicalFPP.SectionFive
