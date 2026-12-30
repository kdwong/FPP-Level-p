import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFiveQuaternionicSiegelCompactComparison
import ClassicalFPP.SectionFiveQuaternionicBottomInput
import ClassicalFPP.CompactLeviCartanTangent
import ClassicalFPP.BottomLayerCartanComparison

/-! The original lowest-type correspondence for the full quaternionic Siegel parabolic. -/

noncomputable section
open Langlands.HarishChandra

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
private local instance siegelBottomInputOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "E" => originalQuaternionicCartanEquiv p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "hK" => quaternionicCompactProductAlgebraicPointsSeparate p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : Module.Flat ℂ B := by
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  exact Module.Flat.of_free
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "C₀" => quaternionicContentBottomLayerCartan α β hα hβ i₀

private def siegelCartanTangent :=
  ((Q).exists_compactCartanTangent hK (T).incl.toLinearMap
    (fun Z ↦ (Q).cartan_le_levi ((E) Z).property)).choose

private theorem siegelCartanTangent_eq (Z : T) :
    ((Q).leviPair.inclusion (siegelCartanTangent α β hα hβ i₀ Z) : G) =
      ((Z.val : (P).k) : G) :=
  LinearMap.congr_fun
    ((Q).exists_compactCartanTangent hK (T).incl.toLinearMap
      (fun Z ↦ (Q).cartan_le_levi ((E) Z).property)).choose_spec Z

/-- The actual Siegel parabolic has the same compatible full Cartan and compact weight form. -/
def quaternionicSiegelBottomLayerCartan : BottomLayerCartan D Q where
  ambientPoints := (C₀).ambientPoints
  leviPoints := quaternionicSiegelCompactCoordinate_points p q
  ambientConnected := (C₀).ambientConnected
  leviConnected := quaternionicSiegelCompactCoordinate_connected p q
  realAdjoint := (C₀).realAdjoint
  includeCompact := (C₀).includeCompact
  include_eq := (C₀).include_eq
  projectCompact := (C₀).projectCompact
  project_eq := (C₀).project_eq
  tangent := siegelCartanTangent α β hα hβ i₀
  tangent_eq := siegelCartanTangent_eq α β hα hβ i₀
  compactGrading := (E).symm (quaternionicSiegelGrading p q)
  grading_eq := (E).apply_symm_apply (quaternionicSiegelGrading p q)
  positiveElement := (C₀).positiveElement
  regular := (C₀).regular
  positive_full := (C₀).positive_full
  positive_compact := (C₀).positive_compact
  form := (C₀).form
  form_agrees := (C₀).form_agrees

/-- The already proved lambda-a projection is unchanged by the Siegel coarsening. -/
theorem quaternionicSiegelBottomCartan_isLambdaA :
    (quaternionicSiegelBottomLayerCartan α β hα hβ i₀).IsLambdaA
    (originalQuaternionicRowWeight p q α β) (originalQuaternionicContentWeight p q α β) := by
  simpa only [BottomLayerCartan.Weight, BottomLayerCartan.IsLambdaA,
    BottomLayerCartan.IsProjection, BottomLayerCartan.Dominant, BottomLayerCartan.IsRealWeight,
    BottomLayerCartan.rho, BottomLayerCartan.root, quaternionicSiegelBottomLayerCartan,
    quaternionicContentBottomLayerCartan, quaternionicSiegelProperParabolic,
    quaternionicContentProperParabolic]
    using quaternionicContentBottomCartan_isLambdaA α β hα hβ i₀

theorem quaternionicSiegelBottomCartan_contains :
    (quaternionicSiegelBottomLayerCartan α β hα hβ i₀).ContainsLambdaAParabolic
      (originalQuaternionicContentWeight p q α β) := by
  intro γ hγ
  exact quaternionicPositiveParameter_nonnegative_implies_siegel p q
    (quaternionicContentCoordinates α β) (quaternionicContentCoordinates_pos hα hβ) γ
    (quaternionicContentBottomCartan_contains α β hα hβ i₀ γ hγ)

/-- The original lowest type supplies the actual lowest-type datum for the full unitary Siegel Levi. -/
def quaternionicSiegelBottomLayerInput

    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair) (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
    (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction δ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight p q α β)) :
    ABPTV.BottomLayerInput (quaternionicSiegelBottomLayerCartan α β hα hβ i₀) X where
  lowestType := δ
  weight := originalQuaternionicRowWeight p q α β
  lambdaA := originalQuaternionicContentWeight p q α β
  irreducible := hX
  lowest := hlow
  highest := hδ
  dominant := ((quaternionicContentBottomLayerCartan α β hα hβ i₀).compactDominant_iff
    (quaternionicSiegelBottomLayerCartan α β hα hβ i₀) _).mp
      (quaternionicContentBottomCartan_compactDominant α β hα hβ i₀ δ hδ)
  projection := quaternionicSiegelBottomCartan_isLambdaA α β hα hβ i₀
  contains := quaternionicSiegelBottomCartan_contains α β hα hβ i₀

end ClassicalFPP.SectionFive
