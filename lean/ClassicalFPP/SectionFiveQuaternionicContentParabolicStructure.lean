import ClassicalFPP.SectionFiveQuaternionicContentGradedPairs
import ClassicalFPP.SectionFiveQuaternionicCompatiblePositiveCartan
import ClassicalFPP.SectionFiveQuaternionicContentProjection
import ClassicalFPP.SectionFiveQuaternionicGradingReal
import ClassicalFPP.SectionFiveQuaternionicGradedParabolic

/-! The proper theta-stable parabolic determined by the quaternionic contents. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance (α : Weight p) (β : Weight q) :
    CommRing (quaternionicContentCompactLeviCoordinateAlgebra α β) := inferInstance
private local instance (α : Weight p) (β : Weight q) :
    HopfAlgebra ℂ (quaternionicContentCompactLeviCoordinateAlgebra α β) := inferInstance

private local instance : IsKilling ℝ g₀ :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification

/-- The original quaternionic content parabolic with its actual compact
content centralizer and restricted rational adjoint actions. -/
def quaternionicContentProperParabolic
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i : Fin p ⊕ Fin q) :
    ProperThetaStableParabolic (P)
      (quaternionicContentCompactLeviCoordinateAlgebra α β) where
  C := quaternionicContentCompatiblePositiveCartan α β hα hβ
  grading := quaternionicFullCartanParameter ε hε (quaternionicContentCoordinates α β)
  imaginary_compact := quaternionicContentGrading_imaginary_compact α β
  grading_real γ := quaternionicContentFullCartan_root_grading_real α β γ
  adapted γ hγ := quaternionicContentCompatiblePositiveCartan_adapted
    α β hα hβ γ hγ
  q := quaternionicContentParabolic α β
  l := quaternionicContentLevi α β
  parabolic_space := quaternionicContentParabolic_root_space α β
  levi_space := quaternionicContentLevi_root_space α β
  proper := quaternionicContentParabolic_proper hα hβ i
  theta_stable := quaternionicContentParabolic_theta α β
  cartan_le_levi := quaternionicFullCartan_le_contentLevi α β
  levi_le_parabolic := quaternionicContentLevi_le_parabolic α β
  projection := quaternionicContentLeviProjection α β
  projection_levis := quaternionicContentLeviProjection_left α β
  projection_kernel := quaternionicContentLeviProjection_kernel_fullRoot α β
  restriction := (quaternionicContentCompactLeviRestriction α β).hom
  restriction_surjective := quaternionicContentCompactLeviRestriction_surjective α β
  restriction_kernel := quaternionicContentCompactLeviRestriction_kernel α β
  compactInclusion := coordinateTangentMap (quaternionicContentCompactLeviRestriction α β).hom
  compact_differential D :=
    coordinateTangentMap_functional (quaternionicContentCompactLeviRestriction α β).hom D
  ambientPair := quaternionicContentCompactLeviAmbientPair α β
  parabolicPair := quaternionicContentGradedParabolicPair α β
  leviPair := quaternionicContentGradedLeviPair α β
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := quaternionicContentGradedParabolicPair_inclusion α β
  levi_inclusion := quaternionicContentGradedLeviPair_inclusion α β
  parabolic_adjoint := quaternionicContentGradedParabolicPair_adjoint α β
  levi_adjoint := quaternionicContentGradedLeviPair_adjoint α β
  radicalCoaction := quaternionicContentFullRadicalCoaction α β
  radical_adjoint := quaternionicContentFullRadicalCoaction_adjoint α β
  radicalAction := quaternionicContentFullRadicalAction α β
  radical_lie := quaternionicContentFullRadicalAction_lie α β

theorem exists_quaternionicContentProperParabolic
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i : Fin p ⊕ Fin q) :
    ∃ Q : ProperThetaStableParabolic (P)
        (quaternionicContentCompactLeviCoordinateAlgebra α β),
      Q.C = quaternionicContentCompatiblePositiveCartan α β hα hβ ∧
      (Q.grading : ℂ ⊗[ℝ] g₀) = quaternionicContentGrading α β ∧
      Q.q = quaternionicContentParabolic α β ∧
      Q.l = quaternionicContentLevi α β :=
  ⟨quaternionicContentProperParabolic α β hα hβ i, rfl, rfl, rfl, rfl⟩

end ClassicalFPP.SectionFive
