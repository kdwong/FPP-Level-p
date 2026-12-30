import ClassicalFPP.SectionFiveQuaternionicMovingTraceProjection
import ClassicalFPP.SectionFiveQuaternionicMovingTraceComparison
import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalization

/-! The original moving functional on the actual normalized induction datum. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 75000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable {s : ℕ} (m : ℕ) (I : Finset (Fin s))
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "R" => quaternionicResidualOrdinaryRelativeData s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem normalized_relative : (N).parabolicData = R := rfl

private theorem relative_trace_projection (X : (R).parabolic) :
    quaternionicMovingBlockTrace m I ((R).projection X).val =
      quaternionicMovingBlockTrace m I X.val :=
  (quaternionicMovingBlockTrace_original m I ((R).projection X)).trans
    (quaternionicMovingBlockTrace_parabolic m I X).symm

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- The moving functional agrees with its Levi restriction under the
projection of the actual normalized induction, with no supplied comparison. -/
theorem quaternionicMovingBlockTrace_normalizedProjection
    (X : (N).parabolicData.parabolic) :
    quaternionicMovingBlockTrace m I ((N).parabolicData.projection X).val =
      quaternionicMovingBlockTrace m I X.val := by
  have he := congrArg
    (fun T : RelativeNormalizedInductionData (P).pairCoordinates M ↦
      ∀ X : T.parabolic, quaternionicMovingBlockTrace m I (T.projection X).val =
        quaternionicMovingBlockTrace m I X.val)
    (normalized_relative (s := s) m)
  exact (he.mpr (relative_trace_projection m I)) X

/-- The actual normalized parabolic and the original compact tangent
span the full ambient Lie algebra, by the established ordinary decomposition. -/
theorem quaternionicNormalizedParabolic_compact_sum :
    (N).parabolicData.parabolic.toSubmodule ⊔ (P).k.toSubmodule = ⊤ := by
  have he := congrArg
    (fun T : RelativeNormalizedInductionData (P).pairCoordinates M ↦
      T.parabolic.toSubmodule ⊔ (P).k.toSubmodule = ⊤)
    (normalized_relative (s := s) m)
  exact he.mpr (quaternionicResidualOrdinaryParabolic_compact_sum s m d)

end ClassicalFPP.SectionFive
