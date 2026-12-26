import ClassicalFPP.SectionFiveQuaternionicOrdinaryProjection
import ClassicalFPP.SectionFourContentStagesRelativeData
import ClassicalFPP.RationalAdjointPairRestriction
import ClassicalFPP.ProductAdjointAction

/-! The actual quaternionic relative induction datum, by the Section 4 construction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "K" => quaternionicLieCentralizerAmbientPair (s + m) s H
local notation "X" => quaternionicResidualOrdinaryAdjointModule s m d
local notation "Q" => quaternionicResidualOrdinaryParabolicPair s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

theorem quaternionicResidualOrdinaryAmbient_preservesBracket :
    EnvelopingCoaction.PreservesBracket (K).adjoint :=
  corestrict_preserves_bracket (P).adjoint (P).preservesBracket
    (quaternionicLieCentralizerRestriction (s + m) s H).hom

private theorem subpair_differential {a : LieSubalgebra ℂ G}
    (Y : PairCoordinates B a) (hi : a.incl.comp Y.inclusion = (K).inclusion)
    (ha : (a.incl.toLinearMap.rTensor B).comp Y.adjoint.coact =
      (K).adjoint.coact.comp a.incl.toLinearMap)
    (D : AlgebraicGroupLieAlgebra ℂ B) (v : a) :
    LinearMap.tensorComponent (tangentFunctional B D) (Y.adjoint.coact v) =
      ⁅Y.inclusion D, v⁆ :=
  adjointDifferential_of_injective K Y a.incl Subtype.val_injective hi ha
    (fun D v ↦ (LinearMap.congr_fun ((X).differential D) v).symm) D v

/-- The ordinary parabolic, its actual Levi retraction, and its adjoint radical,
with the full compact centralizer, supplied by the general Section 4 theorem. -/
def quaternionicResidualOrdinaryRelativeData :
    SectionFour.RelativeNormalizedInductionData (P).pairCoordinates M :=
  SectionFour.relativeDataOfProjection (P).pairCoordinates M K
    (quaternionicLieCentralizerRestrictionPair (s + m) s H) q Q
    (quaternionicResidualOrdinaryParabolicPair_inclusion s m d)
    (quaternionicResidualOrdinaryParabolicPair_adjoint s m d)
    (quaternionicResidualOrdinaryLeviProjection s m d)
    (quaternionicResidualOrdinaryLeviProjection_inclusion s m d)
    (quaternionicResidualOrdinaryLeviProjection_adjoint s m d)
    (quaternionicResidualOrdinaryAmbient_preservesBracket s m d)
    (EnvelopingCoaction.preservesBracket_of_injective _ _
      (quaternionicResidualOrdinaryAmbient_preservesBracket s m d)
      (q).incl Subtype.val_injective (quaternionicResidualOrdinaryParabolicPair_adjoint s m d))
    (subpair_differential s m d Q (quaternionicResidualOrdinaryParabolicPair_inclusion s m d)
      (quaternionicResidualOrdinaryParabolicPair_adjoint s m d))
    (EnvelopingCoaction.preservesBracket_of_injective _ _
      (quaternionicResidualOrdinaryAmbient_preservesBracket s m d)
      (L).incl Subtype.val_injective (quaternionicResidualOrdinaryLeviPair_adjoint s m d))
    (subpair_differential s m d M (quaternionicResidualOrdinaryLeviPair_inclusion s m d)
      (quaternionicResidualOrdinaryLeviPair_adjoint s m d))

/-- The radical in the actual relative datum is precisely the positive adjoint radical. -/
theorem quaternionicResidualOrdinaryRelativeData_radical_range :
    LinearMap.range (quaternionicResidualOrdinaryRelativeData s m d).radicalEmbedding =
      (quaternionicResidualOrdinaryRadical s m d).toSubmodule := by
  rw [(quaternionicResidualOrdinaryRelativeData s m d).radical_range]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (quaternionicResidualOrdinaryLeviProjection_kernel s m d w).mp hw
  · intro hv
    let w : q := ⟨v, quaternionicResidualOrdinaryRadical_le_parabolic s m d hv⟩
    exact ⟨w, (quaternionicResidualOrdinaryLeviProjection_kernel s m d w).mpr hv, rfl⟩

end ClassicalFPP.SectionFive
