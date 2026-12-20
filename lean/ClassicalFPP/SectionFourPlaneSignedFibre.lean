import ClassicalFPP.SectionFourPlaneRealSignCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-!
# The determinant twist on the compact plane fibre

On the compact intersection of the real plane parabolic, the sign of the
real line character equals the determinant sign of the orthogonal plane.
Consequently, twisting a plane representation by this determinant sign
gives precisely the signed compact inducing representation.
-/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "C" => planeOriginalCompactIntersection
local notation "O₂" => planeOriginalPlaneCompact
local notation "P" => planeRealParabolicGroup

def planeCompactParabolicInclusion : C →* P :=
  Subgroup.inclusion (show C ≤ P from inf_le_left)

def planePlaneDetSign : O₂ →* ℂˣ :=
  (detSignCharacter (n := Fin 2)).comp (planeOriginalPlaneCompact).subtype

theorem planeLineDetSign_compact_hom :
    planeLineDetSign.comp planeCompactParabolicInclusion =
      planePlaneDetSign.comp planeOriginalCompactPlaneProjection := by
  apply MonoidHom.ext
  intro c
  apply Units.ext
  simp only [MonoidHom.comp_apply]
  change (planeLineDetSign (⟨c.val, c.property.1⟩ : P) : ℂ) =
    (detSignCharacter (planeOriginalCompactPlaneProjection c).val : ℂ)
  rw [planeLineDetSign_compact, detSignCharacter_apply]

theorem planeLineDetSign_compact_pow (m : ℕ) :
    (planeLineDetSign ^ m).comp planeCompactParabolicInclusion =
      (planePlaneDetSign ^ m).comp planeOriginalCompactPlaneProjection := by
  apply MonoidHom.ext
  intro c
  change (planeLineDetSign (planeCompactParabolicInclusion c)) ^ m =
    (planePlaneDetSign (planeOriginalCompactPlaneProjection c)) ^ m
  have h : planeLineDetSign (planeCompactParabolicInclusion c) =
      planePlaneDetSign (planeOriginalCompactPlaneProjection c) := by
    simpa only [MonoidHom.comp_apply] using DFunLike.congr_fun planeLineDetSign_compact_hom c
  rw [h]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

def planeSignedFibreRepresentation (ρ : Representation ℂ O₂ D) (m : ℕ) :
    Representation ℂ O₂ D :=
  scalarCharacterTwist (planePlaneDetSign ^ m) ρ

theorem planeSignedFibreRepresentation_compact
    (ρ : Representation ℂ O₂ D) (m : ℕ) :
    scalarCharacterTwist ((planeLineDetSign ^ m).comp planeCompactParabolicInclusion)
      (ρ.comp planeOriginalCompactPlaneProjection) =
    (planeSignedFibreRepresentation ρ m).comp planeOriginalCompactPlaneProjection := by
  ext c d
  have h : (planeLineDetSign ^ m) (planeCompactParabolicInclusion c) =
      (planePlaneDetSign ^ m) (planeOriginalCompactPlaneProjection c) := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun (planeLineDetSign_compact_pow m) c
  change (↑((planeLineDetSign ^ m) (planeCompactParabolicInclusion c)) : ℂ) •
      ρ (planeOriginalCompactPlaneProjection c) d =
    (↑((planePlaneDetSign ^ m) (planeOriginalCompactPlaneProjection c)) : ℂ) •
      ρ (planeOriginalCompactPlaneProjection c) d
  rw [h]

end ClassicalFPP.SectionFour.RealPlane
