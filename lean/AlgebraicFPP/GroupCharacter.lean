import AlgebraicFPP.CharacterCoefficient
import ClassicalFPP.GroupLikePointCharacter
import ClassicalFPP.RationalTangentJordan

/-! The regular function of a compact character and its differential. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)

/-- The matrix coefficient of a normalized eigenvector is group-like. -/
def groupCharacter : GroupLike ℂ A := by
  refine ⟨F.coefficient F.vector,groupLike_of_point_character R.separates _ ?_ ?_⟩
  · have h : (R.pointsEquiv 1).ofConv (F.coefficient F.vector) = F.character 1 :=
      F.character_at 1
    rwa [map_one,map_one] at h
  intro k l
  obtain ⟨u,rfl⟩ := R.pointsEquiv.surjective k
  obtain ⟨v,rfl⟩ := R.pointsEquiv.surjective l
  rw [← map_mul]
  change R.point (u*v) (F.coefficient F.vector) =
    R.point u (F.coefficient F.vector) * R.point v (F.coefficient F.vector)
  rw [F.character_at,F.character_at,F.character_at,map_mul]

theorem groupCharacter_apply (k : R.K) : R.point k (F.groupCharacter : A) = F.character k :=
  F.character_at k

theorem groupCharacter_tangent (D : AlgebraicGroupLieAlgebra ℂ A) (z : ℂ)
    (hz : X.obj.lieAction (P.inclusion D) F.vector = z • F.vector) :
    tangentFunctional A D (F.groupCharacter : A) = z := by
  letI := (inCoordinates R X).coaction
  change tangentFunctional A D (matrixCoefficient (C := A) F.value F.vector) = z
  rw [evaluate_matrixCoefficient_tangent]
  have he : RationalComodule.lieAction (B := A) X.obj.V D =
      X.obj.lieAction (P.inclusion D) := ((inCoordinates R X).differential D).symm
  rw [he,hz,map_smul,F.normalized,smul_eq_mul,mul_one]

end CharacterCoefficient

end ClassicalFPP.ABPTV
