import AlgebraicFPP.HCObject
import SharedGK.HermitianForms.Hermitian
import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives

/-! Matrix coefficients normalized by a compact character. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X : HC.{0} R.pair}

/-- A character vector and a functional taking the value one on it. -/
structure CharacterCoefficient (R : P.Presentation) (X : HC.{0} R.pair) where
  value : Module.Dual ℂ X.obj.V
  vector : X.obj.V
  character : R.K →* ℂ
  normalized : value vector = 1
  eigen : ∀ k, X.obj.compactAction k vector = character k • vector

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)

def coefficient : X.obj.V →ₗ[ℂ] A :=
  letI := (inCoordinates R X).coaction
  matrixCoefficientLinear (C := A) F.value

theorem at_point (k : R.K) (v : X.obj.V) :
    R.point k (F.coefficient v) = F.value (X.obj.compactAction k v) := by
  letI := (inCoordinates R X).coaction
  have h := matrixCoefficient_atPoint (inCoordinates R X).coaction
    (R.pointsEquiv k) F.value v
  rw [show (R.pointsEquiv k).ofConv = R.point k from rfl,← R.action_apply,
    inCoordinates_compact] at h
  exact h

theorem character_at (k : R.K) :
    R.point k (F.coefficient F.vector) = F.character k := by
  rw [F.at_point,F.eigen,map_smul,F.normalized,smul_eq_mul,mul_one]

theorem character_ne (k : R.K) : F.character k ≠ 0 := by
  intro h
  have he : F.character k * F.character k⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [h,zero_mul] at he
  exact zero_ne_one he

/-- The regular function $k\mapsto\psi(k)^{-1}b(kv)$. -/
def normalizedCoefficient : X.obj.V →ₗ[ℂ] A :=
  HopfAlgebra.antipodeAlgHom ℂ A (F.coefficient F.vector) • F.coefficient

theorem normalized_at (k : R.K) (v : X.obj.V) :
    R.point k (F.normalizedCoefficient v) =
      F.character k⁻¹ * F.value (X.obj.compactAction k v) := by
  change R.point k (HopfAlgebra.antipodeAlgHom ℂ A (F.coefficient F.vector) *
    F.coefficient v) = _
  rw [map_mul,F.at_point]
  change ((R.pointsEquiv k)⁻¹).ofConv (F.coefficient F.vector) * _ = _
  rw [← map_inv]
  exact congrArg (· * F.value (X.obj.compactAction k v)) (F.character_at k⁻¹)

theorem scale_at (k : R.K) (v : X.obj.V) :
    F.character k * R.point k (F.normalizedCoefficient v) =
      F.value (X.obj.compactAction k v) := by
  rw [F.normalized_at,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

theorem scale (v : X.obj.V) :
    F.coefficient F.vector * F.normalizedCoefficient v = F.coefficient v := by
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  rw [map_mul,F.character_at,F.at_point,F.scale_at]

theorem vector_coefficient : F.normalizedCoefficient F.vector = 1 := by
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  rw [F.normalized_at,F.eigen,map_smul,F.normalized,smul_eq_mul,mul_one,← map_mul,
    inv_mul_cancel,map_one,map_one]

theorem translate (k m : R.K) (v : X.obj.V) :
    R.point k (F.normalizedCoefficient (X.obj.compactAction m v)) =
      F.character m * R.point (k*m) (F.normalizedCoefficient v) := by
  rw [F.normalized_at,F.normalized_at,mul_inv_rev,← mul_assoc,← map_mul,
    ← mul_assoc,mul_inv_cancel,one_mul,map_mul,Module.End.mul_apply]

end CharacterCoefficient
end ClassicalFPP.ABPTV
