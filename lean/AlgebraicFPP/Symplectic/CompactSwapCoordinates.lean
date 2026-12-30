import ClassicalFPP.SectionTenCoordinateSwap
import ClassicalFPP.SectionFourProductRealConjugation

/-! Real conjugation and tangent maps of a transposition of compact groups. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen

variable (A B : Type) [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
local notation "S" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "T" => ℂ ⊗[ℝ] (B ⊗[ℝ] A)
local notation "σ" => coordinateSwap A B

theorem coordinateSwap_left_apply (x : ℂ ⊗[ℝ] A) :
    (σ) (productCoordinateInl A B x) = productCoordinateInr B A x :=
  DFunLike.congr_fun (coordinateSwap_left A B) x

theorem coordinateSwap_right_apply (y : ℂ ⊗[ℝ] B) :
    (σ) (productCoordinateInr A B y) = productCoordinateInl B A y :=
  DFunLike.congr_fun (coordinateSwap_right A B) y

theorem coordinateSwap_real (x : S) :
    (σ) ((CoordinateConjugation.complexification (A ⊗[ℝ] B)).equiv x) =
      (CoordinateConjugation.complexification (B ⊗[ℝ] A)).equiv ((σ) x) := by
  obtain ⟨z,rfl⟩ := (productCoordinateTensorEquiv A B).surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [productCoordinateTensorEquiv_tmul,CoordinateConjugation.map_mul,
      ← productCoordinateInl_conjugation,← productCoordinateInr_conjugation,
      map_mul,map_mul,coordinateSwap_left_apply,coordinateSwap_right_apply,
      coordinateSwap_left_apply,coordinateSwap_right_apply,CoordinateConjugation.map_mul,
      productCoordinateInl_conjugation,productCoordinateInr_conjugation]

theorem coordinateSwap_tangent_left (D : AlgebraicGroupLieAlgebra ℂ T) :
    coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := (S)) (productCoordinateInl A B) (coordinateTangentMap (A := (S)) (B := (T)) (σ).toBialgHom D) =
      coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := (T)) (productCoordinateInr B A) D := by
  change ((coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := (S)) (productCoordinateInl A B)).comp
    (coordinateTangentMap (A := (S)) (B := (T)) (σ).toBialgHom)) D = _
  rw [← coordinateTangentMap_comp,coordinateSwap_left]

theorem coordinateSwap_tangent_right (D : AlgebraicGroupLieAlgebra ℂ T) :
    coordinateTangentMap (A := ℂ ⊗[ℝ] B) (B := (S)) (productCoordinateInr A B) (coordinateTangentMap (A := (S)) (B := (T)) (σ).toBialgHom D) =
      coordinateTangentMap (A := ℂ ⊗[ℝ] B) (B := (T)) (productCoordinateInl B A) D := by
  change ((coordinateTangentMap (A := ℂ ⊗[ℝ] B) (B := (S)) (productCoordinateInr A B)).comp
    (coordinateTangentMap (A := (S)) (B := (T)) (σ).toBialgHom)) D = _
  rw [← coordinateTangentMap_comp,coordinateSwap_right]

theorem coordinateSwap_point_left (p : T →ₐ[ℂ] ℂ) :
    (p.comp (σ).toBialgHom.toAlgHom).comp (productCoordinateInl A B).toAlgHom =
      p.comp (productCoordinateInr B A).toAlgHom :=
  AlgHom.ext fun x ↦ congrArg p (coordinateSwap_left_apply A B x)

theorem coordinateSwap_point_right (p : T →ₐ[ℂ] ℂ) :
    (p.comp (σ).toBialgHom.toAlgHom).comp (productCoordinateInr A B).toAlgHom =
      p.comp (productCoordinateInl B A).toAlgHom :=
  AlgHom.ext fun x ↦ congrArg p (coordinateSwap_right_apply A B x)

end ClassicalFPP.SectionTen
