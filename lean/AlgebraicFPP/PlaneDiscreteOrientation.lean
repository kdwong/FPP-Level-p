import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientationInduction
import AlgebraicFPP.RealPlaneDeterminants
import AlgebraicFPP.RealPlaneStrings
import ClassicalFPP.OrdinaryDiscretePlaneTensor

/-! The determinant involution on the tensor product of the actual
discrete planes, including the action of every compact component. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Orientation
open SectionFour.RealPlane SectionNine.TypeBD.Matrices.PlaneSigns

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [P.Presentation] {Z : Representations.{0} P}
  {n : ℕ} {k : Fin n → ℕ} {p : Fin n → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (R : DiscretePlaneTensorRealization Z k p c χ)

def jointSign (u : Fin n → Bool × ℕ) := ∏ i, sign (u i).1

theorem jointSign_square (u : Fin n → Bool × ℕ) : jointSign u * jointSign u = 1 := by
  simp [jointSign,← Finset.prod_mul_distrib,sign_square]

def discreteInvolution : End ℂ Z.V :=
  R.basis.constr ℂ (fun u ↦ jointSign u • R.basis u)

theorem discreteInvolution_basis (u) :
    discreteInvolution R (R.basis u) = jointSign u • R.basis u := by
  simp [discreteInvolution]

theorem discreteInvolution_lie (x : l) (v : Z.V) :
    discreteInvolution R (Z.action x v) = Z.action x (discreteInvolution R v) := by
  have h : (discreteInvolution R).comp (Z.action x) = (Z.action x).comp (discreteInvolution R) := by
    apply R.basis.ext
    intro u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,discreteInvolution_basis,map_smul]
    apply End.mem_eigenspace_iff.mp
    rw [R.lie]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    apply lie_on_string
    intro j
    rw [planeDiscreteBasis,Finsupp.linearCombination_single,one_smul]
    apply End.mem_eigenspace_iff.mpr
    rw [discreteInvolution_basis]
    have he : jointSign (Function.update u i ((u i).1,j)) = jointSign u := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      by_cases h : a = i <;> simp [h]
    rw [he]
  exact LinearMap.congr_fun h v

def detProduct (c : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B) (b : B →ₐ[ℂ] ℂ) : ℂ :=
  ∏ i, b (c i planeOrthogonalGenericMatrix.det)

theorem discreteInvolution_compact (hk : ∀ i, 0 < k i)
    (b : B →ₐ[ℂ] ℂ) (v : Z.V) :
    discreteInvolution R (atPoint b Z.coaction v) =
      detProduct c b • atPoint b Z.coaction (discreteInvolution R v) := by
  have h : (discreteInvolution R).comp (atPoint b Z.coaction) =
      detProduct c b • (atPoint b Z.coaction).comp (discreteInvolution R) := by
    apply R.basis.ext
    intro u
    rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,discreteInvolution_basis,map_smul]
    change discreteInvolution R (LinearMap.tensorComponent b.toLinearMap (Z.coact (R.basis u))) =
      _ • _ • LinearMap.tensorComponent b.toLinearMap (Z.coact (R.basis u))
    rw [R.coaction,map_sum,map_sum,Finset.smul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_mul,map_prod,
      map_smul,discreteInvolution_basis]
    let d := fun i ↦ k i + 2 * (u i).2
    by_cases hz : (∏ i, b (c i (planeOrthogonalPowerCoefficient (d i) (t i) (u i).1))) = 0
    · dsimp [d] at hz
      simp [hz]
    have ht : jointSign (fun i ↦ (t i,(u i).2)) = detProduct c b * jointSign u := by
      unfold jointSign detProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ tensor_orientation (fun i ↦ b.comp (c i).toAlgHom)
        d (fun i ↦ Nat.add_pos_left (hk i) _) t (fun i ↦ (u i).1) hz i
    rw [ht]
    simp only [smul_smul]
    congr 1
    ring
  exact LinearMap.congr_fun h v

theorem discrete_signed (hk : ∀ i, 0 < k i) :
    Signed Z (detProduct c) (discreteInvolution R) := by
  have h : (discreteInvolution R).comp (discreteInvolution R) = LinearMap.id := by
    apply R.basis.ext
    intro u
    rw [LinearMap.comp_apply,discreteInvolution_basis,map_smul,discreteInvolution_basis,
      smul_smul,jointSign_square,one_smul,LinearMap.id_apply]
  exact ⟨LinearMap.congr_fun h,discreteInvolution_compact R hk,discreteInvolution_lie R⟩

#print axioms discrete_signed
end Orientation
end ClassicalFPP.SectionSeven
