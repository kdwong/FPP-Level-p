import ClassicalFPP.AlgebraicCohomology
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalComoduleProduct

/-! Eigenspaces of fixed Lie actions in algebraic-joint modules. -/

noncomputable section
open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.OrdinaryInduction

open ClassicalFPP.RationalComodule

attribute [local instance] LieRing.ofAssociativeRing

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  (X : Representations P) (H : g)
  (hH : P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : A))

/-- The action of a rationally fixed Lie-algebra element commutes with
the full rational compact coaction, including its disconnected part. -/
def fixedActionHom :
    letI := X.coaction
    TauCeti.Comodule.Hom ℂ A X.V X.V := by
  letI := P.adjoint
  letI := X.coaction
  letI := TauCeti.Comodule.tensor ℂ A g X.V
  refine ⟨X.action H, ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨F, hF⟩ := X.covariance
  have he := F.map_coact_apply (H ⊗ₜ[ℂ] v)
  change F.toLinearMap.rTensor A
      ((TauCeti.Comodule.tensor ℂ A g X.V).coact (H ⊗ₜ[ℂ] v)) =
        X.coaction.coact (F.toLinearMap (H ⊗ₜ[ℂ] v)) at he
  rw [hF, tensor_coact, tensorCoact_tmul, hH] at he
  have hcombine (t : X.V ⊗[ℂ] A) :
      (TensorProduct.lift X.action.toLinearMap).rTensor A
        (tensorCombine ((H ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] t)) =
          (X.action H).rTensor A t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu =>
        simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) ht hu
    | tmul w a =>
        simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lift.tmul, one_mul]
        rfl
  change (X.action H).rTensor A (X.coaction.coact v) =
    X.coaction.coact (X.action H v)
  exact (hcombine (X.coaction.coact v)).symm.trans he

/-- The action of a fixed element, shifted by its prescribed eigenvalue,
is a morphism of rational compact representations. -/
def fixedActionShiftHom (z : ℂ) :
    letI := X.coaction
    TauCeti.Comodule.Hom ℂ A X.V X.V := by
  letI := X.coaction
  let F := fixedActionHom X H hH
  let T : X.V →ₗ[ℂ] X.V := F.toLinearMap - z • LinearMap.id
  refine ⟨T, ?_⟩
  apply LinearMap.ext
  intro v
  change T.rTensor A (X.coaction.coact v) = X.coaction.coact (T v)
  dsimp only [T]
  simp only [LinearMap.rTensor_sub, LinearMap.rTensor_smul,
    LinearMap.rTensor_id, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul]
  exact congrArg (fun t ↦ t - z • X.coaction.coact v) (F.map_coact_apply v)

/-- Every eigenspace of a rationally fixed Lie-algebra element is a
rational subrepresentation of the full compact group. -/
def fixedActionEigenspace (z : ℂ) :
    letI := X.coaction
    TauCeti.Subcomodule ℂ A X.V := by
  letI := X.coaction
  exact RationalComodule.kernel (fixedActionShiftHom X H hH z)

theorem mem_fixedActionEigenspace (z : ℂ) (v : X.V) :
    letI := X.coaction
    v ∈ fixedActionEigenspace X H hH z ↔ X.action H v = z • v := by
  letI := X.coaction
  change v ∈ LinearMap.ker ((X.action H) - z • LinearMap.id) ↔ _
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- The simultaneous eigenspace of two rationally fixed Lie-algebra
elements is stable under the full rational compact group. -/
def fixedActionJointEigenspace (J : g)
    (hJ : P.adjoint.coact J = J ⊗ₜ[ℂ] (1 : A)) (z w : ℂ) :
    letI := X.coaction
    TauCeti.Subcomodule ℂ A X.V := by
  letI := X.coaction
  let F := fixedActionShiftHom X H hH z
  let G := fixedActionShiftHom X J hJ w
  letI := RationalComodule.product X.coaction X.coaction
  exact RationalComodule.kernel
    (RationalComodule.productLift X.coaction X.coaction F G)

theorem mem_fixedActionJointEigenspace (J : g)
    (hJ : P.adjoint.coact J = J ⊗ₜ[ℂ] (1 : A)) (z w : ℂ) (v : X.V) :
    letI := X.coaction
    v ∈ fixedActionJointEigenspace X H hH J hJ z w ↔
      X.action H v = z • v ∧ X.action J v = w • v := by
  letI := X.coaction
  change ((fixedActionShiftHom X H hH z).toLinearMap v,
      (fixedActionShiftHom X J hJ w).toLinearMap v) = 0 ↔ _
  rw [Prod.mk_eq_zero]
  change (X.action H v - z • v = 0 ∧ X.action J v - w • v = 0) ↔ _
  simp only [sub_eq_zero]

end ClassicalFPP.OrdinaryInduction
