import ClassicalFPP.SymmetricAlgebraCoaction
import ClassicalFPP.SymmetricAlgebraDerivation
import ClassicalFPP.TensorDerivation
import ClassicalFPP.PairRationalTensor

/-! Symmetric algebras of algebraic-joint modules. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)

local notation "S" => SymmetricAlgebra ℂ X.V
local notation "ι" => SymmetricAlgebra.ι ℂ X.V

private def symmetricDerivation : g →ₗ⁅ℂ⁆ Derivation ℂ S S :=
  SymmetricAlgebraDerivation.lieHom.comp X.action

private def symmetricAction : g →ₗ⁅ℂ⁆ Module.End ℂ S :=
  (LieModule.toEnd ℂ (Derivation ℂ S S) S).comp (symmetricDerivation X)

private def coefficientDerivation (z : g ⊗[ℂ] B) : Derivation ℂ (S ⊗[ℂ] B) (S ⊗[ℂ] B) :=
  TensorDerivation.scalarExtension ((symmetricDerivation X).toLinearMap.rTensor B z)

private theorem coefficientDerivation_ι (z : g ⊗[ℂ] B) (w : X.V ⊗[ℂ] B) :
    coefficientDerivation X z ((ι).rTensor B w) =
      (ι).rTensor B ((TensorProduct.lift X.action.toLinearMap).rTensor B
        (tensorCombine (z ⊗ₜ[ℂ] w))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [coefficientDerivation, map_zero, TensorProduct.zero_tmul, Derivation.zero_apply]
  | add z t hz ht =>
    simp only [coefficientDerivation] at hz ht
    simp only [coefficientDerivation, map_add, Derivation.add_apply,
      TensorProduct.add_tmul, hz, ht]
  | tmul x b =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add w t hw ht =>
      simp only [map_add, TensorProduct.tmul_add, hw, ht]
    | tmul v c =>
      simp only [coefficientDerivation, LinearMap.rTensor_tmul,
        TensorDerivation.scalarExtension_tmul, symmetricDerivation,
        LieHom.comp_apply,
        tensorCombine_tmul_tmul, TensorProduct.lift.tmul, LieHom.coe_toLinearMap]
      change SymmetricAlgebraDerivation.extension (X.action x) (ι v) ⊗ₜ[ℂ] (b * c) = _
      rw [SymmetricAlgebraDerivation.extension_ι]

private theorem symmetric_coaction_action (x : g) (a : S) :
    SymmetricAlgebraCoaction.algebraMap X.coaction (symmetricAction X x a) =
      coefficientDerivation X (P.adjoint.coact x)
        (SymmetricAlgebraCoaction.algebraMap X.coaction a) := by
  let F := SymmetricAlgebraCoaction.algebraMap X.coaction
  let D := symmetricDerivation X x
  let E := coefficientDerivation X (P.adjoint.coact x)
  change F (D a) = E (F a)
  induction a using SymmetricAlgebra.induction with
  | algebraMap c =>
    rw [Derivation.map_algebraMap, F.commutes, map_zero]
    exact (E.map_algebraMap c).symm
  | «ι» v =>
    change F (SymmetricAlgebraDerivation.extension (X.action x) (ι v)) = E (F (ι v))
    rw [SymmetricAlgebraDerivation.extension_ι,
      SymmetricAlgebraCoaction.algebraMap_ι, SymmetricAlgebraCoaction.algebraMap_ι,
      coefficientDerivation_ι]
    apply congrArg ((ι).rTensor B)
    let _ := P.adjoint
    let _ := X.coaction
    let _ := tensor ℂ B g X.V
    obtain ⟨f, hf⟩ := X.covariance
    have h := f.map_coact_apply (x ⊗ₜ[ℂ] v)
    change f.toLinearMap.rTensor B
      ((tensor ℂ B g X.V).coact (x ⊗ₜ[ℂ] v)) = X.coact (f.toLinearMap (x ⊗ₜ[ℂ] v)) at h
    rw [hf, tensor_coact, tensorCoact_tmul] at h
    exact h.symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ha, hb]

private theorem symmetric_differential (D : AlgebraicGroupLieAlgebra ℂ B) (a : S) :
    symmetricAction X (P.inclusion D) a =
      LinearMap.tensorComponent (tangentFunctional B D)
        (SymmetricAlgebraCoaction.algebraMap X.coaction a) := by
  let F := SymmetricAlgebraCoaction.algebraMap X.coaction
  let E := symmetricDerivation X (P.inclusion D)
  letI := SymmetricAlgebraCoaction.comodule X.coaction
  have hm (a b : S) :
      LinearMap.tensorComponent (tangentFunctional B D) (F (a * b)) =
        a * LinearMap.tensorComponent (tangentFunctional B D) (F b) +
        b * LinearMap.tensorComponent (tangentFunctional B D) (F a) := by
    rw [map_mul, tangent_component_mul]
    change _ * LinearMap.tensorComponent Coalgebra.counit (TauCeti.Comodule.coact (C := B) b) +
      LinearMap.tensorComponent Coalgebra.counit (TauCeti.Comodule.coact (C := B) a) * _ = _
    rw [counit_component, counit_component]
    ring
  change E a = LinearMap.tensorComponent (tangentFunctional B D) (F a)
  induction a using SymmetricAlgebra.induction with
  | algebraMap c =>
    have hz : tangentFunctional B D (1 : B) = 0 := by
      change Coalgebra.counit (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    rw [Derivation.map_algebraMap, F.commutes]
    change 0 = LinearMap.tensorComponent (tangentFunctional B D)
      ((algebraMap ℂ S c) ⊗ₜ[ℂ] (1 : B))
    rw [LinearMap.tensorComponent_tmul, hz, zero_smul]
  | «ι» v =>
    change SymmetricAlgebraDerivation.extension (X.action (P.inclusion D)) (ι v) = _
    rw [SymmetricAlgebraDerivation.extension_ι, SymmetricAlgebraCoaction.algebraMap_ι,
      LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
    exact congrArg ι (LinearMap.congr_fun (X.differential D) v)
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => rw [Derivation.leibniz, hm, ha, hb]; rfl

private theorem coefficientDerivation_eq (z : g ⊗[ℂ] B) (w : S ⊗[ℂ] B) :
    coefficientDerivation X z w =
      (TensorProduct.lift (symmetricAction X).toLinearMap).rTensor B
        (tensorCombine (z ⊗ₜ[ℂ] w)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [coefficientDerivation, map_zero, TensorProduct.zero_tmul, Derivation.zero_apply]
  | add z t hz ht =>
    simp only [coefficientDerivation] at hz ht
    simp only [coefficientDerivation, map_add, Derivation.add_apply,
      TensorProduct.add_tmul, hz, ht]
  | tmul x b =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add w t hw ht => simp only [map_add, TensorProduct.tmul_add, hw, ht]
    | tmul a c =>
      simp only [coefficientDerivation, LinearMap.rTensor_tmul,
        TensorDerivation.scalarExtension_tmul, tensorCombine_tmul_tmul,
        TensorProduct.lift.tmul]
      rfl

/-- The symmetric algebra carries the derivation action and the
multiplicative rational coaction of the original algebraic pair. -/
def symmetricAlgebra : Representations.{u} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ S) (symmetricAction X)
    (SymmetricAlgebraCoaction.comodule X.coaction) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · exact fun D ↦ LinearMap.ext (symmetric_differential X D)
    · let _ := P.adjoint
      let _ := SymmetricAlgebraCoaction.comodule X.coaction
      let _ := tensor ℂ B g S
      let L := TensorProduct.lift (symmetricAction X).toLinearMap
      refine ⟨⟨L, ?_⟩, rfl⟩
      apply TensorProduct.ext'
      intro x a
      change L.rTensor B ((tensor ℂ B g S).coact (x ⊗ₜ[ℂ] a)) =
        SymmetricAlgebraCoaction.algebraMap X.coaction (L (x ⊗ₜ[ℂ] a))
      rw [tensor_coact, tensorCoact_tmul]
      exact (coefficientDerivation_eq X (P.adjoint.coact x)
        (SymmetricAlgebraCoaction.algebraMap X.coaction a)).symm.trans
          (symmetric_coaction_action X x a).symm

@[simp] theorem symmetricAlgebra_action_ι (x : g) (v : X.V) :
    (symmetricAlgebra X).action x (ι v) = ι (X.action x v) :=
  SymmetricAlgebraDerivation.extension_ι (X.action x) v

end ClassicalFPP.Representations
