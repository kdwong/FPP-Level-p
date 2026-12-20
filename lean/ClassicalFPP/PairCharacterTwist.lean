import ClassicalFPP.RationalTwist
import ClassicalFPP.AlgebraicCohomology

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.PairModule

attribute [local instance 100] LieRing.ofAssociativeRing
universe v

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair B g} (Z : PairModule.{v} P) (c : GroupLike ℂ B)
  (a : g →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (t : g →ₗ[ℂ] ℂ)
  (ha : ∀ x v, a x v = Z.action x v + t x • v)
  (ht : ∀ x, t.rTensor B (P.adjoint.coact x) = t x ⊗ₜ[ℂ] (1 : B))

include t ha ht in
private theorem twist_covariance :
    letI := P.adjoint
    letI := Z.coaction
    letI := RationalComodule.twist (V := Z.V) c
    letI := tensor ℂ B g Z.V
    ∃ f : Hom ℂ B (g ⊗[ℂ] Z.V) Z.V, f.toLinearMap = TensorProduct.lift a.toLinearMap := by
  let _ := P.adjoint
  let _ := Z.coaction
  let δ := Z.coact
  let δ' := (RationalComodule.twist (V := Z.V) c).coact
  let s := RationalComodule.shift Z.V (c : B)
  let A := TensorProduct.lift a.toLinearMap
  let R := TensorProduct.lift Z.action.toLinearMap
  let F := (TensorProduct.lid ℂ Z.V).toLinearMap
  let L := TensorProduct.map t (LinearMap.id : Z.V →ₗ[ℂ] Z.V)
  have hA : A = R + F.comp L := by
    apply TensorProduct.ext'
    intro x v
    exact ha x v
  have hF (x : g ⊗[ℂ] B) (y : Z.V ⊗[ℂ] B) :
      (F.comp L).rTensor B (tensorCombine (x ⊗ₜ[ℂ] y)) =
        F.rTensor B (tensorCombine (t.rTensor B x ⊗ₜ[ℂ] y)) := by
    rw [LinearMap.rTensor_comp_apply]
    apply congrArg (F.rTensor B)
    have e := LinearMap.congr_fun (tensorCombine_natural (C := B) t
      (LinearMap.id : Z.V →ₗ[ℂ] Z.V)) (x ⊗ₜ[ℂ] y)
    simpa only [L, LinearMap.comp_apply, TensorProduct.map_tmul, ← LinearMap.rTensor_def,
      LinearMap.rTensor_id_apply] using e
  have hcomm (z : (g ⊗[ℂ] Z.V) ⊗[ℂ] B) :
      A.rTensor B (RationalComodule.shift _ (c : B) z) = s (A.rTensor B z) := by
    change TensorProduct.map A LinearMap.id (TensorProduct.map LinearMap.id _ z) =
      TensorProduct.map LinearMap.id _ (TensorProduct.map A LinearMap.id z)
    simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  have hcov (x : g) (v : Z.V) :
      R.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] δ v)) = δ (Z.action x v) := by
    let _ := tensor ℂ B g Z.V
    obtain ⟨r, hr⟩ := Z.covariance
    have e := r.map_coact_apply (x ⊗ₜ[ℂ] v)
    change r.toLinearMap.rTensor B ((tensor ℂ B g Z.V).coact (x ⊗ₜ[ℂ] v)) =
      δ (r.toLinearMap (x ⊗ₜ[ℂ] v)) at e
    rw [hr, tensor_coact, tensorCoact_tmul] at e
    exact e
  let _ := RationalComodule.twist (V := Z.V) c
  let _ := tensor ℂ B g Z.V
  refine ⟨⟨A, ?_⟩, rfl⟩
  apply TensorProduct.ext'
  intro x v
  change A.rTensor B ((tensor ℂ B g Z.V).coact (x ⊗ₜ[ℂ] v)) = δ' (a x v)
  rw [tensor_coact, tensorCoact_tmul]
  change A.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] s (δ v))) = s (δ (a x v))
  rw [RationalComodule.combine_shift, hcomm, hA]
  apply congrArg s
  rw [LinearMap.rTensor_add, LinearMap.add_apply, hcov, hF, ht]
  have hL : F.rTensor B (tensorCombine ((t x ⊗ₜ[ℂ] (1 : B)) ⊗ₜ[ℂ] δ v)) = t x • δ v :=
    tensorCombine_lid (t x) (δ v)
  rw [hL, ha, map_add, map_smul]

/-- A group-like character twists an algebraic pair module and adds its
differential to the infinitesimal action. -/
def twistCharacter (hd : ∀ D, t (P.inclusion D) = tangentFunctional B D (c : B)) : PairModule.{v} P where
  V := Z.V
  action := a
  coaction := letI := Z.coaction; RationalComodule.twist c
  differential := by
    intro D
    apply LinearMap.ext
    intro v
    rw [ha, hd]
    let _ := Z.coaction
    have h := LinearMap.congr_fun (Z.differential D) v
    change Z.action (P.inclusion D) v + tangentFunctional B D (c : B) • v =
      LinearMap.tensorComponent (tangentFunctional B D) ((RationalComodule.twist c).coact v)
    rw [RationalComodule.differential_twist, h]
  covariance := Z.twist_covariance c a t ha ht

end ClassicalFPP.PairModule

