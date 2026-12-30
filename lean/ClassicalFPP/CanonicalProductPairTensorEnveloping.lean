import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.CentralFactorEvaluation

/-! Evaluation of external tensor products on product enveloping elements. -/

noncomputable section

open LieAlgebra ClassicalFPP.RationalComodule TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace ClassicalFPP

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (X : Representations.{u} P) (Y : Representations.{u} Q)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "T" => productPairTensor P Q hC X Y

private theorem productPairTensor_enveloping_inl (a : U g) (v : X.V) (w : Y.V) :
    ρ (T).action (Umap (LieHom.inl ℂ g h) a) (v ⊗ₜ[ℂ] w) =
      ρ X.action a v ⊗ₜ[ℂ] w := by
  let F := (ρ (T).action).comp (Umap (LieHom.inl ℂ g h))
  change F a (v ⊗ₜ[ℂ] w) = _
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» z =>
    dsimp only [F, AlgHom.comp_apply]
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, productPairTensor_action_tmul P Q hC X Y]
    simp only [LieHom.inl_apply, LieHom.inr_apply, map_zero, LinearMap.zero_apply,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
    exact TensorProduct.smul_tmul' c v w
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]

private theorem productPairTensor_enveloping_inr (b : U h) (v : X.V) (w : Y.V) :
    ρ (T).action (Umap (LieHom.inr ℂ g h) b) (v ⊗ₜ[ℂ] w) =
      v ⊗ₜ[ℂ] ρ Y.action b w := by
  let F := (ρ (T).action).comp (Umap (LieHom.inr ℂ g h))
  change F b (v ⊗ₜ[ℂ] w) = _
  induction b using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing w with
  | «ι» z =>
    dsimp only [F, AlgHom.comp_apply]
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, productPairTensor_action_tmul P Q hC X Y]
    simp only [LieHom.inl_apply, LieHom.inr_apply, map_zero, LinearMap.zero_apply,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply,
      TensorProduct.tmul_smul]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]

/-- On a pure tensor, evaluation of a product of the two enveloping
inclusions is the tensor of the two factor evaluations. -/
theorem productPairTensor_enveloping_product (a : U g) (b : U h) (v : X.V) (w : Y.V) :
    ρ (T).action (Umap (LieHom.inr ℂ g h) b * Umap (LieHom.inl ℂ g h) a) (v ⊗ₜ[ℂ] w) =
      ρ X.action a v ⊗ₜ[ℂ] ρ Y.action b w := by
  rw [map_mul, Module.End.mul_apply, productPairTensor_enveloping_inl,
    productPairTensor_enveloping_inr]

end ClassicalFPP
