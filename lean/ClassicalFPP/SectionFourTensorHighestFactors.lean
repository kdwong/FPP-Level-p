import ClassicalFPP.ProductTensorEigenvectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector

/-! Highest vectors in the two factors of a separately highest tensor.
No purity of the given tensor, finite-dimensionality, or irreducibility
of either factor is required. -/

noncomputable section
open LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g h U W : Type*}
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- Separate Cartan and positive-subalgebra equations on one nonzero
tensor give the same equations on nonzero vectors in both factors.
The operator-valued maps need not themselves be representations. -/
theorem exists_tensor_factor_highest_equations
    (H₁ N₁ : LieSubalgebra ℂ g) (H₂ N₂ : LieSubalgebra ℂ h)
    (a : g →ₗ[ℂ] Module.End ℂ U) (b : h →ₗ[ℂ] Module.End ℂ W)
    (ξ₁ : Module.Dual ℂ H₁) (ξ₂ : Module.Dual ℂ H₂)
    (t : U ⊗[ℂ] W) (ht : t ≠ 0)
    (hD₁ : ∀ H : H₁,
      TensorProduct.map (a H.val) (LinearMap.id : W →ₗ[ℂ] W) t = ξ₁ H • t)
    (hN₁ : ∀ X : N₁,
      TensorProduct.map (a X.val) (LinearMap.id : W →ₗ[ℂ] W) t = 0)
    (hD₂ : ∀ H : H₂,
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (b H.val) t = ξ₂ H • t)
    (hN₂ : ∀ X : N₂,
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (b X.val) t = 0) :
    (∃ u : U, u ≠ 0 ∧ (∀ H : H₁, a H.val u = ξ₁ H • u) ∧
      ∀ X : N₁, a X.val u = 0) ∧
    (∃ w : W, w ≠ 0 ∧ (∀ H : H₂, b H.val w = ξ₂ H • w) ∧
      ∀ X : N₂, b X.val w = 0) := by
  letI : Nontrivial U := by
    by_contra hn
    letI : Subsingleton U := not_nontrivial_iff_subsingleton.mp hn
    exact ht (Subsingleton.elim _ _)
  letI : Nontrivial W := by
    by_contra hn
    letI : Subsingleton W := not_nontrivial_iff_subsingleton.mp hn
    exact ht (Subsingleton.elim _ _)
  have he := exists_externalTensor_commonEigenvector_iff
    (fun i : H₁ ⊕ N₁ ↦ Sum.elim (fun H : H₁ ↦ a H.val) (fun X : N₁ ↦ a X.val) i)
    (fun i : H₂ ⊕ N₂ ↦ Sum.elim (fun H : H₂ ↦ b H.val) (fun X : N₂ ↦ b X.val) i)
    (Sum.elim ξ₁ (fun _ : N₁ ↦ (0 : ℂ))) (Sum.elim ξ₂ (fun _ : N₂ ↦ (0 : ℂ)))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, zero_smul] at he
  exact he.mp ⟨t, ht, ⟨hD₁, hN₁⟩, ⟨hD₂, hN₂⟩⟩

variable [LieRingModule g U] [LieModule ℂ g U]
  [LieRingModule h W] [LieModule ℂ h W]

/-- A separately highest nonzero tensor determines actual nonzero
highest vectors of the prescribed weights in the two Lie-module factors. -/
theorem exists_tensor_factor_highestWeightVectors
    (H₁ N₁ : LieSubalgebra ℂ g) (H₂ N₂ : LieSubalgebra ℂ h)
    (ξ₁ : Module.Dual ℂ H₁) (ξ₂ : Module.Dual ℂ H₂)
    (t : U ⊗[ℂ] W) (ht : t ≠ 0)
    (hD₁ : ∀ H : H₁,
      TensorProduct.map (toEnd ℂ g U H.val) (LinearMap.id : W →ₗ[ℂ] W) t = ξ₁ H • t)
    (hN₁ : ∀ X : N₁,
      TensorProduct.map (toEnd ℂ g U X.val) (LinearMap.id : W →ₗ[ℂ] W) t = 0)
    (hD₂ : ∀ H : H₂,
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (toEnd ℂ h W H.val) t = ξ₂ H • t)
    (hN₂ : ∀ X : N₂,
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (toEnd ℂ h W X.val) t = 0) :
    (∃ u : U, IsHighestWeightVector H₁ N₁ ξ₁ u) ∧
      ∃ w : W, IsHighestWeightVector H₂ N₂ ξ₂ w := by
  obtain ⟨⟨u, hu, hDu, hNu⟩, ⟨w, hw, hDw, hNw⟩⟩ :=
    exists_tensor_factor_highest_equations H₁ N₁ H₂ N₂
      (toEnd ℂ g U).toLinearMap (toEnd ℂ h W).toLinearMap ξ₁ ξ₂ t ht hD₁ hN₁ hD₂ hN₂
  refine ⟨⟨u, hu, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩,
    ⟨w, hw, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩⟩
  · exact hDu
  · intro X hX
    exact hNu ⟨X, hX⟩
  · exact hDw
  · intro X hX
    exact hNw ⟨X, hX⟩

end ClassicalFPP.SectionFour

