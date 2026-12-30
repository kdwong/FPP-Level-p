import ClassicalFPP.SectionTenTensorIntertwiner

/-! Interchanging the tensor factors in a fixed ambient pair. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen.Identifies
open RationalComodule
variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing n] [LieAlgebra ℂ n]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  {R : GKCoordinates (ℂ ⊗[ℝ] U) n} [R.Presentation]
  {φ : (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) ≃ₐc[ℂ] (ℂ ⊗[ℝ] U)} {e : n ≃ₗ⁅ℂ⁆ (g × h)}
  (b : Identifies (A := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (B := ℂ ⊗[ℝ] U)
    (productPairCoordinates P Q) R φ e)
  (hU : AlgebraicPointsSeparate (ℂ ⊗[ℝ] U))
  (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (X : Representations.{0} P) (Y : Representations.{0} Q)

local notation "Z" => b.pull hU (productPairTensor P Q hK X Y)


variable {ψ : (ℂ ⊗[ℝ] (B ⊗[ℝ] A)) ≃ₐc[ℂ] (ℂ ⊗[ℝ] U)} {d : n ≃ₗ⁅ℂ⁆ (h × g)}
  (c : Identifies (A := ℂ ⊗[ℝ] (B ⊗[ℝ] A)) (B := ℂ ⊗[ℝ] U)
    (productPairCoordinates Q P) R ψ d)
  (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] A)))

local notation "Z₁" => c.pull hU (productPairTensor Q P hJ Y X)

/-- The commutativity isomorphism of tensor products is equivariant
when both the Lie and compact factors have been interchanged. -/
def tensorSwap
    (hd : ∀ x, d x = (e x).swap)
    (h₁ : ∀ k : (ℂ ⊗[ℝ] U) →ₐ[ℂ] ℂ,
      (k.comp ψ.toBialgHom.toAlgHom).comp (productCoordinateInl B A).toAlgHom =
      (k.comp φ.toBialgHom.toAlgHom).comp (productCoordinateInr A B).toAlgHom)
    (h₂ : ∀ k : (ℂ ⊗[ℝ] U) →ₐ[ℂ] ℂ,
      (k.comp ψ.toBialgHom.toAlgHom).comp (productCoordinateInr B A).toAlgHom =
      (k.comp φ.toBialgHom.toAlgHom).comp (productCoordinateInl A B).toAlgHom) :
    (Z) ≅ (Z₁) := by
  refine b.tensorIso hU hK X Y (Z₁) (TensorProduct.comm ℂ X.V Y.V) ?_ ?_
  · intro z v w
    rw [b.tensor_eval,map_add]
    have h := c.tensor_eval hU hJ Y X z w v
    rw [hd,add_comm] at h
    exact h.symm
  intro k v w
  rw [b.tensor_point]
  have h := c.tensor_point hU hJ Y X k w v
  rw [h₁,h₂] at h
  exact h.symm

end ClassicalFPP.SectionTen.Identifies
