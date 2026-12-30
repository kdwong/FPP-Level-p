import ClassicalFPP.SectionTenProductAdmissibility

/-! Tensor intertwiners in arbitrary coordinates on the product. -/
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


theorem tensor_point (k : (ℂ ⊗[ℝ] U) →ₐ[ℂ] ℂ) (v : X.V) (w : Y.V) :
    atPoint k (Z).coaction (v ⊗ₜ[ℂ] w) =
      atPoint ((k.comp φ.toBialgHom.toAlgHom).comp (productCoordinateInl A B).toAlgHom)
        X.coaction v ⊗ₜ[ℂ]
      atPoint ((k.comp φ.toBialgHom.toAlgHom).comp (productCoordinateInr A B).toAlgHom)
        Y.coaction w := by
  change LinearMap.tensorComponent k.toLinearMap ((Z).coact (v ⊗ₜ[ℂ] w)) = _
  rw [b.coact hU]
  change LinearMap.tensorComponent k.toLinearMap
    (TensorProduct.map (LinearMap.id (R := ℂ) (M := X.V ⊗[ℂ] Y.V))
      φ.toBialgHom.toCoalgHom.toLinearMap ((productPairTensor P Q hK X Y).coact (v ⊗ₜ[ℂ] w))) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  exact productPairTensor_atPoint P Q hK X Y (k.comp φ.toBialgHom.toAlgHom) v w

theorem tensor_eval (z : n) (v : X.V) (w : Y.V) :
    (Z).action z (v ⊗ₜ[ℂ] w) = X.action (e z).1 v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action (e z).2 w := rfl

/-- It suffices to verify the two intertwining identities on pure tensors. -/
def tensorIso (T : Representations.{0} R) (f : X.V ⊗[ℂ] Y.V ≃ₗ[ℂ] T.V)
    (hf : ∀ z v w, f ((Z).action z (v ⊗ₜ[ℂ] w)) = T.action z (f (v ⊗ₜ[ℂ] w)))
    (hk : ∀ k v w, f (atPoint k (Z).coaction (v ⊗ₜ[ℂ] w)) =
      atPoint k T.coaction (f (v ⊗ₜ[ℂ] w))) :
    (Z) ≅ T := by
  refine Representations.isoOfLinearEquiv f ⟨?_,?_⟩
  · intro z
    have he : f.toLinearMap.comp ((Z).action z) = (T.action z).comp f.toLinearMap :=
      TensorProduct.ext' (hf z)
    exact LinearMap.congr_fun he
  symm
  refine colinear_of_algebraicPoints hU (c := (Z).coaction) (d := T.coaction) f.toLinearMap ?_
  intro k
  have he : f.toLinearMap.comp (atPoint k (Z).coaction) =
      (atPoint k T.coaction).comp f.toLinearMap := TensorProduct.ext' (hk k)
  exact LinearMap.congr_fun he

end ClassicalFPP.SectionTen.Identifies
