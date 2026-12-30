import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.ProductPairAdmissibility

/-! Irreducibility and admissibility for a product given in arbitrary coordinates. -/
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


theorem tensor_simple
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hX : X.IsHarishChandra) (hY : Y.IsHarishChandra)
    (iX : X.IsIrreducible) (iY : Y.IsIrreducible) :
    (Z).IsHarishChandra ∧ (Z).IsIrreducible := by
  obtain ⟨hT,hi⟩ := productPairTensor_harishChandra X Y
    (MonoidHom.id (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)))
    (MonoidHom.id (WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)))
    (fun x y he ↦ hA x y fun p ↦ he (toConv p))
    (fun x y he ↦ hB x y fun p ↦ he (toConv p)) hK iX iY hX hY
  exact ⟨SectionFour.pairCoordinateTransport_harishChandra
    (A := A ⊗[ℝ] B) (B := U) (productPairCoordinates P Q) R φ e
    b.tangent b.adjoint hU _ hT,b.irreducible hU hi⟩

/-- On the given direct sum the infinitesimal action is the sum of
the two commuting factor actions. -/
theorem tensor_action (x : g) (y : h) (v : X.V) (w : Y.V) :
    X.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action y w =
      (Z).action (e.symm (x,y)) (v ⊗ₜ[ℂ] w) := by
  change _ = (productPairTensor P Q hK X Y).action (e (e.symm (x,y))) (v ⊗ₜ[ℂ] w)
  rw [LieEquiv.apply_symm_apply]
  rfl

end ClassicalFPP.SectionTen.Identifies
