import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneTensorCompact
import ClassicalFPP.OrdinaryDiscretePlaneTensor

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionFour.RealPlane
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

open OrdinaryInduction RationalComodule
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [R : P.Presentation]
  {Z : Representations.{0} P} {m : ℕ} {ℓ : Fin (m+1) → ℕ}
  {p : Fin (m+1) → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin (m+1) → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z ℓ p c χ)

/-- The full compact action respects the parity of the orientations
when the product of the plane determinants is trivial. -/
theorem tensor_at_point (hℓ : ∀ i, 0 < ℓ i)
    (b : B →ₐ[ℂ] ℂ) (hb : ∏ i, b (c i planeOrthogonalGenericMatrix.det) = 1)
    (s : PlaneSigns (m+1)) (a : Fin (m+1) → ℕ) :
    atPoint b Z.coaction (signedBasis T.basis (s,a)) ∈
      Submodule.span ℂ (Set.range fun v ↦ signedBasis T.basis
        (changeOrientation (determinants (fun i ↦ b.comp (c i).toAlgHom) hb) s,v)) := by
  rw [signedBasis_apply]
  change LinearMap.tensorComponent b.toLinearMap (Z.coact (T.basis (tensorIndex (m+1) (s,a)))) ∈ _
  rw [T.coaction, map_sum]
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, map_prod]
  exact compact_tensor_mem T.basis s a (fun i ↦ b.comp (c i).toAlgHom) hb
    (fun i ↦ ℓ i + 2 * a i) (fun i ↦ Nat.add_pos_left (hℓ i) _) (b (χ : B))

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
