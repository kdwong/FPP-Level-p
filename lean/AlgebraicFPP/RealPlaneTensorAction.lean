import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneTensorPoints
import AlgebraicFPP.PlaneSignSubmodules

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

theorem tensor_plane_actions (hℓ : ∀ i, 0 < ℓ i)
    (hc : ∀ b : B →ₐ[ℂ] ℂ, ∏ i, b (c i planeOrthogonalGenericMatrix.det) = 1) :
    PlaneActions Z (signedBasis T.basis) where
  lie X s a := by
    rw [signedBasis_apply]
    change Z.action X (T.basis (tensorIndex (m+1) (s,a))) ∈ _
    rw [T.lie]
    exact Submodule.sum_mem _ fun i _ ↦ term_mem T.basis s a i (ℓ i) (p i X)
  compact k := by
    let d := determinants (fun i ↦ (R.point k).comp (c i).toAlgHom) (hc (R.point k))
    refine ⟨d,fun s a ↦ ⟨changeOrientation d s,fun i ↦ rfl,?_⟩⟩
    rw [← Representations.action_coaction (P := P) (R := R) Z,R.action_apply]
    exact tensor_at_point T hℓ (R.point k) (hc _) s a

/-- Simultaneous Cartan eigenvalues on the tensor of planes. -/
theorem tensor_cartan (z : Fin (m+1) → ℂ) (X : l) (hX : ∀ i, p i X = z i • planeH)
    (s : PlaneSigns (m+1)) (a : Fin (m+1) → ℕ) :
    Z.action X (signedBasis T.basis (s,a)) =
      (∑ i, (z i * s.val i) * ((ℓ i : ℂ) + 2 * a i)) • signedBasis T.basis (s,a) := by
  rw [signedBasis_apply,T.lie,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hX]
  exact (term_cartan T.basis s a i (ℓ i) (z i)).trans
    (congrArg (fun v ↦ ((z i * s.val i) * ((ℓ i : ℂ) + 2 * a i)) • v)
      (signedBasis_apply T.basis s a))

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
