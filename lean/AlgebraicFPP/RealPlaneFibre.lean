import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneComponents
import AlgebraicFPP.RealPlaneTensorSeries
import AlgebraicFPP.RealOrdinaryPoints

/-! Compact restriction of the product of all the plane coefficients. -/
noncomputable section
open Matrix WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.PlaneProduct
open SectionFour.RealPlane ABPTV RationalComodule OrdinaryInduction
variable {m : ℕ} {J K : Type} [Group J] [Group K] {i : K →* J}
    (C : ReflectionCosets i) (j : PlaneProduct m →* J)

/-- The full compact block inclusion in an isotropic basis of each plane. -/
def IsBlockInclusion : Prop :=
  ∃ r : J → Matrix (Fin 2 × Fin (m+1)) (Fin 2 × Fin (m+1)) ℂ,
    (∀ k, C.det k = (r k).det) ∧
    ∀ s, r (j s) = blockDiagonal (fun a ↦ planeOrthogonalGenericMatrix.map (s a).ofConv)

theorem IsBlockInclusion.determinant (h : IsBlockInclusion C j) : BlockDeterminant C j := by
  obtain ⟨r,hr,hj⟩ := h
  intro s
  rw [hr,hj,det_blockDiagonal]
  exact Finset.prod_congr rfl (fun a _ ↦ ((s a).ofConv.map_det planeOrthogonalGenericMatrix).symm)

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [U : L.Presentation]
  {Z : Representations.{0} L} {ℓ : Fin (m+1) → ℕ}
  {p : Fin (m+1) → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin (m+1) → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  (T : DiscretePlaneTensorRealization Z ℓ p c 1)
  (σ : Representation ℂ (PlaneProduct m) Z.V)

/-- The action of the full product of orthogonal groups on tensor
basis vectors. The degrees are $ℓ_i+2b_i$, also when $ℓ_i=1$. -/
def OnPlanes : Prop :=
  ∀ s u, σ s (T.basis u) = ∑ t : Fin (m+1) → Bool,
    (∏ a, (s a).ofConv (planeOrthogonalPowerCoefficient
      (ℓ a + 2 * (u a).2) (t a) (u a).1)) •
      T.basis (fun i ↦ (t i, (u i).2))

theorem OnPlanes.at_point (h : OnPlanes T σ)
    (b : B →ₐ[ℂ] ℂ) (z : Z.V) : σ (points c b) z = atPoint b Z.coaction z := by
  suffices σ (points c b) = atPoint b Z.coaction from LinearMap.congr_fun this z
  apply T.basis.ext
  intro u
  rw [h]
  change _ = LinearMap.tensorComponent b.toLinearMap (Z.coact (T.basis u))
  rw [T.coaction,map_sum]
  simp only [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_mul,map_prod]
  simp [points]

#print axioms OnPlanes.at_point
#print axioms IsBlockInclusion.determinant
end ClassicalFPP.SectionNine.TypeBD.PlaneProduct
