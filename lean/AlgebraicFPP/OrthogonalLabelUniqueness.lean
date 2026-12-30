import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineOrthogonal
import AlgebraicFPP.RealCompactExtension

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
namespace Matrices
open Rows
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)

variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : RationalRepresentation A W}
  {N : ℕ} (T : OrthogonalTypes R σ N)

theorem orthogonal_label_unique {μ τ : Fin N → ℕ} (hm : Admissible N μ)
    (ht : Admissible N τ)
    (e : Representation.Equiv (R.action (T.label μ).action) (R.action (T.label τ).action)) :
    μ = τ := by
  by_contra h
  letI : Nontrivial (Fin (T.label μ).dim → ℂ) := (T.label μ).simple.1
  obtain ⟨v,hv⟩ := exists_ne (0 : Fin (T.label μ).dim → ℂ)
  apply hv
  apply e.toLinearEquiv.injective
  rw [map_zero]
  exact LinearMap.congr_fun (T.distinct τ μ ht hm h e.toIntertwiningMap) v

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
