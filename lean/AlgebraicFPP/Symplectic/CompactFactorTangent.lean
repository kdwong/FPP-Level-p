import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CompactFactorDifferential
import AlgebraicFPP.Symplectic.CoordinatePull

/-! The two compact tangent projections of a product of pairs. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

open SectionFour


variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Pprod" => productPairCoordinates P₁ P₂


namespace CompactFactors

variable {φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))} {j : (g₁ × g₂) ≃ₗ⁅ℂ⁆ g}

private theorem tangent_comp_eval {U V W : Type}
    [CommRing U] [HopfAlgebra ℂ U] [CommRing V] [HopfAlgebra ℂ V]
    [CommRing W] [HopfAlgebra ℂ W] (f : U →ₐc[ℂ] V) (q : V →ₐc[ℂ] W)
    (t : AlgebraicGroupLieAlgebra ℂ W) :
    coordinateTangentMap (q.comp f) t = coordinateTangentMap f (coordinateTangentMap q t) :=
  LieHom.congr_fun (coordinateTangentMap_comp f q) t

theorem tangent_pair (h : SectionTen.Identifies (B := Bprod) (h := g₁ × g₂) P (Pprod) φ j) (t : AlgebraicGroupLieAlgebra ℂ B) :
    j (P₁.inclusion (first φ t), P₂.inclusion (second φ t)) = P.inclusion t := by
  have hv := h.reverse.tangent t
  apply j.eq_symm_apply.mp
  have h₁ := tangent_comp_eval (U := ℂ ⊗[ℝ] A₁) (V := Bprod) (W := B)
    (productCoordinateInl A₁ A₂) φ.symm.toBialgHom t
  have h₂ := tangent_comp_eval (U := ℂ ⊗[ℝ] A₂) (V := Bprod) (W := B)
    (productCoordinateInr A₁ A₂) φ.symm.toBialgHom t
  exact (congrArg₂ Prod.mk (congrArg P₁.inclusion h₁) (congrArg P₂.inclusion h₂)).trans hv.symm

end CompactFactors
end ClassicalFPP.SectionThree
