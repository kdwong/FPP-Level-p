import AlgebraicFPP.Symplectic.CoordinatePull
import ClassicalFPP.CanonicalProductPair

/-! Compact tangent ranges under changes of coordinates and under
the inclusion of the first direct summand. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} {Q : GKCoordinates B h}
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}

theorem Identifies.inclusion_range (u : Identifies P Q a j) (x : h) :
    j x ∈ LinearMap.range P.inclusion.toLinearMap ↔
      x ∈ LinearMap.range Q.inclusion.toLinearMap := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨coordinateTangentMap a.symm.toBialgHom t,
      (u.reverse.tangent t).symm.trans ((congrArg j.symm ht).trans (j.symm_apply_apply x))⟩
  rintro ⟨t,rfl⟩
  exact ⟨coordinateTangentMap a.toBialgHom t,(u.tangent t).symm⟩

end ClassicalFPP.SectionTen
namespace ClassicalFPP

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (Q : GKCoordinates (ℂ ⊗[ℝ] B) h)

theorem product_left_inclusion_range (x : g) :
    (x,(0 : h)) ∈ LinearMap.range (productPairCoordinates P Q).inclusion.toLinearMap ↔
      x ∈ LinearMap.range P.inclusion.toLinearMap := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
      (productCoordinateInl A B) t,congrArg Prod.fst ht⟩
  rintro ⟨t,rfl⟩
  let i := productPairCoordinates_leftRestriction P Q
  exact ⟨i.tangent t,(DFunLike.congr_fun i.inclusion_eq t).symm⟩

end ClassicalFPP
