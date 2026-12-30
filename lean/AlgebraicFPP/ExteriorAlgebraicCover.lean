import AlgebraicFPP.CompactFirstTangent
import AlgebraicFPP.ConnectedAlgebraicCover
import AlgebraicFPP.InductionStageProduct

/-! Coverings on one factor of a direct product of algebraic pairs. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace AlgebraicCover
open CompactFactor RationalComodule SectionFour
variable {A B E g l h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing E] [HopfAlgebra ℝ E] [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {M : GKCoordinates (ℂ ⊗[ℝ] B) l} [M.Presentation]
  (F : AlgebraicCover P M)
  (S : GKCoordinates (ℂ ⊗[ℝ] E) h) [S.Presentation]

local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)

/-- The direct product of a covering with the identity. -/
def exterior (F : AlgebraicCover P M) (S : GKCoordinates (ℂ ⊗[ℝ] E) h) [S.Presentation]
    (hc : ∀ z : K, z*z = z → z = 0 ∨ z = 1) :
    AlgebraicCover (A := J) (B := K) (productPairCoordinates P S) (productPairCoordinates M S) := by
  let U := (inferInstance : (productPairCoordinates M S).Presentation)
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (K)) :=
    FiniteDimensional.of_injective (productPairCoordinates M S).inclusion.toLinearMap U.injective
  let j : (l × h) ≃ₗ⁅ℂ⁆ (g × h) :=
    { toFun := fun z ↦ (F.lie z.1,z.2)
      invFun := fun z ↦ (F.lie.symm z.1,z.2)
      left_inv := fun z ↦ Prod.ext (F.lie.symm_apply_apply _) rfl
      right_inv := fun z ↦ Prod.ext (F.lie.apply_symm_apply _) rfl
      map_add' := fun x y ↦ Prod.ext (F.lie.map_add x.1 y.1) rfl
      map_smul' := fun a x ↦ Prod.ext (F.lie.map_smul a x.1) rfl
      map_lie' := fun {x y} ↦ Prod.ext (F.lie.map_lie x.1 y.1) rfl }
  refine ofConnected (A := J) (B := K) (productPairCoordinates P S) (productPairCoordinates M S)
    (onFirst E F.coordinates) (onFirst_injective E _ F.injective) hc j ?_
  intro D
  exact Prod.ext ((F.inclusion (productCoordinateTangentEquiv B E D).1).trans
    (congrArg P.inclusion (onFirst_fst E F.coordinates D).symm))
    (congrArg S.inclusion (onFirst_snd E F.coordinates D).symm)

theorem exterior_apply (hc : ∀ z : K, z*z = z → z = 0 ∨ z = 1) (z : l × h) :
    (F.exterior S hc).lie z = (F.lie z.1,z.2) := rfl

theorem exterior_symm (hc : ∀ z : K, z*z = z → z = 0 ∨ z = 1) (z : g × h) :
    (F.exterior S hc).lie.symm z = (F.lie.symm z.1,z.2) := rfl

end AlgebraicCover

end ClassicalFPP
