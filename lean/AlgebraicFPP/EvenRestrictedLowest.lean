import SharedGK.Modules.Basic
import AlgebraicFPP.RestrictedCompactOccurrence
import AlgebraicFPP.RealReflectedCost
import AlgebraicFPP.HCObject

/-! Minimality of all compact constituents on restriction from an even orthogonal group. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionNine.TypeBD.Matrices
open Rows TypeC ABPTV

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
    {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
    {m : ℕ} (M : Matrices D (m+1) false) (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.Presentation) (X : HC.{0} R.pair)

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (U : S.Presentation) (Z : HC.{0} U.pair)

include C in
/-- A constituent of the full orthogonal type occurs by restriction.
Its Vogan norm is the norm of the nonnegative orientation. -/
theorem lowest_of_orthogonal_restriction
    (hD : D.HasKillingNorm) (hm : 2 ≤ m+1)
    {μ : Fin (m+1) → ℕ} {δ : CompactType A₀}
    (hδ : D.IsHighestWeight δ (weight M.q (row μ)))
    (hl : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ)
    (j : R.K →* U.K)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (hJ : Function.Injective J)
    (τ : CompactType A) (hτ : τ.Occurs (inCoordinates U Z).coaction)
    (hb : ∀ σ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action σ.action)
      ((U.action τ.action).comp j), f.toLinearMap ≠ 0 → M.Constituent μ σ)
    (σ : CompactType A₀) (f : Representation.IntertwiningMap (R.action σ.action)
      ((U.action τ.action).comp j)) (hf : f.toLinearMap ≠ 0) :
    D.IsLowestJoint R X.obj.toJointRepresentation σ := by
  apply (D.lowest_joint_iff (inCoordinates (P := P.pairCoordinates) R X) σ).mpr
  exact M.constituent_lowest C hD hm hδ hl (hb σ f hf)
    (occurs_of_restricted_embedding R U (inCoordinates (P := P.pairCoordinates) R X)
      (inCoordinates U Z) j J hJ τ hτ σ f hf)

end ClassicalFPP.SectionNine.TypeBD.Matrices
