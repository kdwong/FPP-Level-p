import SharedGK.Modules.Basic
import AlgebraicFPP.EvenRestrictedLowest

/-! Minimality of all compact constituents on restriction from an odd orthogonal group. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionNine
open ABPTV

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
    {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
    (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.Presentation) (X : HC.{0} R.pair)

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (U : S.Presentation) (Z : HC.{0} U.pair)

include C in

/-- Suppose every constituent on restriction has the highest weight of
an actual lowest type. An injective compact map from the full module
then realizes every such constituent as a lowest type. -/
theorem lowest_of_constant_restriction
    {ν : Module.Dual ℂ D.h} {δ : CompactType A₀}
    (hδ : D.IsHighestWeight δ ν)
    (hl : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ)
    (j : R.K →* U.K)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (hJ : Function.Injective J)
    (τ : CompactType A) (hτ : τ.Occurs (inCoordinates U Z).coaction)
    (hb : ∀ σ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action σ.action)
      ((U.action τ.action).comp j), f.toLinearMap ≠ 0 → D.IsHighestWeight σ ν)
    (σ : CompactType A₀) (f : Representation.IntertwiningMap (R.action σ.action)
      ((U.action τ.action).comp j)) (hf : f.toLinearMap ≠ 0) :
    D.IsLowestJoint R X.obj.toJointRepresentation σ := by
  apply (D.lowest_joint_iff (inCoordinates (P := P.pairCoordinates) R X) σ).mpr
  obtain ⟨_,ξ,hξ,hmin⟩ := hl
  have he := C.compactType_highestWeight_eq δ ξ ν hξ hδ
  subst ξ
  exact ⟨occurs_of_restricted_embedding R U (inCoordinates (P := P.pairCoordinates) R X)
    (inCoordinates U Z) j J hJ τ hτ σ f hf,ν,hb σ f hf,hmin⟩

end ClassicalFPP.SectionNine
