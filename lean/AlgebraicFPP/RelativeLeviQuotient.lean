import AlgebraicFPP.RelativeLeviRecovery

/-! Recovery of a Levi quotient through the normalized parabolic coefficient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.RelativeNormalizedInductionData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (j : l →ₗ⁅ℂ⁆ N.parabolic) (hi : j.comp L.inclusion = N.parabolicPair.inclusion)
  (hj : ∀ z, N.projection (j z) = z)

include hj hc in
/-- A quotient between two normalized coefficients is already
a quotient of their Levi modules. -/
theorem quotient_of_normalized (V U : Representations.{0} L)
    (q : N.normalizedInflationFunctor.obj V ⟶ N.normalizedInflationFunctor.obj U)
    (hq : Function.Surjective (linearMap q)) :
    ∃ p : V ⟶ U, Function.Surjective (linearMap p) := by
  let f : V.V →ₗ[ℂ] U.V := linearMap (X := N.normalizedInflationFunctor.obj V)
    (Y := N.normalizedInflationFunctor.obj U) q
  refine ⟨ofMap f (intertwines_of_lie hc V U f ?_),hq⟩
  intro x v
  have he : f ((N.normalizedInflationFunctor.obj V).action (j x) v) =
      (N.normalizedInflationFunctor.obj U).action (j x) (f v) :=
    (morphism_intertwines q).1 (j x) v
  rw [N.normalized_action_trace,N.normalized_action_trace,hj,map_add,map_smul] at he
  exact add_right_cancel he

include hc hi hj in
theorem recover_quotient (V : Representations.{0} N.parabolicPair) (hV : N.NormalizedKernel V)
    (U : Representations.{0} L) (q : V ⟶ N.normalizedInflationFunctor.obj U)
    (hq : Function.Surjective (linearMap q)) :
    ∃ (W : Representations.{0} L) (p : W ⟶ U), Function.Surjective (linearMap p) ∧
      Nonempty (N.normalizedInflationFunctor.obj W ≅ V) := by
  let e := N.normalizedIso hc j hi hj V hV
  obtain ⟨p,hp⟩ := N.quotient_of_normalized hc j hj (N.onLevi hc j hi V) U (e.hom ≫ q)
    (hq.comp (Langlands.HarishChandra.GK.surjective e.hom))
  exact ⟨_,p,hp,⟨e⟩⟩

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
