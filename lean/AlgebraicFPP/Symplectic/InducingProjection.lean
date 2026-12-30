import AlgebraicFPP.Symplectic.InducingUniqueness
import ClassicalFPP.ConnectedPairCentralCharacter
import ClassicalFPP.LeviInfinitesimalParameter
import AlgebraicFPP.Symplectic.ConnectedSimpleQuotient

/-! Identification of an inducing quotient by one compact type. -/


noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan
open RationalComodule

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) {X : HC.{u} ρP.pair} (I : ABPTV.BottomLayerInput C X)
  (Z : ABPTV.CorrespondingLeviDatum C X I.weight I.lambdaA)

open Representations
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Let an irreducible Harish-Chandra module of the Levi induce a
module containing the specified constituent. If the given compact type
occurs, every nonzero intertwiner into the inducing module yields a
surjective intertwiner into the inducing module of the correspondence. -/
theorem projection_to_inducing
    {V : Type u} [AddCommGroup V] [Module ℂ V] (d : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (M : Representations.{u} Q.leviPair) (hc : M.IsHarishChandra)
    (hi : M.IsIrreducible) (ho : Z.lowestType.Occurs M.coaction)
    (hs : IsSubquotient X.obj (Q.rightCohomologicalInduction Q.degree M))
    (f : V →ₗ[ℂ] M.V) (hf : f ≠ 0)
    (hL : ∀ x v, f (d x v) = M.action x (f v)) :
    ∃ g : V →ₗ[ℂ] Z.inducing.V, Function.Surjective g ∧
      ∀ x v, g (d x v) = Z.inducing.action x (g v) := by
  obtain ⟨ψ,hψ⟩ := C.exists_infinitesimalCharacter_of_leviIrreducible M hi
  obtain ⟨lam,hχ⟩ := Q.exists_leviInfinitesimalParameter M ψ hψ
  obtain ⟨N,i,q,hi',hq⟩ := hs
  let F : ABPTV.BottomLayerSubquotient Q M X := ⟨N,i,q,hi',hq⟩
  obtain ⟨e⟩ := C.inducing_unique_of_occurrence I Z M hi ho F lam hχ hc
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.of_injective C.compactLeviLieEquiv.toLinearEquiv.toLinearMap
      C.compactLeviLieEquiv.injective
  have surj := M.lie_surjective_of_simple C.leviPoints C.leviConnected hi d f hf hL
  refine ⟨(linearMap e.inv).comp f,(surjective_of_epi e.inv).comp surj,?_⟩
  intro x v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hL]
  exact (morphism_intertwines e.inv).1 _ _

end ClassicalFPP.BottomLayerCartan
