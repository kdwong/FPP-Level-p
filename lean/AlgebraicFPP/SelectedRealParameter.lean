import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.Symplectic.DominantParameter
import AlgebraicFPP.RealShiftCharacter

/-! Real infinitesimal characters of selected algebraic inducing modules. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule


variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} [R : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {U : BottomLayerCartan D Q} {X : HC.{0} R.pair} {μ ξ : U.Weight}
  {C : PositiveCartan (ℂ ⊗[ℝ] g)}

/-- The normalized Levi parameter belongs to the real span of the
ambient roots for every choice of the selected Levi datum. -/
theorem CorrespondingLeviDatum.parameter_real
    (Z : CorrespondingLeviDatum U X μ ξ) (hX : Simple X)
    (Λ : C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    Z.parameter ∈ Q.C.rootSystem.rootSpan ℝ := by
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q.C Λ
  letI : Nontrivial X.obj.V := ((inCoordinates_simple R X).mp hX).1
  obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
  have he : Q.C.centralCharacter (Z.parameter + Q.rhoU) = ν.centralCharacter := by
    rw [hν]
    exact AlgHom.ext fun z ↦ smul_left_injective ℂ hv
      ((Z.character_shift z v).symm.trans (hχ z v))
  have h := (Q.C.rootSystem.rootSpan ℝ).sub_mem (Q.real_of_character_eq _ ν he) Q.rhoU_mem_real
  rwa [add_sub_cancel_right] at h

end ClassicalFPP.ABPTV
