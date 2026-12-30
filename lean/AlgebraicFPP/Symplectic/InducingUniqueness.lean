import AlgebraicFPP.HCCorrespondence
import AlgebraicFPP.HCDegreeZeroLeviUniqueness
import AlgebraicFPP.HCRightInductionInverseFilteredCounit

/-! Uniqueness of an inducing module from the occurrence of one prescribed
Levi type and the occurrence of the prescribed ambient constituent. -/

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
  (Y : Representations.{u} Q.leviPair) (hi : Y.IsIrreducible)
  (ho : Z.lowestType.Occurs Y.coaction) (S : ABPTV.BottomLayerSubquotient Q Y X)
  (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Y lam)

include hi ho S hχ in
private theorem inducing_unique_degree_zero (h0 : Q.degree = 0) :
    Nonempty (Z.inducing ≅ Y) := by
  have hA := C.ambient_isLinearlyReductive
  have hB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hB
  obtain ⟨L,τ,ξ,_,_,hL,hsub,hocc,hτ,hshift,_⟩ :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness_hc X I.irreducible
      (fun _ ↦ hB) I.lowestType I.weight I.lambdaA I.highest I.lowest.1 I.projection I.contains
      (C.prescribedLevi_gradedExactness_of_lowest_hc X hA hB I.lowestType I.weight I.lambdaA
        I.lowest I.highest I.projection I.contains)
  obtain ⟨e⟩ := C.degreeZero_inducing_unique_of_prescribedLeviSubquotient_hc X
    I.lowestType I.irreducible I.weight I.lambdaA ξ I.lowest I.highest I.projection I.contains
    L hL hsub τ hτ hshift hocc h0 Eₐ Eₗ Z
  have he : Z.lowestWeight = ξ := add_right_cancel (Z.weight_shift.symm.trans hshift)
  have hgrade := C.normalizedLevi_grading_of_occurring_highestWeight Y
    lam hχ Z.lowestType Z.lowestWeight Z.lowest.2.1 ho
  rw [he] at hgrade
  obtain ⟨f⟩ := C.degreeZero_inducing_unique_of_scalar_hc X
    I.lowestType I.irreducible I.weight I.lambdaA ξ I.lowest I.highest I.projection I.contains
    L hL hsub τ hτ hshift hocc h0 Eₐ Eₗ Y hi S hgrade
  exact ⟨e.symm ≪≫ f⟩

include hi ho S hχ in
/-- The selected inducing module is unique even among simple admissible
modules for which one only knows the prescribed compact type and a
realization of the given ambient module. In positive degree both modules
are recovered in the same nilradical cohomology. -/
theorem inducing_unique_of_occurrence (hY : Y.IsHarishChandra) :
    Nonempty (Z.inducing ≅ Y) := by
  by_cases h0 : Q.degree = 0
  · exact C.inducing_unique_degree_zero I Z Y hi ho S lam hχ h0
  obtain ⟨k,hk⟩ : ∃ k, k + 1 = Q.degree := ⟨Q.degree - 1, by omega⟩
  have hA := C.ambient_isLinearlyReductive
  have hB := C.levi_isLinearlyReductive
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints hA
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints hB
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hZ := C.correspondingInducing_subquotient_of_selectedNilradical_hc X I.weight I.lambdaA
    I.lowestType I.highest I.lowest.1 I.projection I.contains Z k hk
  have hsub := C.inducing_subquotient_of_selectedNilradical_hc X I.weight I.lambdaA
    I.lowestType I.highest I.lowest.1 I.projection I.contains Y hi S lam hχ
    Z.lowestType Z.lowestWeight Z.lowest.2.1 ho Z.weight_shift
    ((Y.admissible hY) _ _ Z.lowestType.simple) k hk
  have hsel := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ hA hB I.irreducible I.lowestType I.weight I.lambdaA
    I.lowest I.highest I.projection I.contains Z.inducing Z.parameter Z.character Z.irreducible
    hZ Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.weight_shift Z.lowest.1
  exact hsel.2.2.1 Y hi hsub ho

end ClassicalFPP.BottomLayerCartan
