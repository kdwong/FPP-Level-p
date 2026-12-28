import ClassicalFPP.DegreeZeroFixedProjection
import ClassicalFPP.InverseLeviMultiplicity
import ClassicalFPP.SelectedHermitianDuality
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedHermitianDuality
import AlgebraicFPP.HCInverseLeviMultiplicity

noncomputable section

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀


variable (δ : CompactType A₀) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (μ lambdaA ξ : C.Weight)
  (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
  («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
  (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
  (hsub : Representations.IsSubquotient Z
    (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
  (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ) (hshift : μ = ξ + C.noncompactShift)
  (hocc : τ.Occurs Z.coaction)

include hX hZ hsub hlow hδ «hλ» hcontains hτ hshift hocc in
/-- In degree zero every competitor for the prescribed constituent with
the same normalized grading is isomorphic to the recovered Levi module. -/
theorem degreeZero_inducing_unique_of_scalar_hc
    (hdeg : Q.degree = 0)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible)
    (S : ABPTV.BottomLayerSubquotient Q L X)
    (hgrade : ∀ v, (Q.normalizedLevi L).action Q.gradingInLevi v =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • v) :
    Nonempty (Z ≅ L) := by
  classical
  by_contra hne
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  letI := τ.action
  letI := Z.coaction
  obtain ⟨f, hf⟩ := hocc
  have hf₀ : f ≠ 0 := fun h ↦ hf (congrArg TauCeti.Comodule.Hom.toLinearMap h)
  have hsep := C.exists_nonliftable_relativeOperator_of_distinct_selected_hc X
    δ τ hX μ lambdaA ξ hlow hδ «hλ» hcontains hτ hshift Eₐ Eₗ Z L hZ hL
    hne hsub ⟨f, hf⟩ S hgrade f hf₀
  obtain ⟨_, _, b, _, _, hn⟩ := hsep
  obtain ⟨a, ha⟩ := Q.cohomologicalFixedEnvelopingProjection_surjective_of_degree_zero
    C.ambientPoints C.leviPoints C.ambientConnected C.leviConnected hdeg b
  exact hn ⟨a, by rw [ha], by rw [ha]⟩

include hX hZ hsub hlow hδ «hλ» hcontains hτ hshift hocc in
/-- In degree zero the selected ambient irreducible determines the
inducing module among all corresponding Levi data. -/
theorem degreeZero_inducing_unique_of_prescribedLeviSubquotient_hc
    (hdeg : Q.degree = 0)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : ABPTV.CorrespondingLeviDatum C X μ lambdaA) : Nonempty (Z ≅ L.inducing) := by
  have hw : L.lowestWeight = ξ := add_right_cancel (L.weight_shift.symm.trans hshift)
  have hgrade := C.normalizedLevi_grading_of_occurring_highestWeight L.inducing
    L.parameter L.character L.lowestType L.lowestWeight L.lowest.2.1 L.lowest.1
  rw [hw] at hgrade
  exact C.degreeZero_inducing_unique_of_scalar_hc X δ hX μ lambdaA ξ hlow hδ «hλ» hcontains Z hZ hsub
    τ hτ hshift hocc hdeg Eₐ Eₗ L.inducing L.irreducible L.realization hgrade

include hX hZ hsub hlow hδ «hλ» hcontains hτ hshift hocc in
/-- If the selected ambient irreducible is Hermitian and the compact
nilradical has dimension zero, its inducing module is Hermitian. -/
theorem degreeZero_inducingHermitian_of_ambientHermitian_hc
    (hdeg : Q.degree = 0)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (S : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (hHC : Z.IsHarishChandra)
    («hλL» : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact))
    (hq : letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Bijective (postcompose («U» := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines S.quotient))))
    (hH : ABPTV.IsHermitian (P := P) ρX X) :
    ∃ b : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint), b.toForm.Nondegenerate := by
  letI := Eₗ.decidable
  let γ := Q.leviPairConjugation C.realAdjoint
  let L := restrictedHermitianDual Z γ C.leviPoints Q.levi_preservesBracket
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal (Singleton.singleton Eₗ.trivial)
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U) :
      letI := c; letI := Z.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U Z.V) :=
    Z.finite_compactHom hHC U c
  have hL : L.IsIrreducible :=
    restrictedHermitianDual_isIrreducible_of_finiteMultiplicity γ C.leviPoints Q.levi_preservesBracket
      Eₗ.summand Eₗ.internal Eₗ.finite Eₗ.trivial Eₗ.trivial_eq Z hZ hfin
  have hd := C.prescribedHermitianDual_isPairSubquotient_hc δ X hX hlow.1 Z S Eₐ Eₗ
    lam hχ τ ξ hτ hocc (hshift ▸ hδ) hq
  obtain ⟨N, i, q, hi, hq'⟩ := C.isPairSubquotient_of_hermitianDual_hc X hH Eₐ hd
  let S' : ABPTV.BottomLayerSubquotient Q L X := ⟨N, i, q, hi, hq'⟩
  have hgrade := C.normalizedHermitianDual_grading_of_leviLambdaA Z lam hχ τ ξ _ hτ hocc «hλL»
  obtain ⟨e⟩ := C.degreeZero_inducing_unique_of_scalar_hc X δ hX μ lambdaA ξ hlow hδ «hλ» hcontains Z hZ hsub
    τ hτ hshift hocc hdeg Eₐ Eₗ L hL S' hgrade
  exact exists_invariantHermitianForm_of_dualIso Z γ C.leviPoints Q.levi_preservesBracket hZ e

end ClassicalFPP.BottomLayerCartan
