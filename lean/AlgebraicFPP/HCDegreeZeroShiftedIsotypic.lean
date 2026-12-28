import ClassicalFPP.DegreeZeroShiftedIsotypic
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCDegreeZeroSelectedComparison

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open LieAlgebra ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ρ" => Q.restriction.toCoalgHom
local notation "χ" => Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints

/-- Restriction of a degree-zero form comparison to any matched
isotypic spaces preserves its normalization and bottom-layer image. -/
theorem degreeZero_bottomLayerFormEmbedding_of_comparison_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair)
    (S : ABPTV.BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] X.obj.V) (hj : Function.Injective J)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coact.comp J)
    (hbot : ∀ v, J v ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint))
    (H : ABPTV.InvariantHermitianForm (P := P) ρX X)
    (hform : ∀ v w, H.toForm (J v) (J w) = b.toForm v w)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ) :
    ∃ e : BottomLayerFormEmbedding b.toForm H.toForm 1
        (τ.isotypic Z.coaction) (δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction),
      ∀ v, (e.map v : X.obj.V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have hW := C.degreeZero_map_isotypic_of_shifted_highestWeight hdeg Z (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
    J hJ δ τ ξ hδ hτ
  let F : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction :=
    (J.comp (τ.isotypic Z.coaction).subtype).codRestrict _
      (fun v ↦ hW (Submodule.mem_map.mpr ⟨v, v.property, rfl⟩))
  refine ⟨⟨F, fun v w he ↦ Subtype.ext (hj (congrArg Subtype.val he)), ?_⟩,
    fun v ↦ hbot (v : Z.V)⟩
  intro v w
  change H.toForm (J v) (J w) = (1 : ℂ) * b.toForm v w
  simpa only [one_mul] using hform (v : Z.V) (w : Z.V)


/-- In compact degree zero the same selected realization gives the
isometric bottom-layer comparisons for every pair of shifted highest
weights and every nondegenerate inducing form. -/
theorem exists_degreeZero_fixedBottomLayerComparisons_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z.coaction)
    (hδocc : δ.Occurs (Q.rightCohomologicalInduction Q.degree Z).coaction)
    (hselect : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y)) :
    ∃ S : ABPTV.BottomLayerSubquotient Q Z X,
      ∀ (b : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint)), b.toForm.Nondegenerate →
        ∃ H : ABPTV.InvariantHermitianForm (P := P) ρX X, H.Nondegenerate ∧
          ∀ (δ' : CompactType A₀) (τ' : LeviCompactType B) (ξ' : C.Weight),
            D.IsHighestWeight δ' (ξ' + C.noncompactShift) → C.IsLeviHighestWeight τ' ξ' →
            ∃ e : BottomLayerFormEmbedding b.toForm H.toForm 1
                (τ'.isotypic Z.coaction) (δ'.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction),
              ∀ v, (e.map v : X.obj.V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have hδ' := C.comparisonImage_occurs_of_highestWeight Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc hδocc
  have hs := C.normalizedLevi_grading_of_occurring_highestWeight Z lam hχ τ ξ hτ hτocc
  have hselectedForm := Q.exists_degreeZeroSelectedForm_hc Z C.ambientPoints C.leviPoints
    C.ambientConnected hdeg hZ _ hs X hX δ hδ' hselect C.realAdjoint
  obtain ⟨S, J, _, hji, _, hJ, hbot, hS⟩ := hselectedForm
  refine ⟨S, fun b hb ↦ ?_⟩
  have hformData := hS b hb
  obtain ⟨H₀, hH, hform⟩ := hformData
  let H := ABPTV.InvariantHermitianForm.ofPairForm X C.realAdjoint H₀
  exact ⟨H, hH, C.degreeZero_bottomLayerFormEmbedding_of_comparison_hc hdeg Z S J hji hJ hbot b H hform⟩

end ClassicalFPP.BottomLayerCartan
