import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.ConnectedBottomLayerFormNormalization
import ClassicalFPP.ExternalBottomLayerIdentity
import ClassicalFPP.RightCohomologicalSubquotientCharacter
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCConnectedBottomLayerFormNormalization
import AlgebraicFPP.HCExternalBottomLayerNormalization

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : Langlands.HarishChandra.HC.{u} ρX.pair} {μ lambdaA : C.Weight}

namespace ABPTV.BottomLayerSubquotient

/-- The character and selected-subquotient fields follow from the same
realization that supplies the lowest-type embeddings. -/
def toCorrespondingLeviDatum
    {Z : Representations.{u} Q.leviPair} (S : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible)
    (hchar : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hlow : C.IsLeviLowest Z τ ξ)
    (hlambda : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact))
    (hshift : μ = ξ + C.noncompactShift)
    (hforward : ∀ σ η, C.IsLeviLowest Z σ η →
      ∃ κ : CompactType A₀, D.IsHighestWeight κ (η + C.noncompactShift) ∧
        D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction κ ∧
        ∃ f : σ.isotypic Z.coaction →ₗ[ℂ] κ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction,
          Function.Injective f ∧ ∀ v, (f v : X.obj.V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (hbackward : ∀ κ η, D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction κ → D.IsHighestWeight κ η →
      ∃ σ ξ', C.IsLeviLowest Z σ ξ' ∧ η = ξ' + C.noncompactShift) :
    ABPTV.CorrespondingLeviDatum C X μ lambdaA := by
  have hsub : Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      (Q.rightCohomologicalInduction Q.degree Z) :=
    ⟨S.source, S.inclusion, S.quotient, S.injective, S.surjective⟩
  exact {
    inducing := Z
    parameter := lam
    harishChandra := hHC
    irreducible := hZ
    character := hchar
    selected := hsub
    realization := S
    lowestType := τ
    lowestWeight := ξ
    lowest := hlow
    levi_lambda := hlambda
    weight_shift := hshift
    character_shift := Q.rightCohomologicalSubquotient_hasInfinitesimalCharacter
      C.ambientPoints C.ambientConnected Z lam hchar Q.degree hsub
    lowest_correspondence := hforward
    lowest_inverse := hbackward
  }

end ABPTV.BottomLayerSubquotient

namespace ABPTV.CorrespondingLeviDatum

variable (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)

/-- A comparison for the form induced by each nondegenerate Levi form,
together with reflection of Hermiticity, suffices for the two Hermitian
assertions at the selected subquotient. -/
theorem hermitian_and_signatures_of_fixed_comparisons_hc
    {ι : Type u} [DecidableEq ι]
    (T : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hreflect : ABPTV.IsHermitian (P := P) ρX X → ∃ b : Z.LeviForm, b.toForm.Nondegenerate)
    (hform : ∀ (b : Z.LeviForm), b.toForm.Nondegenerate →
      ∃ H₀ : ABPTV.InvariantHermitianForm (P := P) ρX X, H₀.Nondegenerate ∧ Z.HCHasFixedFormBottomLayerSignatures H₀ b) :
    Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures := by
  constructor
  · refine ⟨hreflect, ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨H₀, hH₀, _⟩ := hform b hb
    exact ⟨H₀, hH₀⟩
  · intro H b hH hb
    obtain ⟨H₀, hH₀, hfixed⟩ := hform b hb
    exact Z.hasReferenceBottomLayerSignatures_of_connected_fixed
      T hT hTfin i₀ hi₀ hX H₀ hH₀ b hfixed H hH

/-- An occurrence of multiplicity one in the actual induction gives
ambient uniqueness even among subquotients having other realizations. -/
theorem selected_unique_of_ambient_multiplicity_one_hc
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (δ : CompactType A₀) (hδ : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hm : letI := δ.action; letI := (Q.rightCohomologicalInduction Q.degree Z.inducing).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀)
        (Fin δ.dim → ℂ) (Q.rightCohomologicalInduction Q.degree Z.inducing).V) = 1) :
    ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z.inducing) →
      δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y) := by
  intro Y hY hsub hocc
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    (Y₁ := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)) (Y₂ := Y)
    C.ambientPoints hred hX hY Z.selected hsub δ.action δ.simple.2 hδ hocc hm

end ABPTV.CorrespondingLeviDatum

end ClassicalFPP
