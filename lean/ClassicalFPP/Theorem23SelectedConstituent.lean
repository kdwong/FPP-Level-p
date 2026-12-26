import ClassicalFPP.ConnectedBottomLayerFormNormalization
import ClassicalFPP.RightCohomologicalSubquotientCharacter
import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.ExternalBottomLayerIdentity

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
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q} {X : HarishChandraAction P V} {μ lambdaA : C.Weight}

namespace BottomLayerSubquotient

/-- The character and selected-subquotient fields follow from the same
realization that supplies the lowest-type embeddings. -/
def toCorrespondingLeviDatum
    {Z : GKModule.{u} Q.leviPair} (S : BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible)
    (hchar : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hlow : C.IsLeviLowest Z τ ξ)
    (hlambda : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact))
    (hshift : μ = ξ + C.noncompactShift)
    (hforward : ∀ σ η, C.IsLeviLowest Z σ η →
      ∃ κ : CompactType A₀, D.IsHighestWeight κ (η + C.noncompactShift) ∧
        D.IsLowest X.compactAction κ ∧
        ∃ f : σ.isotypic Z.coaction →ₗ[ℂ] κ.isotypic X.compactAction,
          Function.Injective f ∧ ∀ v, (f v : V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (hbackward : ∀ κ η, D.IsLowest X.compactAction κ → D.IsHighestWeight κ η →
      ∃ σ ξ', C.IsLeviLowest Z σ ξ' ∧ η = ξ' + C.noncompactShift) :
    CorrespondingLeviDatum C X μ lambdaA := by
  have hsub : GKModule.IsSubquotient X.toGKModule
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

end BottomLayerSubquotient

namespace CorrespondingLeviDatum

variable (Z : CorrespondingLeviDatum C X μ lambdaA)

/-- A comparison for the form induced by each nondegenerate Levi form,
together with reflection of Hermiticity, suffices for the two Hermitian
assertions at the selected subquotient. -/
theorem hermitian_and_signatures_of_fixed_comparisons
    {ι : Type u} [DecidableEq ι]
    (T : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (hX : X.IsIrreducible)
    (hreflect : X.IsHermitian → ∃ b : Z.LeviForm, b.toForm.Nondegenerate)
    (hform : ∀ (b : Z.LeviForm), b.toForm.Nondegenerate →
      ∃ H₀ : X.InvariantHermitianForm, H₀.Nondegenerate ∧ Z.HasFixedFormBottomLayerSignatures H₀ b) :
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
theorem selected_unique_of_ambient_multiplicity_one
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (δ : CompactType A₀) (hδ : δ.Occurs X.compactAction) (hX : X.IsIrreducible)
    (hm : letI := δ.action; letI := (Q.rightCohomologicalInduction Q.degree Z.inducing).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀)
        (Fin δ.dim → ℂ) (Q.rightCohomologicalInduction Q.degree Z.inducing).V) = 1) :
    ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
      GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z.inducing) →
      δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y) := by
  intro Y hY hsub hocc
  exact GKModule.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    (Y₁ := X.toGKModule) (Y₂ := Y)
    C.ambientPoints hred hX hY Z.selected hsub δ.action δ.simple.2 hδ hocc hm

end CorrespondingLeviDatum

end ClassicalFPP
