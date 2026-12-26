import ClassicalFPP.RightInductionInvariantMultiplicity
import ClassicalFPP.SelectedConstituentInvariantMultiplicity
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.ComoduleHomCongr

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket

/-- For the prescribed shifted highest weight, the equivariant
multiplicity equivalence identifies the original rational compact
and Levi multiplicity spaces. -/
theorem exists_ambientMultiplicityEquiv_leviMultiplicity_fixedEnveloping_of_grading
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (D₀ : ι → TauCeti.Subcoalgebra ℂ A)
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
    (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : A))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : GKModule.{u} Q.leviPair)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ)
    (hscalar : ∀ x, (Q.normalizedLevi Z).action Q.gradingInLevi x =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • x) :
    let I := Q.rightCohomologicalInduction Q.degree Z
    letI := δ.action; letI := I.coaction
    letI := τ.action; letI := Z.coaction
    ∃ E : Hom ℂ A (Fin δ.dim → ℂ) I.V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) Z.V,
      ∀ (a : K) f,
        E (fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints I a f) =
          fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints Z
            (Q.cohomologicalFixedEnvelopingProjection C.ambientPoints C.leviPoints hc a) (E f) := by
  let I := Q.rightCohomologicalInduction Q.degree Z
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ _ hδ
  obtain ⟨F, hF⟩ := C.exists_rightCohomologicalInduction_inducingMultiplicityEquiv_fixedEnveloping_of_grading
    hc D₀ hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Z τ ξ hτ hscalar T
    (P.compactTypePairLift_irreducible C.ambientPoints δ) v hv hcart hpos
  letI := δ.action
  letI := I.coaction
  letI := τ.action
  letI := Z.coaction
  letI : TauCeti.Comodule ℂ A (ULift.{u} (Fin δ.dim → ℂ)) := transport δ.action e
  let G := linearEquivComoduleHomCongr e (LinearEquiv.refl ℂ I.V)
    (transportHom δ.action e).map_coact (by simp)
  let H := fullCompactHomEquiv (P.compactLiePair_full C.ambientPoints) T ((R).obj I)
  let L := G.symm.trans H.symm
  refine ⟨L.trans F, ?_⟩
  intro a f
  have hL : L (fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints I a f) =
      L f ≫ (ProperThetaStableParabolic.ambientFixedEnvelopingEnd C.ambientPoints a).app I := by
    apply GKModule.hom_ext
    apply LinearMap.ext
    intro t
    rfl
  apply Hom.ext
  intro t
  exact (congrArg (fun g ↦ F g t) hL).trans (hF a (L f) t)

/-- For the prescribed shifted highest weight, the equivariant
multiplicity equivalence identifies the original rational compact
and Levi multiplicity spaces. -/
theorem exists_ambientMultiplicityEquiv_leviMultiplicity_fixedEnveloping
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (D₀ : ι → TauCeti.Subcoalgebra ℂ A)
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
    (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : A))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : GKModule.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) :
    let I := Q.rightCohomologicalInduction Q.degree Z
    letI := δ.action; letI := I.coaction
    letI := τ.action; letI := Z.coaction
    ∃ E : Hom ℂ A (Fin δ.dim → ℂ) I.V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) Z.V,
      ∀ (a : K) f,
        E (fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints I a f) =
          fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints Z
            (Q.cohomologicalFixedEnvelopingProjection C.ambientPoints C.leviPoints hc a) (E f) :=
  C.exists_ambientMultiplicityEquiv_leviMultiplicity_fixedEnveloping_of_grading
    hc D₀ hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Z δ τ ξ hδ hτ
    (C.normalizedLevi_grading_of_occurring_highestWeight Z param hχ τ ξ hτ hocc)

end ClassicalFPP.BottomLayerCartan
