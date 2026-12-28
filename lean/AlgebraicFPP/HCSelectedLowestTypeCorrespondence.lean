import ClassicalFPP.CompactCoordinateHomEquiv
import ClassicalFPP.LowestTypeShiftedNorm
import ClassicalFPP.SelectedBottomLayerBoundaryGrading
import ClassicalFPP.SelectedBottomLayerLinearEmbedding
import ClassicalFPP.Theorem23SelectedConstituent
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedBottomLayerBoundaryGrading
import AlgebraicFPP.HCSelectedBottomLayerLinearEmbedding
import AlgebraicFPP.HCTheorem23SelectedConstituent

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => Q.noncompactRadicalDegree
local notation "M" => Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R

/-- Recover a competing inducing module from the prescribed degree once
it occurs in that degree for the right induction and the selected source
retains it under the cohomology maps. -/
theorem ABPTV.CorrespondingLeviDatum.recoverInducing_of_nilradicalComparison
    {μ lambdaA : C.Weight} (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)
    (hI : Representations.IsSubquotient Z.inducing
      (Q.nilradicalCohomology C.leviPoints
        (Q.rightCohomologicalInduction Q.degree Z.inducing) R))
    (hc : ¬ Z.lowestType.Occurs ((Q.nilradicalCohomologyFunctor C.leviPoints R).obj
      (Representations.linearImage Z.realization.inclusion).quotientGK).coaction)
    (hk : ¬ Z.lowestType.Occurs ((Q.nilradicalCohomologyFunctor C.leviPoints R).obj
      (Representations.linearKernel Z.realization.quotient).asGK).coaction) :
    Representations.IsSubquotient Z.inducing (M) := by
  let τ := Z.lowestType
  let e : ULift.{u} (Fin τ.dim → ℂ) ≃ₗ[ℂ] (Fin τ.dim → ℂ) := ULift.moduleEquiv
  letI := τ.action
  letI := transport τ.action e
  letI : FiniteDimensional ℂ (ULift.{u} (Fin τ.dim → ℂ)) := Module.Finite.equiv e.symm
  have absent (Y : Representations.{u} Q.leviPair) (ha : ¬ τ.Occurs Y.coaction) :
      letI := Y.coaction
      ∀ t : TauCeti.Comodule.Hom ℂ B (ULift.{u} (Fin τ.dim → ℂ)) Y.V, t = 0 := by
    letI := Y.coaction
    refine fun t ↦ ?_
    let E := compactCoordinateHomEquiv τ.action Y.coaction
    apply E.injective
    rw [map_zero]
    by_contra hn
    exact ha ⟨E t, fun hz ↦ hn (TauCeti.Comodule.Hom.ext (LinearMap.congr_fun hz))⟩
  refine Q.nilradicalSubquotient_transfer C.leviPoints (U := ULift.{u} (Fin τ.dim → ℂ))
    C.levi_isLinearlyReductive Z.realization.inclusion Z.realization.quotient
    Z.realization.injective Z.realization.surjective R (absent _ hc) (absent _ hk)
    Z.irreducible ?_ hI
  letI := Z.inducing.coaction
  let E := compactCoordinateHomEquiv τ.action Z.inducing.coaction
  obtain ⟨t, ht⟩ := Z.lowest.1
  refine ⟨E.symm t, fun hz ↦ ht ?_⟩
  have hzero := E.symm.injective (hz.trans (map_zero E.symm).symm)
  exact congrArg TauCeti.Comodule.Hom.toLinearMap hzero

/-- The lowest-type part of the comparison for a prescribed irreducible
Levi subquotient of nilradical cohomology. All maps refer to a single
realization in normalized right cohomological induction. -/
structure HCSelectedLowestTypeComparison
    (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight) where
  realization : ABPTV.BottomLayerSubquotient Q L X
  isLowest : C.IsLeviLowest L τ ξ
  forward : ∀ σ η, C.IsLeviLowest L σ η →
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (η + C.noncompactShift) ∧
      D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ ∧
      (letI := σ.action; letI := L.coaction; letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
       Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin σ.dim → ℂ) L.V) ≤
         Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) X.obj.V))
  backward : ∀ δ η, D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ → D.IsHighestWeight δ η →
    ∃ σ ξ', C.IsLeviLowest L σ ξ' ∧ η = ξ' + C.noncompactShift

/-- Occurrence of the shifted compact types in the selected modules.
The forward comparison is restricted to the weights that can minimize
the Levi norm. -/
structure HCSelectedShiftedOccurrence
    (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight) where
  realization : ABPTV.BottomLayerSubquotient Q L X
  forward : ∀ σ η, σ.Occurs L.coaction → C.IsLeviHighestWeight σ η →
    C.leviCost η ≤ C.leviCost ξ →
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (η + C.noncompactShift) ∧
      δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ∧
      (letI := σ.action; letI := L.coaction; letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
       Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin σ.dim → ℂ) L.V) ≤
         Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) X.obj.V))
  backward : ∀ δ η, D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ → D.IsHighestWeight δ η →
    ∃ σ ζ, σ.Occurs L.coaction ∧ C.IsLeviHighestWeight σ ζ ∧ η = ζ + C.noncompactShift


/-- The inverse part of the shifted occurrence comparison follows from
the grading bound on the lowest types of the selected constituent. -/
def HCSelectedShiftedOccurrence.of_forward_and_grading_bound
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ μ : C.Weight)
    (S : ABPTV.BottomLayerSubquotient Q L X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs L.coaction)
    (hshift : μ = ξ + C.noncompactShift)
    (hforward : ∀ σ η, σ.Occurs L.coaction → C.IsLeviHighestWeight σ η →
      C.leviCost η ≤ C.leviCost ξ →
      ∃ δ : CompactType A₀, D.IsHighestWeight δ (η + C.noncompactShift) ∧
        δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ∧
        (letI := σ.action; letI := L.coaction; letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
         Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin σ.dim → ℂ) L.V) ≤
           Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) X.obj.V)))
    (hgrade : ∀ δ η, D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ → D.IsHighestWeight δ η →
      (η C.compactGrading).re ≤ (μ C.compactGrading).re) :
    HCSelectedShiftedOccurrence C X L τ ξ where
  realization := S
  forward := hforward
  backward := fun δ η hmin hδ ↦
    C.selected_highestWeight_inverse_of_prescribed_grading_bound_hc Eₐ Eₗ L S lam hχ τ ξ hτ hτocc
      μ hshift δ η hδ hmin.1 (hgrade δ η hmin hδ)

namespace HCSelectedLowestTypeComparison

variable {C X} {L : Representations.{u} Q.leviPair} {τ : LeviCompactType B} {ξ : C.Weight}
  {μ lambdaA : C.Weight}

/-- Once occurrence is established on the required shifted weights, the
equality of norm differences proves lowestness in both directions. For
the forward comparison it suffices to consider Levi weights of norm at
most the norm of the prescribed weight. -/
def of_shiftedOccurrence
    (W : HCSelectedShiftedOccurrence C X L τ ξ) (δ₀ : CompactType A₀)
    (hδ₀ : D.IsHighestWeight δ₀ (ξ + C.noncompactShift)) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ₀)
    (hL : L.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction) :
    HCSelectedLowestTypeComparison C X L τ ξ := by
  have hnorm (σ : LeviCompactType B) (η : C.Weight)
      (hσ : σ.Occurs L.coaction) (hη : C.IsLeviHighestWeight σ η) :=
    C.shifted_cost_sub_eq_levi_cost_sub L hL lam hχ τ σ ξ η hτ hη hocc hσ
  have hmin (σ : LeviCompactType B) (η : C.Weight)
      (hσ : σ.Occurs L.coaction) (hη : C.IsLeviHighestWeight σ η) :
      C.leviCost ξ ≤ C.leviCost η := by
    by_contra! hlt
    obtain ⟨δ, hδ, hd, _⟩ := W.forward σ η hσ hη hlt.le
    have he := C.compactType_cost_le_of_isLowest hlow hδ₀ hd hδ
    exact hlt.not_ge (sub_nonneg.mp ((sub_nonneg.mpr he).trans_eq (hnorm σ η hσ hη)))
  refine ⟨W.realization, ⟨hocc, hτ, hmin⟩, ?_, ?_⟩
  · intro σ η hση
    obtain ⟨hσ, hη, hmin'⟩ := hση
    have hle : C.leviCost η ≤ C.leviCost ξ := hmin' τ ξ hocc hτ
    obtain ⟨δ, hδ, hd, hm⟩ := W.forward σ η hσ hη hle
    have he : D.cost (η + C.noncompactShift) ≤ D.cost (ξ + C.noncompactShift) := by
      exact sub_nonpos.mp ((hnorm σ η hσ hη).trans_le (sub_nonpos.mpr hle))
    exact ⟨δ, hδ, ⟨hd, _, hδ, fun _ _ hf hζ ↦
      he.trans (C.compactType_cost_le_of_isLowest hlow hδ₀ hf hζ)⟩, hm⟩
  · intro δ η hδ hη
    obtain ⟨σ, ζ, hσ, hζ, rfl⟩ := W.backward δ η hδ hη
    have he := C.compactType_cost_le_of_isLowest hδ hη hlow.1 hδ₀
    have hle : C.leviCost ζ ≤ C.leviCost ξ := by
      exact sub_nonpos.mp ((hnorm σ ζ hσ hζ).symm.trans_le (sub_nonpos.mpr he))
    exact ⟨σ, ζ, ⟨hσ, hζ, fun γ ν hg hv ↦ hle.trans (hmin γ ν hg hv)⟩, rfl⟩

def toDatum (W : HCSelectedLowestTypeComparison C X L τ ξ)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (lam : Module.Dual ℂ Q.C.h) (hHC : L.IsHarishChandra) (hL : L.IsIrreducible)
    (hparam : Q.HasLeviInfinitesimalCharacter L lam)
    («hλ» : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact))
    (hshift : μ = ξ + C.noncompactShift) : ABPTV.CorrespondingLeviDatum C X μ lambdaA :=
  W.realization.toCorrespondingLeviDatum lam hHC hL hparam τ ξ W.isLowest «hλ»
    hshift (fun σ η hση ↦ by
      obtain ⟨δ, hδ, hlow, hm⟩ := W.forward σ η hση
      exact ⟨δ, hδ, hlow, W.realization.exists_isotypicEmbedding_of_multiplicity_le
        C Eₐ Eₗ lam hparam hHC δ σ η hδ hση.2.1 hση.1 hm⟩) W.backward

end HCSelectedLowestTypeComparison

end ClassicalFPP
