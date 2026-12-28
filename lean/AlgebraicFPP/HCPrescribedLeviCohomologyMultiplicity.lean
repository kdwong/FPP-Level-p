import ClassicalFPP.PrescribedLeviCohomologyMultiplicity
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCPrescribedLeviLowestCohomologySurvival

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["exists_topNilradicalCycleEvaluation_bijective_of_finrank_ge"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1200000

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => Q.noncompactRadicalDegree
local notation "Hₓ" => Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R


/-- In the prescribed transverse degree the Levi multiplicity is bounded
by the multiplicity of the ambient lowest type. -/
theorem prescribedLeviCohomologyMultiplicity_finite_and_le_of_costBound_hc
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := δ.action
    letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI := τ.action
    letI := (Hₓ).coaction
    Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ∧
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ≤
        Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) := by
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := τ.action
  letI := (Hₓ).coaction
  have hsubFinite := C.prescribedLeviCohomologyMultiplicity_subquotient_of_pairCostBound
    (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) hredA hredB δ μ lambdaA hbound hδ «hλ» hcontains τ ξ hτ hshift
  obtain ⟨W, q, hq⟩ := hsubFinite
  let _ := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ A (Fin δ.dim → ℂ) (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).V) :=
    (ABPTV.admissible (P := P) ρX X) δ.dim δ.action δ.simple
  letI : Module.Finite ℂ W := Module.Finite.of_injective W.subtype Subtype.val_injective
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) := Module.Finite.of_surjective q hq
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_surjective hq).trans
    (LinearMap.finrank_le_finrank_of_injective (f := W.subtype) Subtype.val_injective)⟩

theorem prescribedLeviCohomologyMultiplicity_finite_and_le_hc
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := δ.action
    letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI := τ.action
    letI := (Hₓ).coaction
    Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ∧
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ≤
        Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) :=
  C.prescribedLeviCohomologyMultiplicity_finite_and_le_of_costBound_hc X hredA hredB δ μ lambdaA
    (fun _ _ ↦ C.compactType_cost_le_of_isLowest hlow hδ)
    hδ «hλ» hcontains τ ξ hτ hshift

/-- If the ambient compact type is absent and all occurring compact types
satisfy the same cost bound, the prescribed Levi type is absent in the
nilradical cohomology in the transverse degree. -/
theorem prescribedLeviCohomology_not_occurs_of_costBound_hc
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (habs : ¬ δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    ¬ τ.Occurs (Hₓ).coaction :=
  C.prescribedLeviCohomology_not_occurs_of_pairCostBound (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) hredA hredB δ μ lambdaA
    hbound habs hδ «hλ» hcontains τ ξ hτ hshift

/-- Multiplicity one of the ambient lowest type implies multiplicity one
of the prescribed compact Levi type in nilradical cohomology. -/
theorem prescribedLeviCohomologyMultiplicity_eq_one_hc
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hδ₁ : letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) = 1)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := τ.action
    letI := (Hₓ).coaction
    Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) = 1 := by
  letI := τ.action
  letI := (Hₓ).coaction
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  have hfiniteOrder := C.prescribedLeviCohomologyMultiplicity_finite_and_le_hc
    X hredA hredB δ μ lambdaA
    hlow hδ «hλ» hcontains τ ξ hτ hshift
  obtain ⟨hfinite, hle⟩ := hfiniteOrder
  rw [hδ₁] at hle
  have hsurvival :=
    C.exists_prescribedLeviType_in_nilradicalCohomology_of_lowest_hc X hredA hredB δ μ lambdaA
      hlow hδ «hλ» hcontains
  obtain ⟨σ, η, hσ, hshift', _, hocc⟩ := hsurvival
  have he : ξ = η := add_right_cancel (hshift.symm.trans hshift')
  have hocc' : τ.Occurs (Hₓ).coaction :=
    C.leviType_occurs_of_same_highestWeight (Hₓ) τ σ η (he ▸ hτ) hσ hocc
  letI := hfinite
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨f, hf⟩ := hocc'
  have hpos : 0 < Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, fun h ↦ hf (congrArg Hom.toLinearMap h)⟩
  omega


end ClassicalFPP.BottomLayerCartan
