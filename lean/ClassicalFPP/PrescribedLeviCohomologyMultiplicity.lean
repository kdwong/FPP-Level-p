import ClassicalFPP.PrescribedLeviLowestCohomologySurvival
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness
import ClassicalFPP.NilradicalTopHighestVectors
import ClassicalFPP.SelectedCompactTypeHom

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["exists_topNilradicalCycleEvaluation_bijective_of_finrank_ge"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1200000

open CategoryTheory TauCeti.Comodule ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : HarishChandraAction P V)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => Q.noncompactRadicalDegree
local notation "Hₓ" => Q.nilradicalCohomology C.leviPoints X.toGKModule R


private theorem prescribedLeviCohomologyMultiplicity_subquotient_of_gradedExactness
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ : C.Weight)
    (hδ : D.IsHighestWeight δ μ)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hexact : ∀ a r : ℕ, a + r = R → r < R →
      letI := τ.action
      Q.GradedNilradicalMultiplicityExact C.leviPoints
        (restrictCompact Q.compactPairRestriction M) C.ambientPoints (Fin τ.dim → ℂ) a r) :
    letI := δ.action
    letI := M.coaction
    letI := τ.action
    let H := Q.nilradicalCohomology C.leviPoints M R
    letI := H.coaction
    ∃ W : Submodule ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V),
      ∃ q : W →ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) H.V, Function.Surjective q := by
  let Y := restrictCompact Q.compactPairRestriction M
  let H := Q.nilradicalCohomology C.leviPoints M R
  letI := δ.action
  letI := M.coaction
  letI := H.coaction
  letI := τ.action
  let T := P.compactTypePairLift C.ambientPoints δ
  obtain ⟨w, hw, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hδ
  let E := C.compactMultiplicityHighestVectorEquiv_pair M hredA δ μ w hw ⟨hcart, hpos⟩
  let F := E.symm.trans (C.compactLiftHomEquiv δ M)
  let U := Fin τ.dim → ℂ
  let d := Q.nilradicalMultiplicityDifferential C.leviPoints Y (U := U)
  let L := Q.nilradicalMultiplicityFiltration C.leviPoints Y (U := U)
  let Z := L R R ⊓ LinearMap.ker (d R)
  have htop : ∃ j : Z →ₗ[ℂ] C.compactHighestVectorSpacePair M μ, Function.Injective j := by
    have h := C.exists_compactHighestVectorMap_of_topNilradicalCycles_pair M τ ξ hτ
    rw [← hshift] at h
    have transfer (n : ℕ) (hn : n = R)
        (hnj : ∃ j : ↥(L n R ⊓ LinearMap.ker (d n)) →ₗ[ℂ]
          C.compactHighestVectorSpacePair M μ, Function.Injective j) :
        ∃ j : Z →ₗ[ℂ] C.compactHighestVectorSpacePair M μ, Function.Injective j := by
      subst n
      exact hnj
    exact transfer (0 + R) (Nat.zero_add R) h
  obtain ⟨j, hj⟩ := htop
  let q := (Q.nilradicalMultiplicityCycleClass C.leviPoints Y (U := U) R).comp
    (Submodule.inclusion (inf_le_right : Z ≤ LinearMap.ker (d R)))
  have hq : Function.Surjective q :=
    Q.nilradicalTopMultiplicityCycleClass_surjective C.leviPoints Y hredB C.ambientPoints R
      hexact
  let i := F.toLinearMap.comp j
  let a := LinearEquiv.ofInjective i (F.injective.comp hj)
  exact ⟨i.range, q.comp a.symm.toLinearMap, hq.comp a.symm.surjective⟩

/-- At a weight satisfying the lower cost bound, the prescribed Levi
multiplicity in transverse cohomology is a quotient of a subspace of
the ambient compact multiplicity. -/
theorem prescribedLeviCohomologyMultiplicity_subquotient_of_pairCostBound
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := δ.action
    letI := M.coaction
    letI := τ.action
    let H := Q.nilradicalCohomology C.leviPoints M R
    letI := H.coaction
    ∃ W : Submodule ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V),
      ∃ q : W →ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) H.V, Function.Surjective q := by
  exact C.prescribedLeviCohomologyMultiplicity_subquotient_of_gradedExactness
    M hredA hredB δ μ hδ τ ξ hτ hshift
    (fun a r _ hr ↦ C.prescribedLevi_gradedExactness_below_top_of_pairCostBound M hredA hredB
      μ lambdaA hbound «hλ» hcontains τ ξ hτ hshift a r hr)

theorem prescribedLeviCohomologyMultiplicity_subquotient_of_pairGradingBound
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re)
    (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := δ.action
    letI := M.coaction
    letI := τ.action
    let H := Q.nilradicalCohomology C.leviPoints M R
    letI := H.coaction
    ∃ W : Submodule ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V),
      ∃ q : W →ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) H.V, Function.Surjective q := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hvH, hvN⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hδ
  have hμdom := C.compactHighest_coroot_nonneg T.action μ hv hvH hvN
  exact C.prescribedLeviCohomologyMultiplicity_subquotient_of_gradedExactness
    M hredA hredB δ μ hδ τ ξ hτ hshift
    (fun a r _ hr ↦ C.prescribedLevi_gradedExactness_below_top_of_pairGradingBound M hredA hredB
      μ lambdaA hbound hμdom «hλ» hcontains τ ξ hτ hshift a r hr)

private theorem not_occurs_of_multiplicity_subquotient
    (M : GKModule.{u} P.pairCoordinates) (δ : CompactType A₀)
    (τ : LeviCompactType B) (habs : ¬ δ.Occurs M.coaction)
    (hsub : letI := δ.action
            letI := M.coaction
            letI := τ.action
            let H := Q.nilradicalCohomology C.leviPoints M R
            letI := H.coaction
            ∃ W : Submodule ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V),
              ∃ q : W →ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) H.V, Function.Surjective q) :
    ¬ τ.Occurs (Q.nilradicalCohomology C.leviPoints M R).coaction := by
  let _ := δ.action
  let _ := M.coaction
  let _ := τ.action
  let _ := (Q.nilradicalCohomology C.leviPoints M R).coaction
  obtain ⟨W, q, hq⟩ := hsub
  rintro ⟨f, hf⟩
  obtain ⟨w, rfl⟩ := hq f
  have hw : w.val.toLinearMap = 0 := by
    by_contra hn
    exact habs ⟨w.val, hn⟩
  have hw' : w = 0 := Subtype.ext (Hom.ext (LinearMap.congr_fun hw))
  exact hf (congrArg Hom.toLinearMap ((congrArg q hw').trans q.map_zero))
/-- Absence of the ambient compact type implies absence of the prescribed
compact Levi type in transverse cohomology under the lower cost bound. -/
theorem prescribedLeviCohomology_not_occurs_of_pairCostBound
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (habs : ¬ δ.Occurs M.coaction) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    ¬ τ.Occurs (Q.nilradicalCohomology C.leviPoints M R).coaction := by
  exact C.not_occurs_of_multiplicity_subquotient M δ τ habs
    (C.prescribedLeviCohomologyMultiplicity_subquotient_of_pairCostBound
      M hredA hredB δ μ lambdaA hbound hδ «hλ» hcontains τ ξ hτ hshift)


/-- If the prescribed ambient compact type is absent, the grading bound
excludes the prescribed Levi type in the transverse cohomology. -/
theorem prescribedLeviCohomology_not_occurs_of_pairGradingBound
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re)
    (habs : ¬ δ.Occurs M.coaction) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    ¬ τ.Occurs (Q.nilradicalCohomology C.leviPoints M R).coaction := by
  exact C.not_occurs_of_multiplicity_subquotient M δ τ habs
    (C.prescribedLeviCohomologyMultiplicity_subquotient_of_pairGradingBound
      M hredA hredB δ μ lambdaA hbound hδ «hλ» hcontains τ ξ hτ hshift)


/-- In the prescribed transverse degree the Levi multiplicity is bounded
by the multiplicity of the ambient lowest type. -/
theorem prescribedLeviCohomologyMultiplicity_finite_and_le_of_costBound
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs X.compactAction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := δ.action
    letI := X.compactAction
    letI := τ.action
    letI := (Hₓ).coaction
    Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ∧
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ≤
        Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) V) := by
  letI := δ.action
  letI := X.compactAction
  letI := τ.action
  letI := (Hₓ).coaction
  have hsubFinite := C.prescribedLeviCohomologyMultiplicity_subquotient_of_pairCostBound
    X.toGKModule hredA hredB δ μ lambdaA hbound hδ «hλ» hcontains τ ξ hτ hshift
  obtain ⟨W, q, hq⟩ := hsubFinite
  let _ := X.toGKModule.coaction
  letI : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) X.toGKModule.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.toGKModule.V) :=
    X.admissible δ.dim δ.action δ.simple
  letI : Module.Finite ℂ W := Module.Finite.of_injective W.subtype Subtype.val_injective
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) := Module.Finite.of_surjective q hq
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_surjective hq).trans
    (LinearMap.finrank_le_finrank_of_injective (f := W.subtype) Subtype.val_injective)⟩

theorem prescribedLeviCohomologyMultiplicity_finite_and_le
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := δ.action
    letI := X.compactAction
    letI := τ.action
    letI := (Hₓ).coaction
    Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ∧
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) ≤
        Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) V) :=
  C.prescribedLeviCohomologyMultiplicity_finite_and_le_of_costBound X hredA hredB δ μ lambdaA
    (fun _ _ ↦ C.compactType_cost_le_of_isLowest hlow hδ)
    hδ «hλ» hcontains τ ξ hτ hshift

/-- If the ambient compact type is absent and all occurring compact types
satisfy the same cost bound, the prescribed Levi type is absent in the
nilradical cohomology in the transverse degree. -/
theorem prescribedLeviCohomology_not_occurs_of_costBound
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs X.compactAction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (habs : ¬ δ.Occurs X.compactAction) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    ¬ τ.Occurs (Hₓ).coaction :=
  C.prescribedLeviCohomology_not_occurs_of_pairCostBound X.toGKModule hredA hredB δ μ lambdaA
    hbound habs hδ «hλ» hcontains τ ξ hτ hshift

/-- Multiplicity one of the ambient lowest type implies multiplicity one
of the prescribed compact Levi type in nilradical cohomology. -/
theorem prescribedLeviCohomologyMultiplicity_eq_one
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hδ₁ : letI := δ.action; letI := X.compactAction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) V) = 1)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := τ.action
    letI := (Hₓ).coaction
    Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Hₓ).V) = 1 := by
  letI := τ.action
  letI := (Hₓ).coaction
  letI := δ.action
  letI := X.compactAction
  have hfiniteOrder := C.prescribedLeviCohomologyMultiplicity_finite_and_le
    X hredA hredB δ μ lambdaA
    hlow hδ «hλ» hcontains τ ξ hτ hshift
  obtain ⟨hfinite, hle⟩ := hfiniteOrder
  rw [hδ₁] at hle
  have hsurvival :=
    C.exists_prescribedLeviType_in_nilradicalCohomology_of_lowest X hredA hredB δ μ lambdaA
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


private theorem prescribedLeviCohomology_not_occurs_above_of_bounds
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (μ lambdaA : C.Weight)
    (hbound : (∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ) ∨
      (∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
        D.IsHighestWeight σ γ → (μ C.compactGrading).re < (γ C.compactGrading).re))
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) (n : ℕ) (hn : R < n) :
    ¬ τ.Occurs (Q.nilradicalCohomology C.leviPoints M n).coaction := by
  let hC := C.ambientPoints
  let hB := C.leviPoints
  let Y := restrictCompact Q.compactPairRestriction M
  let U := Fin τ.dim → ℂ
  letI := τ.action
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    have hExact (a r : ℕ) (he : a + r = n + 1) (hr : r ≤ R) :
        Q.GradedNilradicalMultiplicityExact hB Y hC U a r := by
      apply Q.gradedNilradicalMultiplicityExact_of_thresholdQuotients hB Y hC hredB a r
      intro s
      letI := Q.transverseExteriorDualCoaction hB hC r
      let W := Q.transverseExteriorDualSpectralSubcomodule hB hC r {z : ℂ | s ≤ z.re}
      letI := W.instComodule
      let H := Q.transverseExteriorDualHigherSubmodule hB hC r s
      letI := Q.transverseExteriorDualGradeCoaction hB hC r s
      rcases hbound with hbound | hbound
      · exact C.compactNilradicalTensorMultiplicityExact_of_pairCostBound_offBoundary M hredA hredB
          μ ξ lambdaA hbound τ hτ hshift «hλ» hq a r (Or.inr (by omega)) W.subtype
          (RationalComodule.quotientMap H) Subtype.val_injective H.toSubmodule.mkQ_surjective
      · exact C.compactNilradicalTensorMultiplicityExact_of_pairGradingBound M hredA hredB
          μ ξ lambdaA hbound τ hτ hshift «hλ» hq a r W.subtype
          (RationalComodule.quotientMap H) Subtype.val_injective H.toSubmodule.mkQ_surjective
    let _ := (Q.nilradicalCohomology C.leviPoints M (n + 1)).coaction
    rintro ⟨m, hm⟩
    have hclassSurjective := Q.nilradicalMultiplicityCycleClass_surjective hB Y hredB (n + 1) m
    obtain ⟨f, hf⟩ := hclassSurjective
    have hclassAbove := Q.nilradicalMultiplicityCycle_mem_range_above_transverse_of_exact
      hB Y hC hredB n hn hExact f.val f.property
    obtain ⟨g, hg⟩ := hclassAbove
    have hz := Q.nilradicalMultiplicityCycleClass_eq_zero_of_boundary hB Y n f g hg.symm
    exact hm (congrArg Hom.toLinearMap (hf.symm.trans hz))

/-- Above the transverse degree, the prescribed compact Levi type is
absent from the full nilradical cohomology under the lower compact cost
bound. -/
theorem prescribedLeviCohomology_not_occurs_above_of_pairCostBound
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) (n : ℕ) (hn : R < n) :
    ¬ τ.Occurs (Q.nilradicalCohomology C.leviPoints M n).coaction :=
  C.prescribedLeviCohomology_not_occurs_above_of_bounds M hredA hredB μ lambdaA
    (Or.inl hbound) «hλ» hq τ ξ hτ hshift n hn

/-- Above the transverse degree, a strict ambient grading bound excludes
the prescribed compact Levi type from the full nilradical cohomology. -/
theorem prescribedLeviCohomology_not_occurs_above_of_pairGradingBound
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re < (γ C.compactGrading).re)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) (n : ℕ) (hn : R < n) :
    ¬ τ.Occurs (Q.nilradicalCohomology C.leviPoints M n).coaction :=
  C.prescribedLeviCohomology_not_occurs_above_of_bounds M hredA hredB μ lambdaA
    (Or.inr hbound) «hλ» hq τ ξ hτ hshift n hn

/-- If the top cohomology has at least the full ambient highest-weight
multiplicity, the top cycles identify both spaces. The highest-vector map
is the actual determinant evaluation, as needed for passage to submodules. -/
theorem exists_topNilradicalCycleEvaluation_bijective_of_finrank_ge
    (M : GKModule.{u} P.pairCoordinates)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ «λ» : C.Weight) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re)
    (hfinite : letI := M.coaction; letI := δ.action
      Module.Finite ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V))
    (hm : letI := M.coaction; letI := δ.action; letI := τ.action
      letI := (Q.nilradicalCohomology C.leviPoints M R).coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V) ≤
        Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) (Q.nilradicalCohomology C.leviPoints M R).V)) :
    letI := τ.action
    let Y := restrictCompact Q.compactPairRestriction M
    let F := Q.nilradicalMultiplicityFiltration C.leviPoints Y (U := Fin τ.dim → ℂ)
    let d := Q.nilradicalMultiplicityDifferential C.leviPoints Y (U := Fin τ.dim → ℂ)
    let Z := F (0 + R) R ⊓ LinearMap.ker (d (0 + R))
    let N := P.k.comap Q.u.incl
    ∃ (v : Fin τ.dim → ℂ) (t : ⋀[ℂ]^R (Q.u ⧸ N.toSubmodule))
      (f : Z →ₗ[ℂ] C.compactHighestVectorSpacePair M μ),
      Function.Bijective f ∧
      (∀ z, (f z : M.V) =
        mixedCochainRestriction N.incl.toLinearMap Q.transverseRadicalSection 0 R
          (Q.nilradicalCochainEval C.leviPoints Y (0 + R) (z.val v)) 0 t) ∧
      Function.Bijective ((Q.nilradicalMultiplicityCycleClass C.leviPoints Y
        (U := Fin τ.dim → ℂ) (0 + R)).comp
          (Submodule.inclusion (inf_le_right : Z ≤ LinearMap.ker (d (0 + R))))) := by
  let Y := restrictCompact Q.compactPairRestriction M
  let H := Q.nilradicalCohomology C.leviPoints M (0 + R)
  letI := δ.action
  letI := τ.action
  letI := M.coaction
  letI := H.coaction
  letI : Module.Finite ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V) := hfinite
  let U := Fin τ.dim → ℂ
  have hdim (n : ℕ) (hn : n = R) :
      let H' := Q.nilradicalCohomology C.leviPoints M n
      letI := H'.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) M.V) ≤ Module.finrank ℂ (Hom ℂ B U H'.V) := by
    subst n
    exact hm
  let F := Q.nilradicalMultiplicityFiltration C.leviPoints Y (U := U)
  let d := Q.nilradicalMultiplicityDifferential C.leviPoints Y (U := U)
  let Z := F (0 + R) R ⊓ LinearMap.ker (d (0 + R))
  have h := C.exists_compactHighestVectorMap_of_topNilradicalCycles_pair_with_evaluation M τ ξ hτ
  rw [← hshift] at h
  obtain ⟨v, t, f, hf, hfe⟩ := h
  let q := (Q.nilradicalMultiplicityCycleClass C.leviPoints Y (U := U) (0 + R)).comp
    (Submodule.inclusion (inf_le_right : Z ≤ LinearMap.ker (d (0 + R))))
  let T := P.compactTypePairLift C.ambientPoints δ
  let u : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv u.symm
  obtain ⟨w, hw, hwH, hwN⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hδ
  have hdom := C.compactHighest_coroot_nonneg T.action μ hw hwH hwN
  have hex := C.prescribedLevi_gradedExactness_below_top_of_pairGradingBound M hredA hredB
    μ «λ» hbound hdom «hλ» hq τ ξ hτ hshift
  have hsurj (n : ℕ) (hn : n = R) :
      Function.Surjective ((Q.nilradicalMultiplicityCycleClass C.leviPoints Y (U := U) n).comp
        (Submodule.inclusion (inf_le_right : F n R ⊓ (d n).ker ≤ (d n).ker))) := by
    subst n
    exact Q.nilradicalTopMultiplicityCycleClass_surjective C.leviPoints Y hredB C.ambientPoints R
      (fun a r _ hr ↦ hex a r hr)
  have hqs : Function.Surjective q := hsurj _ (Nat.zero_add R)
  let e := C.compactMultiplicityHighestVectorEquiv_pair M hredA δ μ w hw ⟨hwH, hwN⟩
  let m := (C.compactLiftHomEquiv δ M).symm.trans e
  letI : FiniteDimensional ℂ (C.compactHighestVectorSpacePair M μ) :=
    Module.Finite.of_surjective m.toLinearMap m.surjective
  letI : AddCommGroup Z := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) H.V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ Z := Module.Finite.of_injective f hf
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) H.V) := Module.Finite.of_surjective q hqs
  have he := m.finrank_eq.symm.le.trans (hdim _ (Nat.zero_add R))
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hge := LinearMap.finrank_le_finrank_of_surjective hqs
  have hf' : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle (he.trans hge))).mp hf
  have hq' : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (hle.trans he) hge)).mpr hqs
  exact ⟨v, t, f, ⟨hf, hf'⟩, hfe, ⟨hq', hqs⟩⟩

end ClassicalFPP.BottomLayerCartan
