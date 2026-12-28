import ClassicalFPP.ProjectedRelativeInducingType
import ClassicalFPP.RationalCompactMultiplicityPositive
import ClassicalFPP.RightInductionInverseFilteredCounit
import ClassicalFPP.SelectedProjectedLowestType
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCProjectedRelativeInducingType
import AlgebraicFPP.HCSelectedBottomLayerBoundaryGrading
import AlgebraicFPP.HCSelectedBottomLayerRealization
import AlgebraicFPP.HCRightInductionInverseFilteredCounit
import AlgebraicFPP.HCTranslatedLowestSubquotient

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1100000

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

open SectionFour

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (h : C.ContainsLambdaAParabolic a)

local notation "C₁" => C.projectedParameterCompactStabilizer a
local notation "hNonzero" => C.ne_zero_of_containsLambdaAParabolic a h
local notation "hc" => C.projectedParameterCompactStabilizer_connected a
local notation "hPoints" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
local notation "Q₁" => C.projectedParameterParabolic a ha hNonzero
local notation "N" => C.projectedNestedParabolic a ha hNonzero h hPoints hc
local notation "R" => (N).relative
local notation:max "U" Z:arg => ((R).rightInductionFunctor Q.levi_preservesBracket (R).degree).obj Z
local notation "Cfine" => C.projectedParameterBottomLayerCartan a ha hNonzero hPoints hc

set_option maxHeartbeats 3000000 in
/-- The prescribed coarse irreducible module is a subquotient of the
relative induction of a fine inducing module for the same ambient
constituent. Its identification uses recovery in the actual
nilradical cohomology of the ambient constituent. -/
theorem prescribedLevi_isSubquotient_projectedRelative_of_lowest_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (μ ξ : C.Weight) (τ : LeviCompactType B)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (hsub : Representations.IsSubquotient L
      (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (hocc : τ.Occurs L.coaction) (k : ℕ) (hk : k + 1 = Q.degree) :
    ∃ Z : Representations.{u} (Q₁).leviPair,
      Z.IsHarishChandra ∧ Z.IsIrreducible ∧ Nonempty (ABPTV.BottomLayerSubquotient Q₁ Z X) ∧
        Representations.IsSubquotient L (U Z) ∧
        ∀ (σ : LeviCompactType B) (ζ : C.Weight),
          σ.Occurs L.coaction → C.IsLeviHighestWeight σ ζ →
            0 ≤ D.weightForm (ζ - ξ) (a - Q.rhoU.comp C.includeCompact) ∧
            (∀ ν : C.Weight, C.IsLeviLambdaAInSomePositiveSystem ζ ν →
              let «λ» := a - Q.rhoU.comp C.includeCompact
              D.weightForm «λ» «λ» ≤ D.weightForm ν ν ∧
                (D.weightForm ν ν = D.weightForm «λ» «λ» → ν = «λ»)) ∧
            (D.weightForm (ζ - ξ) (a - Q.rhoU.comp C.includeCompact) = 0 →
              (letI := σ.action
                ∃ v : Fin σ.dim → ℂ, v ≠ 0 ∧ ∀ T : D.h,
                  (Q₁).leviPair.inclusion ((Cfine).tangent T) ∈ (Q₁).leviCenter →
                  RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T) v = ξ T • v) ∧
              ∃ σ₁ : LeviCompactType C₁, σ₁.Occurs Z.coaction ∧
                (Cfine).IsLeviHighestWeight σ₁ (ζ - ((Cfine).noncompactShift - C.noncompactShift)) ∧
                ∃ ξ₀ : (Cfine).Weight, μ = ξ₀ + (Cfine).noncompactShift ∧
                  (∃ τ₀ : LeviCompactType C₁, τ₀.Occurs Z.coaction ∧ (Cfine).IsLeviHighestWeight τ₀ ξ₀) ∧
                  (C.leviCost ζ - C.leviCost ξ =
                    (Cfine).leviCost (ζ - ((Cfine).noncompactShift - C.noncompactShift)) -
                      (Cfine).leviCost ξ₀) ∧
                  ((Cfine).IsLeviLambdaAInSomePositiveSystem
                    (ζ - ((Cfine).noncompactShift - C.noncompactShift))
                    (a - (Q₁).rhoU.comp (Cfine).includeCompact) →
                    C.IsLeviLambdaAInSomePositiveSystem ζ (a - Q.rhoU.comp C.includeCompact))) ∧
            (∀ T : D.h, (Q₁).leviPair.inclusion ((Cfine).tangent T) ∈ (Q₁).leviCenter →
              (∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re ≤ 0) →
              (N).PreservesRelativeGradingSigns
                (NestedNormalizedParabolicData.compactCartanElementInOuterLevi C T : Q.l) →
                (ξ T).re ≤ (ζ T).re) ∧
            ∀ ε : ℝ, 0 < ε → (N).HasRelativeGradingGap ε →
              (∀ α : D.h.root, (α.1 D.positiveElement).re < 0 →
                (α.1 (Cfine).compactGrading).re = 0 ∨ (α.1 (Cfine).compactGrading).re ≤ -ε) →
              let «λ» := a - Q.rhoU.comp C.includeCompact
              let d := ξ + 2 • C.leviRhoCompact - «λ»
              let d₀ := μ + 2 • D.rho - a - (Q₁).rhoU.comp (Cfine).includeCompact
              C.leviCost ζ ≤ C.leviCost ξ →
                (D.weightForm d d < 2 * ε ∨ D.weightForm d₀ d₀ < 2 * ε) →
                D.weightForm (ζ - ξ) «λ» = 0 := by
  have hfactor := C.exists_projectedRelativeInducingSubquotient_of_lowest_hc a ha h hX δ μ ξ τ
    hlow hδ «hλ» hτ hshift
  refine hfactor.elim ?_
  rintro Z ⟨hZHC, hZ, S₁, ξ₀, hshift₀, hsc, ⟨lam₀, τ₀, hχ₀, hτ₀, hocc₀⟩,
      Y, hYHC, hY, hτY, hYsub, ⟨S₂⟩⟩
  have hψ := C.exists_infinitesimalCharacter_of_leviIrreducible Y hY
  have hparam := Q.exists_leviInfinitesimalParameter Y hψ.choose hψ.choose_spec
  let lamY := hparam.choose
  have hχY := hparam.choose_spec
  have hYcoh := C.inducing_subquotient_of_selectedNilradical_hc X μ a δ hδ hlow.1 «hλ» h
    Y hY S₂ lamY hχY τ ξ hτ hτY hshift (Y.admissible hYHC _ _ τ.simple) k hk
  let Eₐ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.ambientPoints C.ambient_isLinearlyReductive)
  let Eₗ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.leviPoints C.levi_isLinearlyReductive)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hselectionUnique := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    hX δ μ a hlow hδ «hλ» h L lam hχ hL hsub τ ξ hτ hshift hocc
  let e := Classical.choice (hselectionUnique.2.2.1 Y hY hYcoh hτY)
  refine hYsub.elim ?_
  rintro T ⟨i, q, hi, hq⟩
  have hLU : Representations.IsSubquotient L (U Z) :=
    ⟨T, i, q ≫ e.inv, hi, (surjective_of_epi e.inv).comp hq⟩
  have hs := C.projectedParameterRadical_split a ha hNonzero h
  have hu : Q.u ≤ (Q₁).u := by
    change Q.u.toSubmodule ≤ (Q₁).u.toSubmodule
    rw [hs]
    exact le_sup_left
  refine ⟨Z, hZHC, hZ, S₁, hLU, fun σ ζ hσ hζ ↦ ?_⟩
  have hg := (N).relativeSubquotient_highestWeight_grading_bound Cfine C hu hs Z L (R).degree hLU
    μ ξ₀ ξ ζ hshift₀ hshift hsc σ hσ hζ
  have hreal := C.isRealWeight_sub_of_occurring_leviHighestWeights L hL τ σ ξ ζ hτ hζ hocc hσ
  have ha₀ : 0 ≤ D.weightForm a (ζ - ξ) := by
    rw [C.projectedParameterCompactGrading_weightForm a (ζ - ξ) hreal, LinearMap.sub_apply, Complex.sub_re]
    exact sub_nonneg.mpr hg
  have hρ := C.weightForm_sub_rhoU_eq_zero_of_occurring_leviHighestWeights
    L hL lam hχ τ σ ξ ζ hτ hζ hocc hσ
  have hΔ : 0 ≤ D.weightForm (ζ - ξ) (a - Q.rhoU.comp C.includeCompact) := by
    rw [map_sub, hρ, sub_zero, D.symmetric.eq (ζ - ξ) a]
    exact ha₀
  refine ⟨hΔ, fun ν hν ↦ C.leviProjectedNorm_le_of_weightForm_nonneg_in_somePositiveSystem
    ξ ζ _ ν (C.isLeviLambdaA_of_weightShift μ ξ a «hλ» h hshift) hν hΔ, ?_, ?_, ?_⟩
  · intro hz
    rw [map_sub, hρ, sub_zero, D.symmetric.eq (ζ - ξ) a,
      C.projectedParameterCompactGrading_weightForm a (ζ - ξ) hreal, LinearMap.sub_apply, Complex.sub_re] at hz
    have heq := sub_eq_zero.mp hz
    let ζ₀ := ζ - ((Cfine).noncompactShift - C.noncompactShift)
    have hfine := (N).relativeSubquotient_hasFineHighestWeight_at_gradingEquality Cfine C hu hs
      Z L (R).degree hLU σ hσ ζ hζ μ ξ₀ ξ hshift₀ hshift hsc heq
    have htype := (Cfine).exists_occurring_leviType_of_highest Z ζ₀ hfine
    let σ₀ := htype.choose
    have hσ₀occ := htype.choose_spec.1
    have hσ₀ := htype.choose_spec.2
    have hs₀ : ζ₀ + (Cfine).noncompactShift = ζ + C.noncompactShift := by
      dsimp [ζ₀]
      abel
    refine ⟨(N).relativeSubquotient_prescribedWeight_on_fineCenter_at_gradingEquality Cfine C hu hs
        Z L (R).degree hLU σ hσ ζ hζ μ ξ₀ ξ hshift₀ hshift lam₀ hχ₀ τ₀ hτ₀ hocc₀ heq,
      σ₀, hσ₀occ, hσ₀, ξ₀, hshift₀, ⟨τ₀, hocc₀, hτ₀⟩, ?_, ?_⟩
    · have hcost := C.shifted_cost_sub_eq_levi_cost_sub L hL lam hχ τ σ ξ ζ hτ hζ hocc hσ
      have hcost₀ := (Cfine).shifted_cost_sub_eq_levi_cost_sub Z hZ lam₀ hχ₀ τ₀ σ₀ ξ₀ ζ₀
        hτ₀ hσ₀ hocc₀ hσ₀occ
      rw [← hshift] at hcost
      rw [← hshift₀, hs₀] at hcost₀
      exact hcost.symm.trans hcost₀
    · exact C.coarseLeviLambdaA_of_projectedLeviLambdaA a ha h ζ ζ₀ hs₀
  · intro T hT hdom hsign
    exact (N).relativeSubquotient_highestWeight_bound_of_preservesRelativeGradingSigns Cfine C hu hs
      Z L (R).degree hLU σ hσ ζ hζ μ ξ₀ ξ hshift₀ hshift lam₀ hχ₀ τ₀ hτ₀ hocc₀ T hT hdom hsign
  · intro ε hε hgap hroots «λ» d d₀ hcost hresidual
    have hpair : D.weightForm (ζ - ξ) «λ» =
        (ζ (Cfine).compactGrading).re - (ξ (Cfine).compactGrading).re := by
      change D.weightForm (ζ - ξ) (a - Q.rhoU.comp C.includeCompact) = _
      rw [map_sub, hρ, sub_zero, D.symmetric.eq (ζ - ξ) a,
        C.projectedParameterCompactGrading_weightForm a (ζ - ξ) hreal,
        LinearMap.sub_apply, Complex.sub_re]
      rfl
    rw [hpair]
    rcases (N).relativeSubquotient_highestWeight_grading_gap Cfine C hu hs
      Z L (R).degree hLU σ hσ ζ hζ μ ξ₀ ξ hshift₀ hshift hsc ε hε hgap hroots with he | he
    · exact he
    · let ω := (Q₁).rhoU.comp (Cfine).includeCompact
      let w := Q.rhoU.comp C.includeCompact
      have hbound : ∃ r : C.Weight, ε ≤ D.weightForm (ζ - ξ) r ∧
          D.weightForm (ξ + 2 • C.leviRhoCompact - r) (ξ + 2 • C.leviRhoCompact - r) <
            2 * ε := by
        rcases hresidual with hd | hd₀
        · exact ⟨«λ», by rw [hpair]; exact he, hd⟩
        · let r := a + ω - 2 • w
          have hdir := C.exists_projectedRadicalRho_direction a ha h
          let T := hdir.choose
          have ht := hdir.choose_spec
          have heval := ht.2.2.2
          have hmono := (N).relativeSubquotient_highestWeight_bound_of_preservesRelativeGradingSigns
            Cfine C hu hs Z L (R).degree hLU σ hσ ζ hζ μ ξ₀ ξ hshift₀ hshift
            lam₀ hχ₀ τ₀ hτ₀ hocc₀ T ht.1 ht.2.1 ht.2.2.1
          have hω : 0 ≤ D.weightForm (ζ - ξ) ω := by
            rw [D.symmetric.eq (ζ - ξ) ω, heval _ hreal, LinearMap.sub_apply, Complex.sub_re]
            exact sub_nonneg.mpr hmono
          have hr : D.weightForm (ζ - ξ) r = D.weightForm (ζ - ξ) «λ» + D.weightForm (ζ - ξ) ω := by
            let l := D.weightForm (ζ - ξ)
            have hl : l w = 0 := hρ
            change l (a + ω - 2 • w) = l (a - w) + l ω
            simp only [two_nsmul, map_add, map_sub, hl, add_zero, sub_zero]
          have hres : ξ + 2 • C.leviRhoCompact - r = d₀ := by
            rw [C.shifted_compact_weight_eq μ ξ hshift]
            change μ + 2 • D.rho - 2 • w - (a + ω - 2 • w) = μ + 2 • D.rho - a - ω
            abel
          exact ⟨r, by rw [hr, hpair]; exact he.trans (le_add_of_nonneg_right hω),
            by simpa only [hres] using hd₀⟩
      refine hbound.elim ?_
      rintro r ⟨hcross, hsmall⟩
      have hnorm := C.leviCost_sub_eq_grading_add_residual ξ ζ r
      have hnonneg : 0 ≤ D.weightForm (ζ + 2 • C.leviRhoCompact - r)
          (ζ + 2 • C.leviRhoCompact - r) := by
        by_cases hz : ζ + 2 • C.leviRhoCompact - r = 0
        · simp [hz]
        · exact (D.positive _ hz).le
      exfalso
      apply (not_lt_of_ge hcost)
      apply sub_pos.mp
      rw [hnorm, ← add_sub_assoc]
      exact sub_pos.mpr ((hsmall.trans_le (mul_le_mul_of_nonneg_left hcross zero_le_two)).trans_le
        (le_add_of_nonneg_right hnonneg))

/-- An ordinary lowest Levi type bounds all occurring Levi weights in
the direction of its own projected parameter. The large determinant
twist realizes this norm comparison in the original semisimple group. -/
theorem levi_weightForm_nonneg_of_actual_lowest_hc
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible) (hLHC : L.IsHarishChandra)
    (σ τ : LeviCompactType B) (ζ ξ p : C.Weight) (hσ : C.IsLeviLowest L σ ζ)
    (hproj : C.IsLeviLambdaA ζ p) (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs L.coaction)
    (k : ℕ) (hk : k + 1 = Q.degree) :
    0 ≤ D.weightForm (ξ - ζ) p := by
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints C.ambient_isLinearlyReductive
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints C.levi_isLinearlyReductive
  obtain ⟨ψ, hψ⟩ := C.exists_infinitesimalCharacter_of_leviIrreducible L hL
  obtain ⟨lam, hχ⟩ := Q.exists_leviInfinitesimalParameter L ψ hψ
  have hpowerDatum :=
    C.exists_lowestAmbientSubquotient_of_determinantPower_hc Eₐ Eₗ L hL hLHC lam hχ σ ζ p hσ hproj
  obtain ⟨n, δ, Y, hY, hX, ⟨F⟩, hlow, hδ, «hλ», hq⟩ := hpowerDatum
  let Lₙ := Q.determinantPowerLevi L n
  let X : Langlands.HarishChandra.HC.{u} ρX.pair := ⟨Y,Y.isHC_iff.mpr hY⟩
  let ω := Q.rhoU.comp C.includeCompact
  let r := (2 * (n : ℝ)) • ω
  let ζₙ := ζ + r
  let ξₙ := ξ + r
  let μ := ζₙ + C.noncompactShift
  let «λ» := (p + r) + ω
  let χ := radicalTranslationCharacter (Q := Q) n
  let σₙ := SectionFour.characterTwistLeviType χ.value σ
  let τₙ := SectionFour.characterTwistLeviType χ.value τ
  let lamₙ := lam + (2 * (n : ℂ)) • Q.rhoU
  have hLₙ : Lₙ.IsIrreducible := isIrreducible_determinantPowerLevi L hL n
  have hχₙ : Q.HasLeviInfinitesimalCharacter Lₙ lamₙ :=
    Q.determinantPowerLevi_hasLeviInfinitesimalCharacter L lam n hχ
  have hσₙ : C.IsLeviLowest Lₙ σₙ ζₙ := (C.determinantPowerLevi_lowest_iff L hL lam hχ n σ ζ).mpr hσ
  have hτ' := C.determinantPowerLevi_compactType_data L n τ ξ
  have hτₙ : C.IsLeviHighestWeight τₙ ξₙ := hτ'.2.mpr hτ
  have hτₙocc : τₙ.Occurs Lₙ.coaction := hτ'.1.mpr hτocc
  have hfin : letI := σₙ.action; letI := Lₙ.coaction
      Module.Finite ℂ (Hom ℂ B (Fin σₙ.dim → ℂ) Lₙ.V) := by
    let finiteAt (d : TauCeti.Comodule ℂ B L.V) : Prop :=
      letI := σₙ.action
      letI := d
      Module.Finite ℂ (Hom ℂ B (Fin σₙ.dim → ℂ) L.V)
    change finiteAt (Q.determinantPowerLevi L n).coaction
    rw [Q.determinantPowerLevi_coaction]
    exact SectionFour.characterTwist_finiteMultiplicities χ.value L.coaction
      (fun σ ↦ (L.admissible hLHC) σ.dim σ.action σ.simple) σₙ
  have hsub := C.inducing_subquotient_of_selectedNilradical_hc X μ «λ» δ hδ hlow.1 «hλ» hq
    Lₙ hLₙ F lamₙ hχₙ σₙ ζₙ hσₙ.2.1 hσₙ.1 rfl hfin k hk
  have hweightBounds :=
    C.prescribedLevi_isSubquotient_projectedRelative_of_lowest_hc «λ» «hλ».2.1 hq hX δ μ ζₙ σₙ
      hlow hδ «hλ» hσₙ.2.1 rfl Lₙ hLₙ lamₙ hχₙ hsub hσₙ.1 k hk
  have hweights := hweightBounds.choose_spec.2.2.2.2
  have hmain := (hweights τₙ ξₙ hτₙocc hτₙ).1
  change 0 ≤ D.weightForm (ξ + r - (ζ + r)) (p + r + ω - ω) at hmain
  rw [show ξ + r - (ζ + r) = ξ - ζ by abel, add_sub_cancel_right, map_add] at hmain
  have hr := C.weightForm_sub_rhoU_eq_zero_of_occurring_leviHighestWeights
    L hL lam hχ σ τ ζ ξ hσ.2.1 hτ hσ.1 hτocc
  have hr' : D.weightForm (ξ - ζ) r = 0 := by
    change D.weightForm (ξ - ζ) ((2 * (n : ℝ)) • ω) = 0
    rw [map_smul, hr, smul_zero]
  rwa [hr', add_zero] at hmain

include ha h

/-- The prescribed parameter agrees with the projection of every
ordinary lowest occurring Levi type for which a compatible Levi
positive system has been chosen. -/
theorem prescribedLevi_projection_eq_of_actual_lowest_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (μ ξ : C.Weight) (τ : LeviCompactType B)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible) (hLHC : L.IsHarishChandra)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (hsub : Representations.IsSubquotient L
      (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (hocc : τ.Occurs L.coaction) (k : ℕ) (hk : k + 1 = Q.degree)
    (σ : LeviCompactType B) (ζ q : C.Weight) (hσ : C.IsLeviLowest L σ ζ)
    (hζ : C.IsLeviLambdaAInSomePositiveSystem ζ q) :
    q = a - Q.rhoU.comp C.includeCompact := by
  let p := a - Q.rhoU.comp C.includeCompact
  have hp : C.IsLeviLambdaA ξ p := C.isLeviLambdaA_of_weightShift μ ξ a «hλ» h hshift
  have hweightBounds :=
    C.prescribedLevi_isSubquotient_projectedRelative_of_lowest_hc a ha h hX δ μ ξ τ hlow hδ «hλ» hτ
      hshift L hL lam hχ hsub hocc k hk
  have hweights := hweightBounds.choose_spec.2.2.2.2
  obtain ⟨hle, heq⟩ := (hweights σ ζ hσ.1 hσ.2.1).2.1 q hζ
  obtain ⟨H, hreg, had, hcompat, hζ'⟩ := C.exists_refinement_of_leviProjection ζ q hζ
  let C' := C.originalBottomLayerCartanAtPositiveElement H hreg had hcompat
  letI : (C.originalParabolicAtPositiveElement H hreg had).ambientPair.Presentation :=
    (inferInstance : Q.ambientPair.Presentation)
  have hreverse : 0 ≤ D.weightForm (ξ - ζ) q :=
    C'.levi_weightForm_nonneg_of_actual_lowest_hc L hL hLHC σ τ ζ ξ q hσ hζ' hτ hocc k hk
  have hp' : C'.IsLeviLambdaAInSomePositiveSystem ξ p :=
    C.isLeviLambdaAInSomePositiveSystem_of_isLeviLambdaA ξ p hp
  have hge := (C'.leviProjectedNorm_le_of_weightForm_nonneg_in_somePositiveSystem
    ζ ξ q p hζ' hp' hreverse).1
  exact heq (le_antisymm hge hle)

/-- Every inducing type of cost at most the prescribed cost has the
prescribed projected parameter in a compatible Levi positive system. -/
theorem prescribedLevi_projection_of_low_cost_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (μ ξ : C.Weight) (τ : LeviCompactType B)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (Eₐ : FiniteCoalgebraDecomposition (ℂ ⊗[ℝ] A₀)) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible) (hLHC : L.IsHarishChandra)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (hsub : Representations.IsSubquotient L
      (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (S : ABPTV.BottomLayerSubquotient Q L X)
    (hocc : τ.Occurs L.coaction) (k : ℕ) (hk : k + 1 = Q.degree) :
    ∀ (σ : LeviCompactType B) (ζ : C.Weight), σ.Occurs L.coaction →
      C.IsLeviHighestWeight σ ζ → C.leviCost ζ ≤ C.leviCost ξ →
      C.IsLeviLambdaAInSomePositiveSystem ζ (a - Q.rhoU.comp C.includeCompact) := by
  have «hξλ» := C.isLeviLambdaA_of_weightShift μ ξ a «hλ» h hshift
  have hξreal : C.IsRealWeight ξ := by
    rw [show ξ = (ξ + (2 : ℕ) • C.leviRhoCompact) - (2 : ℕ) • C.leviRhoCompact by abel]
    exact C.realWeightSpace.sub_mem «hξλ».1.1 (C.isRealWeight_leviRhoCompact_nsmul 2)
  have hmin := C.exists_isLeviLowest_of_occurring_highestWeight L hL τ ξ hτ hocc
  have hproject (σ : LeviCompactType B) (ζ : C.Weight) (hs : C.IsLeviLowest L σ ζ) :
      C.IsLeviLambdaAInSomePositiveSystem ζ (a - Q.rhoU.comp C.includeCompact) := by
    have hreal := C.isRealWeight_sub_of_occurring_leviHighestWeights L hL τ σ ξ ζ hτ hs.2.1 hocc hs.1
    have hζreal : C.IsRealWeight ζ := by
      rw [show ζ = (ζ - ξ) + ξ by abel]
      exact C.realWeightSpace.add_mem hreal hξreal
    obtain ⟨q, hq⟩ := C.exists_leviLambdaAInSomePositiveSystem σ ζ hs.2.1 hζreal
    have he := C.prescribedLevi_projection_eq_of_actual_lowest_hc a ha h hX δ μ ξ τ
      hlow hδ «hλ» hτ hshift L hL hLHC lam hχ hsub hocc k hk σ ζ q hs hq
    simpa only [he] using hq
  obtain ⟨σ₀, ζ₀, hs₀⟩ := hmin
  obtain ⟨hd, hp⟩ := C.determinantShift_dominant_and_compatibleLambdaA_of_leviProjection
    Eₗ σ₀ ζ₀ a hs₀.2.1 (hproject σ₀ ζ₀ hs₀) ha h
  obtain ⟨κ, hκ⟩ := C.exists_compactType_of_dominant_determinantShift σ₀ ζ₀ hs₀.2.1 hd Eₗ
  letI := σ₀.action
  letI := L.coaction
  letI := κ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := (L.admissible hLHC) σ₀.dim σ₀.action σ₀.simple
  letI := (ABPTV.admissible (P := P) ρX X) κ.dim κ.action κ.simple
  have hm := C.selected_shifted_multiplicity_le_of_compatibleProjection_hc Eₐ Eₗ L hL S hsub
    σ₀ ζ₀ a hs₀.2.1 hs₀.1 hp κ hκ
  obtain ⟨f, hf⟩ := hs₀.1
  have hf' : f ≠ 0 := fun hz ↦ hf (congrArg TauCeti.Comodule.Hom.toLinearMap hz)
  have hpos := (hom_finrank_pos_iff σ₀.action L.coaction).mpr ⟨f, hf'⟩
  have hκocc := (κ.occurs_iff_finrank_pos (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction).mpr (hpos.trans_le hm)
  have hcost := C.compactType_cost_le_of_isLowest hlow hδ hκocc hκ
  have hdiff := C.shifted_cost_sub_eq_levi_cost_sub L hL lam hχ τ σ₀ ξ ζ₀ hτ hs₀.2.1 hocc hs₀.1
  have hξ : C.leviCost ξ ≤ C.leviCost ζ₀ := by
    rw [hshift] at hcost
    exact sub_nonneg.mp ((sub_nonneg.mpr hcost).trans_eq hdiff)
  intro σ ζ ho hz hle
  exact hproject σ ζ ⟨ho, hz, fun γ η hγ hη ↦ hle.trans (hξ.trans (hs₀.2.2 γ η hγ hη))⟩

/-- When the shifted compact weight is represented by a weakly dominant
fine central direction preserving the relative grading signs, it is the
unique highest weight at the least ordinary Levi compact cost. -/
theorem prescribedLevi_cost_le_of_fineCentral_representative_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (μ ξ : C.Weight) (τ : LeviCompactType B)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (hsub : Representations.IsSubquotient L
      (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (hocc : τ.Occurs L.coaction) (k : ℕ) (hk : k + 1 = Q.degree)
    (T : D.h) (hT : (Q₁).leviPair.inclusion ((Cfine).tangent T) ∈ (Q₁).leviCenter)
    (hdom : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re ≤ 0)
    (hsign : (N).PreservesRelativeGradingSigns
      (NestedNormalizedParabolicData.compactCartanElementInOuterLevi C T : Q.l))
    (heval : ∀ ν : C.Weight, C.IsRealWeight ν → D.weightForm (ξ + 2 • C.leviRhoCompact) ν = (ν T).re) :
    ∀ (σ : LeviCompactType B) (ζ : C.Weight), σ.Occurs L.coaction → C.IsLeviHighestWeight σ ζ →
      C.leviCost ξ ≤ C.leviCost ζ ∧ (C.leviCost ζ ≤ C.leviCost ξ → ζ = ξ) := by
  have hweightBounds := C.prescribedLevi_isSubquotient_projectedRelative_of_lowest_hc
    a ha h hX δ μ ξ τ hlow hδ «hλ» hτ hshift L hL lam hχ hsub hocc k hk
  have hb := hweightBounds.choose_spec.2.2.2.2
  intro σ ζ hσ hζ
  let Δ := ζ - ξ
  let x := ξ + (2 : ℕ) • C.leviRhoCompact
  have hreal := C.isRealWeight_sub_of_occurring_leviHighestWeights L hL τ σ ξ ζ hτ hζ hocc hσ
  have hcross : 0 ≤ D.weightForm x Δ := by
    change 0 ≤ D.weightForm (ξ + (2 : ℕ) • C.leviRhoCompact) (ζ - ξ)
    rw [heval _ hreal, LinearMap.sub_apply, Complex.sub_re]
    exact sub_nonneg.mpr ((hb σ ζ hσ hζ).2.2.2.1 T hT hdom hsign)
  have hx : ζ + (2 : ℕ) • C.leviRhoCompact = x + Δ := by dsimp [x, Δ]; abel
  have hcost : C.leviCost ζ = C.leviCost ξ + 2 * D.weightForm x Δ + D.weightForm Δ Δ := by
    change D.weightForm (ζ + (2 : ℕ) • C.leviRhoCompact) (ζ + (2 : ℕ) • C.leviRhoCompact) = _
    rw [hx]
    change D.weightForm (x + Δ) (x + Δ) = D.weightForm x x + 2 * D.weightForm x Δ + D.weightForm Δ Δ
    simp only [map_add, LinearMap.add_apply, D.symmetric.eq Δ x]
    ring
  by_cases hζξ : ζ = ξ
  · exact ⟨hζξ ▸ le_rfl, fun _ ↦ hζξ⟩
  · have hp := D.positive Δ (sub_ne_zero.mpr hζξ)
    exact ⟨by linarith, fun hl ↦ by linarith⟩

end ClassicalFPP.BottomLayerCartan
