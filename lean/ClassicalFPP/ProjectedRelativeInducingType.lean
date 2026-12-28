import ClassicalFPP.InducedTypeSubquotient
import ClassicalFPP.NestedRelativeGrading
import ClassicalFPP.SelectedBottomLayerBoundaryGrading
import ClassicalFPP.SelectedBottomLayerRealization
import ClassicalFPP.LeviNilradicalAdmissibility
import ClassicalFPP.RightInductionProjectedNorm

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
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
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

/-- The projected parameter of a shift from the centralizer of the
ambient parameter transfers to the original Levi. The fine and coarse
weights have the same ambient determinant shift. -/
theorem coarseLeviLambdaA_of_projectedLeviLambdaA (ζ ζ₀ : C.Weight)
    (hshift : ζ₀ + (Cfine).noncompactShift = ζ + C.noncompactShift)
    (hζ : (Cfine).IsLeviLambdaAInSomePositiveSystem ζ₀
      (a - (Q₁).rhoU.comp (Cfine).includeCompact)) :
    C.IsLeviLambdaAInSomePositiveSystem ζ (a - Q.rhoU.comp C.includeCompact) := by
  obtain ⟨H, hreg, hfine, hcompact, hproj⟩ :=
    (Cfine).exists_refinement_of_leviProjection _ _ hζ
  let C₀ := (Cfine).originalBottomLayerCartanAtPositiveElement H hreg hfine hcompact
  have hroot (α : Q.C.h.root) :
      (α.1 (Q₁).grading).re = D.weightForm a (C.root α) := by
    change (α.1 (C.includeCompact (C.projectedParameterCompactGrading a))).re = _
    rw [C.projectedParameterCompactGrading_root, Complex.ofReal_re]
  have hcoarse (α : Q.C.h.root) (hpos : 0 < (α.1 (C.includeCompact H)).re) :
      0 ≤ (α.1 Q.grading).re := h α (by rw [← hroot]; exact hfine α hpos)
  let C' := C.originalBottomLayerCartanAtPositiveElement H hreg hcoarse hcompact
  have hdom₀ : C₀.Dominant (fun _ ↦ True) a := by
    refine ⟨ha.1, fun α _ hpos ↦ ?_⟩
    change 0 ≤ D.weightForm a (C.root α)
    exact (hfine α (((Cfine).fullCartanAtPositiveElement
      ((Cfine).includeCompact H) hreg).rootBase_isPos_iff α |>.mp hpos)).trans_eq (hroot α)
  have hcontains₀ : C₀.ContainsLambdaAParabolic a := by
    intro α hα
    change 0 ≤ (α.1 (Q₁).grading).re
    exact le_trans hα (hroot α).symm.le
  have «hλ₀» := (C₀.isLambdaA_of_leviLambdaA_of_weightShift ζ₀
    (ζ + C.noncompactShift) a hproj hshift.symm hdom₀ hcontains₀).1
  have «hλ» : C'.IsLambdaA (ζ + C'.noncompactShift) a := «hλ₀»
  letI : (C.originalParabolicAtPositiveElement H hreg hcoarse).ambientPair.Presentation :=
    (inferInstance : Q.ambientPair.Presentation)
  exact C'.isLeviLambdaAInSomePositiveSystem_of_isLeviLambdaA ζ _
    (C'.isLeviLambdaA_of_weightShift _ ζ a «hλ» h rfl)

/-- The restricted half-sum of the finer nilradical is represented by
a fine central Cartan element that preserves the signs of the relative
root degrees and is weakly compact dominant. -/
theorem exists_projectedRadicalRho_direction :
    ∃ T : D.h, (Q₁).leviPair.inclusion ((Cfine).tangent T) ∈ (Q₁).leviCenter ∧
      (∀ β : D.h.root, (β.1 D.positiveElement).re < 0 → (β.1 T).re ≤ 0) ∧
      (N).PreservesRelativeGradingSigns
        (NestedNormalizedParabolicData.compactCartanElementInOuterLevi C T : Q.l) ∧
      ∀ x : C.Weight, C.IsRealWeight x →
        D.weightForm ((Q₁).rhoU.comp (Cfine).includeCompact) x = (x T).re := by
  let ω := (Q₁).rhoU.comp (Cfine).includeCompact
  obtain ⟨T, hT, heval⟩ := (Cfine).exists_leviCentralCartan_representing_weight ω
    (Cfine).isRealWeight_rhoU (Cfine).weightForm_rhoU_root_eq_zero
  have htan : (Q₁).leviPair.inclusion ((Cfine).tangent T) =
      LieSubalgebra.inclusion (Q₁).cartan_le_levi ((Cfine).includeCompact T) := by
    apply Subtype.ext
    exact ((Cfine).tangent_eq T).trans ((Cfine).include_eq T).symm
  have hnonneg (α : (Q₁).C.h.root) (hα : (Q₁).C.rootBase.IsPos α) :
      0 ≤ (α.1 ((Cfine).includeCompact T)).re := by
    rw [← show D.weightForm ω ((Cfine).root α) = (α.1 ((Cfine).includeCompact T)).re
      from heval _ ((Cfine).isRealWeight_root α)]
    exact ((Cfine).weightForm_rhoU_nonneg_of_isPos α hα).1
  have hnonpos (α : (Q₁).C.h.root) (hα : ¬ (Q₁).C.rootBase.IsPos α) :
      (α.1 ((Cfine).includeCompact T)).re ≤ 0 := by
    let β := (Q₁).C.rootSystem.reflectionPerm α α
    have hp : (Q₁).C.rootBase.IsPos β := (RootPairing.Base.IsPos.neg_iff_not (Q₁).C.rootBase α).mpr hα
    have hβ : (Q₁).C.rootSystem.root β = -(Q₁).C.rootSystem.root α :=
      (Q₁).C.rootSystem.root_eq_neg_iff.mpr rfl
    have hz : β.1 ((Cfine).includeCompact T) = -(α.1 ((Cfine).includeCompact T)) :=
      LinearMap.congr_fun hβ _
    have hh := hnonneg β hp
    rwa [hz, Complex.neg_re, neg_nonneg] at hh
  refine ⟨T, by rw [htan]; exact hT, ?_, ?_, heval⟩
  · intro β hβ
    obtain ⟨α, hα⟩ := (Cfine).exists_full_root_restricting_to_compact β
    have he (S : D.h) : α.1 ((Cfine).includeCompact S) = β.1 S := LinearMap.congr_fun hα S
    rw [← he T]
    apply hnonpos
    intro hp
    have hh := ((Cfine).positive_full α ((Cfine).root_restrict_ne_zero α)).mp hp
    rw [he] at hh
    exact hβ.not_gt (((Cfine).positive_compact β).mp hh)
  · apply (N).preservesRelativeGradingSigns_of_ambientRoots
      (NestedNormalizedParabolicData.compactCartanElementInOuterLevi C T)
    intro ψ hψ
    by_cases hz : ψ = 0
    · simp [hz]
    let χ : LieModule.Weight ℂ Q.C.h (ℂ ⊗[ℝ] g₀) := ⟨ψ, hψ⟩
    have hn : χ.IsNonZero := by
      intro hzero
      exact hz (LinearMap.ext (congrFun hzero))
    let α : Q.C.h.root := ⟨χ, by simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ, true_and] using hn⟩
    change (0 < (α.1 (Q₁).grading).re → 0 ≤ (α.1 ((Cfine).includeCompact T)).re) ∧
      ((α.1 (Q₁).grading).re < 0 → (α.1 ((Cfine).includeCompact T)).re ≤ 0)
    have hcontains := C.projectedParameterBottomLayerCartan_contains a ha hNonzero hPoints hc
    refine ⟨fun hpos ↦ hnonneg α ((Cfine).isPos_of_positive_grading a ha hcontains α hpos), ?_⟩
    · intro hneg
      exact hnonpos α (fun hpos ↦ hneg.not_ge ((Q₁).adapted α hpos))

end ClassicalFPP.BottomLayerCartan
