import ClassicalFPP.SelectedCompactTypeHom
import ClassicalFPP.RightInductionLeviCenterRootWord
import ClassicalFPP.LowestTypeChamberGrading
import ClassicalFPP.PrescribedLeviCohomologyMultiplicity
import ClassicalFPP.NilradicalCohomologyExactSequence
import ClassicalFPP.RightInductionInducingMultiplicity
import ClassicalFPP.CompactQuotientLeviExistence
import ClassicalFPP.LowestTypeShiftDominance
import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.ConnectedPairCentralCharacter
import ClassicalFPP.LeviInfinitesimalParameter
import ClassicalFPP.OrdinaryInductionPositiveSystem
import ClassicalFPP.LowestTypeShiftCompactCoroot
import ClassicalFPP.LowestTypePositiveSystem

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "tGrading" => C.tangent C.compactGrading
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
  (P.compactLiePair_adjoint hC)

/-- An occurring compact type gives a nonzero morphism from its lift. -/
theorem exists_compactLiftHom_of_occurs (δ : CompactType A₀)
    (M : Representations.{u} P.pairCoordinates) (ho : δ.Occurs M.coaction) :
    ∃ f : P.compactTypePairLift hC δ ⟶ (R).obj M, f ≠ 0 := by
  let _ := δ.action
  let _ := M.coaction
  obtain ⟨g, hg⟩ := ho
  let e := (C.compactLiftHomEquiv δ M).symm
  exact ⟨e g, fun hz ↦ hg (congrArg Hom.toLinearMap (e.injective (hz.trans e.map_zero.symm)))⟩

/-- The actual induction has no compact highest weight of smaller
parabolic grading than an occurring shifted inducing weight. -/
theorem rightInduction_occurring_grading_ge
    (Z : Representations.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ μ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z.coaction) (hshift : μ = ξ + C.noncompactShift)
    (n : ℕ) (σ : CompactType A₀) (η : C.Weight)
    (hσ : σ.Occurs (Q.rightCohomologicalInduction n Z).coaction)
    (hη : D.IsHighestWeight σ η) : (μ C.compactGrading).re ≤ (η C.compactGrading).re := by
  let T := P.compactTypePairLift C.ambientPoints σ
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv
    (ULift.moduleEquiv : T.V ≃ₗ[ℂ] (Fin σ.dim → ℂ)).symm
  have hlift := C.exists_compactLiftHom_of_occurs σ (Q.rightCohomologicalInduction n Z) hσ
  obtain ⟨f, hf⟩ := hlift
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D σ η hη
  have hcenterGradingData := C.rightInduction_leviCenter_grading Z param hχ τ ξ
    hτ hτocc n T (P.compactTypePairLift_irreducible C.ambientPoints σ)
    η v hv hcart hpos f hf
  obtain ⟨_, _, hb, _⟩ := hcenterGradingData
  rwa [hshift]

/-- A projected parameter is compatible with the fixed parabolic if it
is realized in a full positive system inducing the fixed compact one,
and its parabolic is contained in the fixed parabolic. -/
def IsCompatibleLambdaA (η ν : C.Weight) : Prop :=
  ∃ (H : D.h) (hreg : ∀ α : Q.C.h.root, (α.1 (C.includeCompact H)).re ≠ 0),
    let b := (C.fullCartanAtPositiveElement (C.includeCompact H) hreg).rootBase
    (∀ β : D.h.root, 0 < (β.1 H).re ↔ 0 < (β.1 D.positiveElement).re) ∧
      C.IsDominantFor b (η + 2 • D.rho) ∧
      C.IsProjectionFor b ((η + 2 • D.rho) - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) ν ∧
      C.ContainsLambdaAParabolic ν

omit [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] in
/-- The original positive system is admissible in the comparison whenever
the projected parameter is defined there and gives the required containment. -/
theorem isCompatibleLambdaA_of_isLambdaA (η ν : C.Weight)
    (hν : C.IsLambdaA η ν) (hq : C.ContainsLambdaAParabolic ν) :
    C.IsCompatibleLambdaA η ν := by
  classical
  have hr (α : Q.C.h.root) : (α.1 (C.includeCompact C.positiveElement)).re ≠ 0 :=
    C.regular α (C.root_restrict_ne_zero α)
  let E := C.fullCartanAtPositiveElement (C.includeCompact C.positiveElement) hr
  have hpos (α : Q.C.h.root) : E.rootBase.IsPos α ↔ Q.C.rootBase.IsPos α :=
    (E.rootBase_isPos_iff α).trans (C.positive_full α (C.root_restrict_ne_zero α)).symm
  have hρ : (fullHalfSumFor (Q := Q) E.rootBase).comp C.includeCompact = C.rho (fun _ ↦ True) := by
    rw [← C.fullCartanAtPositiveElement_rho (C.includeCompact C.positiveElement) hr,
      ← C.rho_comp_includeCompact]
    congr 1
    unfold PositiveCartan.rho
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    apply Finset.filter_congr
    intro α _
    exact (E.rootBase_isPos_iff α).symm.trans ((hpos α).trans (Q.C.rootBase_isPos_iff α))
  refine ⟨C.positiveElement, hr, C.positive_compact, ?_, ?_, hq⟩
  · exact ⟨hν.1.1, fun α ha ↦ hν.1.2 α trivial ((hpos α).mp ha)⟩
  · change C.IsProjectionFor E.rootBase (_ - (fullHalfSumFor (Q := Q) E.rootBase).comp C.includeCompact) ν
    rw [hρ]
    exact ⟨⟨hν.2.1.1, fun α ha ↦ hν.2.1.2 α trivial ((hpos α).mp ha)⟩,
      fun β hb ↦ hν.2.2 β ⟨hb.1, fun α _ ha ↦ hb.2 α ((hpos α).mpr ha)⟩⟩

open scoped Classical in
/-- The Levi parameter obtained by projection in a chamber determined by
an element regular on the Levi roots. This chamber induces the original
compact Levi positive system. -/
def IsLeviLambdaAInSomePositiveSystem (ξ ν : C.Weight) : Prop :=
  ∃ Y : D.h,
    let pos := fun α : Q.C.h.root ↦
      (α.1 Q.grading).re = 0 ∧ 0 < (α.1 (C.includeCompact Y)).re
    let dominant := fun a : C.Weight ↦
      C.IsRealWeight a ∧ ∀ α : Q.C.h.root, pos α → 0 ≤ D.weightForm a (C.root α)
    let ρ := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter pos, C.root α
    let x := ξ + 2 • C.leviRhoCompact
    (∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → (α.1 (C.includeCompact Y)).re ≠ 0) ∧
      (∀ β : D.h.root, β.1 C.compactGrading = 0 →
        (0 < (β.1 Y).re ↔ 0 < (β.1 D.positiveElement).re)) ∧
      dominant x ∧ dominant ν ∧
      ∀ a : C.Weight, dominant a →
        D.weightForm (x - ρ - ν) (x - ρ - ν) ≤ D.weightForm (x - ρ - a) (x - ρ - a)

/-- All natural multiples of the compact Levi half-sum are real on the
imaginary compact Cartan. -/
theorem isRealWeight_leviRhoCompact_nsmul (n : ℕ) :
    C.IsRealWeight (n • C.leviRhoCompact) := by
  classical
  have h : C.IsRealWeight C.leviRhoCompact := by
    unfold leviRhoCompact
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    exact C.realWeightSpace.smul_mem (1 / 2 : ℝ)
      (C.realWeightSpace.sum_mem fun γ _ ↦ C.compactRoot_real_on_imaginary γ)
  change n • C.leviRhoCompact ∈ C.realWeightSpace
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact C.realWeightSpace.smul_mem (n : ℝ) h

/-- A real compact Levi highest weight has an orthogonal chamber
projection with the original compact Levi positive roots. -/
theorem exists_leviLambdaAInSomePositiveSystem
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hξ : C.IsRealWeight ξ) : ∃ ν, C.IsLeviLambdaAInSomePositiveSystem ξ ν := by
  classical
  let x := ξ + (2 : ℕ) • C.leviRhoCompact
  let ω := Q.rhoU.comp C.includeCompact
  let y := (ξ + C.noncompactShift) + (2 : ℕ) • D.rho
  have hxy : x = y - (2 : ℕ) • ω :=
    C.shifted_compact_weight_eq (ξ + C.noncompactShift) ξ rfl
  have hx : C.IsRealWeight x := C.realWeightSpace.add_mem hξ (C.isRealWeight_leviRhoCompact_nsmul 2)
  have hy : C.IsRealWeight y := by
    rw [show y = x + (2 : ℕ) • ω from (eq_sub_iff_add_eq.mp hxy).symm]
    exact C.realWeightSpace.add_mem hx
      (by rw [two_smul]; exact C.realWeightSpace.add_mem C.isRealWeight_rhoU C.isRealWeight_rhoU)
  have hpos (γ : D.h.root) (hγ : 0 < (γ.1 D.positiveElement).re)
      (hg : γ.1 C.compactGrading = 0) :
      0 < D.weightForm x γ.1.toLinear := by
    obtain ⟨α, he⟩ := C.exists_full_root_restricting_to_compact γ
    have hg' : (α.1 Q.grading).re = 0 := by
      rw [← C.grading_eq]
      change (C.root α C.compactGrading).re = 0
      rw [he, LieModule.Weight.toLinear_apply, hg, Complex.zero_re]
    have horth : D.weightForm ω γ.1.toLinear = 0 := by
      rw [← he]
      exact C.weightForm_rhoU_root_eq_zero α hg'
    have hpair : 0 < (y (D.coroot γ)).re := by
      have hshift := C.determinantShift_nonneg_at_levi_compactCoroot τ ξ hτ γ hγ hg
      have hhalf := C.compactRho_coroot_pos γ hγ
      change 0 < (((ξ + C.noncompactShift) (D.coroot γ)) + (2 • D.rho) (D.coroot γ)).re
      rw [two_smul, LinearMap.add_apply D.rho D.rho, Complex.add_re, Complex.add_re]
      exact add_pos_of_nonneg_of_pos hshift (add_pos hhalf hhalf)
    have hn : γ.1.toLinear ≠ 0 := by
      intro hz
      have hz' := LinearMap.congr_fun hz (D.coroot γ)
      change γ.1 (D.coroot γ) = 0 at hz'
      rw [D.coroot_normalized γ] at hz'
      norm_num at hz'
    have hp := C.compact_weightForm_root_eq_coroot y γ (C.realWeight_compactCoroot_real y hy γ)
    have hzero : D.weightForm ((2 : ℕ) • ω) γ.1.toLinear = 0 := by
      rw [two_smul, map_add, LinearMap.add_apply, horth, add_zero]
    rw [hxy, map_sub, LinearMap.sub_apply, hzero, sub_zero]
    linarith [mul_pos hpair (D.positive _ hn)]
  obtain ⟨Y₀, _, hY₀⟩ := C.exists_projectedParameter_grading x
  obtain ⟨e, _, hreg₀, hsgn₀⟩ := PositiveCartan.exists_refining_positiveElement Q.C.h
    (C.includeCompact Y₀) (C.includeCompact C.positiveElement)
    (fun α _ ↦ C.regular α (C.root_restrict_ne_zero α))
  let Y := Y₀ + (e : ℂ) • C.positiveElement
  have hreg (α : Q.C.h.root) : (α.1 (C.includeCompact Y)).re ≠ 0 := by
    simpa only [Y, map_add, map_smul] using hreg₀ α
  have hsgn (α : Q.C.h.root) : 0 < (α.1 (C.includeCompact Y)).re ↔
      0 < D.weightForm x (C.root α) ∨ D.weightForm x (C.root α) = 0 ∧
        0 < (α.1 (C.includeCompact C.positiveElement)).re := by
    simpa only [Y, map_add, map_smul, hY₀ α, Complex.ofReal_re] using hsgn₀ α
  have hcompact (γ : D.h.root) (hg : γ.1 C.compactGrading = 0)
      (hγ : 0 < (γ.1 D.positiveElement).re) : 0 < (γ.1 Y).re := by
    obtain ⟨α, he⟩ := C.exists_full_root_restricting_to_compact γ
    have hp := (hsgn α).mpr (Or.inl (by rw [he]; exact hpos γ hγ hg))
    change 0 < (C.root α Y).re at hp
    simpa only [he, LieModule.Weight.toLinear_apply] using hp
  have hcs (γ : D.h.root) (hg : γ.1 C.compactGrading = 0) :
      0 < (γ.1 Y).re ↔ 0 < (γ.1 D.positiveElement).re := by
    refine ⟨fun hp ↦ ?_, hcompact γ hg⟩
    by_contra hn
    obtain ⟨β, he⟩ := exists_opposite_compactRoot γ
    have hb (T : D.h) : β.1 T = -γ.1 T := LinearMap.congr_fun he T
    have hneg : (γ.1 D.positiveElement).re < 0 :=
      lt_of_le_of_ne (le_of_not_gt hn) (D.regular γ)
    have hβ := hcompact β (by rw [hb, hg, neg_zero])
      (by rw [hb, Complex.neg_re]; exact neg_pos.mpr hneg)
    rw [hb, Complex.neg_re] at hβ
    linarith
  let pos := fun α : Q.C.h.root ↦
    (α.1 Q.grading).re = 0 ∧ 0 < (α.1 (C.includeCompact Y)).re
  let ρ : C.Weight := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter pos, C.root α
  have hρ : C.IsRealWeight ρ := by
    dsimp only [ρ]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    exact C.realWeightSpace.smul_mem (1 / 2 : ℝ)
      (C.realWeightSpace.sum_mem fun α _ ↦ C.isRealWeight_root α)
  obtain ⟨ν, hν, hmin⟩ := C.exists_min_weightForm_on_root_cone pos (x - ρ)
    (C.realWeightSpace.sub_mem hx hρ)
  exact ⟨ν, Y, fun α _ ↦ hreg α, hcs,
    ⟨hx, fun α ha ↦ ((hsgn α).mp ha.2).elim le_of_lt (fun hp ↦ hp.1.ge)⟩, hν, hmin⟩

/-- The original positive system is among the allowed Levi positive systems. -/
theorem isLeviLambdaAInSomePositiveSystem_of_isLeviLambdaA
    (ξ ν : C.Weight) (hν : C.IsLeviLambdaA ξ ν) : C.IsLeviLambdaAInSomePositiveSystem ξ ν := by
  classical
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  let pos := fun α : Q.C.h.root ↦ roots α ∧ 0 < (α.1 (C.includeCompact C.positiveElement)).re
  have hp (α : Q.C.h.root) := C.positive_full α (C.root_restrict_ne_zero α)
  have hρ : (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter pos, C.root α = C.rho roots := by
    change (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter pos, C.root α =
      (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α ↦ roots α ∧ Q.C.rootBase.IsPos α), C.root α
    rw [show Finset.univ.filter pos = Finset.univ.filter (fun α ↦ roots α ∧ Q.C.rootBase.IsPos α)
      from Finset.filter_congr (fun α _ ↦
        ⟨fun h ↦ ⟨h.1, (hp α).mpr h.2⟩, fun h ↦ ⟨h.1, (hp α).mp h.2⟩⟩)]
  refine ⟨C.positiveElement, (fun α _ ↦ C.regular α (C.root_restrict_ne_zero α)),
    (fun β _ ↦ C.positive_compact β), ?_, ?_, ?_⟩
  · exact ⟨hν.1.1, fun α ha ↦ hν.1.2 α ha.1 ((hp α).mpr ha.2)⟩
  · exact ⟨hν.2.1.1, fun α ha ↦ hν.2.1.2 α ha.1 ((hp α).mpr ha.2)⟩
  · intro a ha
    change D.weightForm _ _ ≤ D.weightForm (ξ + 2 • C.leviRhoCompact -
      ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter pos, C.root α) - a) _
    rw [hρ]
    exact hν.2.2 a ⟨ha.1, fun α hα ha' ↦ ha.2 α ⟨hα, (hp α).mp ha'⟩⟩

/-- A Levi positive system extends to a full positive system refining the
parabolic grading and preserving the original compact positive system. -/
theorem exists_refinement_of_leviProjection (ξ ν : C.Weight)
    (hξ : C.IsLeviLambdaAInSomePositiveSystem ξ ν) :
    ∃ (H : D.h) (hreg : ∀ α : Q.C.h.root, (α.1 (C.includeCompact H)).re ≠ 0)
      (had : ∀ α : Q.C.h.root, 0 < (α.1 (C.includeCompact H)).re → 0 ≤ (α.1 Q.grading).re)
      (hc : ∀ β : D.h.root, 0 < (β.1 H).re ↔ 0 < (β.1 D.positiveElement).re),
      (C.originalBottomLayerCartanAtPositiveElement H hreg had hc).IsLeviLambdaA ξ ν := by
  classical
  obtain ⟨Y, hregY, hposY, hx, hν, hp⟩ := hξ
  obtain ⟨e, _, hreg₀, hs₀⟩ := PositiveCartan.exists_refining_positiveElement Q.C.h
    Q.grading (C.includeCompact Y) hregY
  let H := C.compactGrading + (e : ℂ) • Y
  have hH : C.includeCompact H = Q.grading + (e : ℂ) • C.includeCompact Y := by
    rw [show C.includeCompact H = C.includeCompact C.compactGrading +
      (e : ℂ) • C.includeCompact Y by simp only [H, map_add, map_smul], C.grading_eq]
  have hreg (α : Q.C.h.root) : (α.1 (C.includeCompact H)).re ≠ 0 := by
    rw [hH]
    exact hreg₀ α
  have hs (α : Q.C.h.root) : 0 < (α.1 (C.includeCompact H)).re ↔
      0 < (α.1 Q.grading).re ∨ (α.1 Q.grading).re = 0 ∧ 0 < (α.1 (C.includeCompact Y)).re := by
    rw [hH]
    exact hs₀ α
  have had (α : Q.C.h.root) (ha : 0 < (α.1 (C.includeCompact H)).re) :
      0 ≤ (α.1 Q.grading).re := ((hs α).mp ha).elim le_of_lt (fun h ↦ h.1.ge)
  have hcompact (β : D.h.root) : 0 < (β.1 H).re ↔ 0 < (β.1 D.positiveElement).re := by
    obtain ⟨α, hα⟩ := C.exists_full_root_restricting_to_compact β
    have he (T : D.h) : α.1 (C.includeCompact T) = β.1 T := LinearMap.congr_fun hα T
    rw [← he H, hs α, ← C.grading_eq, he C.compactGrading, he Y]
    by_cases hzero : β.1 C.compactGrading = 0
    · simpa only [hzero, Complex.zero_re, lt_irrefl, false_or, eq_self, true_and] using hposY β hzero
    · have hrez : (β.1 C.compactGrading).re ≠ 0 :=
        fun h ↦ hzero (Complex.ext h (C.compactRoot_grading_real β))
      simp only [hrez, false_and, or_false]
      exact (C.compactPositive_grading_pos_iff β).trans ⟨And.left, fun h ↦ ⟨h, hzero⟩⟩
  let Q' := C.originalParabolicAtPositiveElement H hreg had
  let C' := C.originalBottomLayerCartanAtPositiveElement H hreg had hcompact
  have hpos (α : Q.C.h.root) (ha : (α.1 Q.grading).re = 0) :
      Q'.C.rootBase.IsPos α ↔ 0 < (α.1 (C.includeCompact Y)).re := by
    rw [Q'.C.rootBase_isPos_iff α]
    change 0 < (α.1 (C.includeCompact H)).re ↔ _
    simp only [hs, ha, lt_irrefl, false_or, eq_self, true_and]
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  let pos := fun α : Q.C.h.root ↦ roots α ∧ 0 < (α.1 (C.includeCompact Y)).re
  have hρ : C'.rho roots = (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter pos, C.root α := by
    unfold rho
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    apply Finset.filter_congr
    intro α _
    exact ⟨fun h ↦ ⟨h.1, (hpos α h.1).mp h.2⟩, fun h ↦ ⟨h.1, (hpos α h.1).mpr h.2⟩⟩
  refine ⟨H, hreg, had, hcompact, ⟨hx.1, fun α ha hb ↦ hx.2 α ⟨ha, (hpos α ha).mp hb⟩⟩, ?_⟩
  change C'.IsProjection roots (ξ + 2 • C'.leviRhoCompact - C'.rho roots) ν
  rw [hρ]
  refine ⟨⟨hν.1, fun α ha hb ↦ hν.2 α ⟨ha, (hpos α ha).mp hb⟩⟩, ?_⟩
  intro a ha
  exact hp a ⟨ha.1, fun α hα ↦ ha.2 α hα.1 ((hpos α hα.1).mpr hα.2)⟩

/-- The Levi projected norm comparison holds across positive systems.
A sufficiently large central translation moves the two Levi chambers
into the full chambers, where the full projection inequality applies. -/
theorem leviProjectedNorm_le_of_weightForm_nonneg_in_somePositiveSystem
    (ξ ζ p q : C.Weight) (hp : C.IsLeviLambdaA ξ p)
    (hq : C.IsLeviLambdaAInSomePositiveSystem ζ q)
    (hΔ : 0 ≤ D.weightForm (ζ - ξ) p) :
    D.weightForm p p ≤ D.weightForm q q ∧
      (D.weightForm q q = D.weightForm p p → q = p) := by
  classical
  obtain ⟨H, hreg, had, hc, hLevi⟩ := C.exists_refinement_of_leviProjection ζ q hq
  let Q' := C.originalParabolicAtPositiveElement H hreg had
  let C' := C.originalBottomLayerCartanAtPositiveElement H hreg had hc
  let b := (C.fullCartanAtPositiveElement (C.includeCompact H) hreg).rootBase
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  let B₀ := D.weightForm
  let grade (α : Q.C.h.root) := (α.1 Q.grading).re
  let L : C.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ C.compactGrading).restrictScalars ℝ)
  obtain ⟨w, hw, hwrepr⟩ := C.exists_realWeight_representing L
  have hwα (α : Q.C.h.root) : B₀ w (C.root α) = grade α := by
    rw [D.symmetric.eq w _, hwrepr _ (C.isRealWeight_root α)]
    change (α.1 (C.includeCompact C.compactGrading)).re = _
    rw [C.grading_eq]
  have hwdom : C.Dominant (fun _ ↦ True) w :=
    ⟨hw, fun α _ ha ↦ by rw [hwα]; exact Q.adapted α ha⟩
  have hwdom' : C'.Dominant (fun _ ↦ True) w :=
    ⟨hw, fun α _ ha ↦ (Q'.adapted α ha).trans (hwα α).ge⟩
  have hwq : C.ContainsLambdaAParabolic w := fun α ha ↦ ha.trans (hwα α).le
  let ω := Q.rhoU.comp C.includeCompact
  let x := ζ + 2 • C.leviRhoCompact
  let U : Finset C.Weight := {p, q, x + ω}
  let I : Finset (Q.C.h.root × C.Weight) := Finset.univ.product U
  let c (j : Q.C.h.root × C.Weight) : ℝ :=
    if 0 < grade j.1 then |B₀ j.2 (C.root j.1)| / grade j.1 else 0
  let t : ℝ := 1 + ∑ j ∈ I, c j
  let r := t • w
  have hc₀ (j : Q.C.h.root × C.Weight) : 0 ≤ c j := by
    unfold c
    split_ifs with h
    · exact div_nonneg (abs_nonneg _) h.le
    · exact le_rfl
  have hrα (α : Q.C.h.root) : B₀ r (C.root α) = t * grade α := by
    simp only [r, map_smul, LinearMap.smul_apply, smul_eq_mul, hwα]
  have hr₀ (α : Q.C.h.root) (ha : grade α = 0) : B₀ r (C.root α) = 0 := by
    rw [hrα, ha, mul_zero]
  have hr : C.IsRealWeight r := C.realWeightSpace.smul_mem t hw
  have hlarge (u : C.Weight) (hu : u ∈ U) (α : Q.C.h.root) (ha : 0 < grade α) :
      0 ≤ B₀ (u + r) (C.root α) := by
    have hmem : (α, u) ∈ I := Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩
    have hsum := Finset.single_le_sum (f := c) (fun j _ ↦ hc₀ j) hmem
    have hscale : |B₀ u (C.root α)| / grade α ≤ t := by
      rw [show |B₀ u (C.root α)| / grade α = c (α, u) by simp only [c, if_pos ha]]
      dsimp only [t]
      linarith
    have hbound := (div_le_iff₀ ha).mp hscale
    rw [map_add, LinearMap.add_apply, hrα]
    linarith [neg_abs_le (B₀ u (C.root α))]
  have liftDominant (b₀ : Q.C.rootSystem.Base)
      (hb₀ : ∀ α, b₀.IsPos α → 0 ≤ grade α) (u : C.Weight) (hu : u ∈ U)
      (hreal : C.IsRealWeight u)
      (hlev : ∀ α, grade α = 0 → b₀.IsPos α → 0 ≤ B₀ u (C.root α)) :
      C.IsDominantFor b₀ (u + r) := by
    refine ⟨C.realWeightSpace.add_mem hreal hr, fun α ha ↦ ?_⟩
    rcases (hb₀ α ha).eq_or_lt with he | hlt
    · rw [map_add, LinearMap.add_apply, hrα, ← he, mul_zero, add_zero]
      exact hlev α he.symm ha
    · exact hlarge u hu α hlt
  have hpF : C.Dominant (fun _ ↦ True) (p + r) := by
    have hd := liftDominant Q.C.rootBase (fun α hα ↦ Q.adapted α hα)
      p (by simp [U]) hp.2.1.1 hp.2.1.2
    exact ⟨hd.1, fun α _ ↦ hd.2 α⟩
  have hxF : C.IsDominantFor b (x + ω + r) := by
    apply liftDominant b (fun α ha ↦ Q'.adapted α ha) (x + ω) (by simp [U])
    · exact C.realWeightSpace.add_mem hLevi.1.1 C.isRealWeight_rhoU
    · intro α ha hb
      rw [map_add, LinearMap.add_apply, C.weightForm_rhoU_root_eq_zero α ha, add_zero]
      exact hLevi.1.2 α ha hb
  have hqF : C.IsDominantFor b (q + r) :=
    liftDominant b (fun α ha ↦ Q'.adapted α ha) q (by simp [U]) hLevi.2.1.1 hLevi.2.1.2
  have hρ : (fullHalfSumFor (Q := Q) b).comp C.includeCompact = C'.rho roots + ω := by
    rw [← C.fullCartanAtPositiveElement_rho (C.includeCompact H) hreg]
    change Q'.C.rho.comp C'.includeCompact = _
    rw [C'.rho_comp_includeCompact]
    exact C'.rho_eq_leviRho_add_rhoU hwdom' hwq
  let y := x - C'.rho roots
  have projF : C.IsProjectionFor b (x + ω + r - (fullHalfSumFor (Q := Q) b).comp C.includeCompact)
      (q + r) := by
    rw [hρ, show x + ω + r - (C'.rho roots + ω) = y + r by dsimp only [y]; abel]
    refine ⟨hqF, fun u hu ↦ ?_⟩
    have hlev : C'.Dominant roots (u - r) := by
      refine ⟨C.realWeightSpace.sub_mem hu.1 hr, fun α ha hb ↦ ?_⟩
      change 0 ≤ B₀ (u - r) (C.root α)
      erw [map_sub, LinearMap.sub_apply, hr₀ α ha, sub_zero]
      exact hu.2 α hb
    have h := hLevi.2.2 (u - r) hlev
    change B₀ (y - q) (y - q) ≤ B₀ (y - (u - r)) (y - (u - r)) at h
    rw [show y + r - (q + r) = y - q by abel, show y + r - u = y - (u - r) by abel]
    exact h
  have hbθ (α : Q.C.h.root) : b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α := by
    let E := C.fullCartanAtPositiveElement (C.includeCompact H) hreg
    refine (E.rootBase_isPos_iff (C.thetaRootPerm α)).trans
      (Iff.trans ?_ (E.rootBase_isPos_iff α).symm)
    change 0 < (Q.C.rootSystem.root (C.thetaRootPerm α) (C.includeCompact H)).re ↔
      0 < (Q.C.rootSystem.root α (C.includeCompact H)).re
    rw [C.thetaRootPerm_weight, LinearMap.comp_apply, C.thetaCartan_include]
  have hmain := C.weightForm_shiftedProjection_ge b hbθ (p + r) (x + ω + r) (q + r) hpF hxF projF
  have hρ₀ := C.rho_eq_leviRho_add_rhoU hwdom hwq
  let y₀ := x - C.rho roots
  rw [hρ₀, show x + ω + r - (C.rho roots + ω) = y₀ + r by dsimp only [y₀]; abel] at hmain
  have hR (z : C.Weight) (hz : z = C.rho roots ∨ z = C'.rho roots) : B₀ r z = 0 := by
    rcases hz with rfl | rfl
    all_goals
      unfold BottomLayerCartan.rho
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
      change B₀ r ((1 / 2 : ℝ) • _) = 0
      rw [map_smul, map_sum]
      rw [Finset.sum_eq_zero, smul_zero]
      intro α ha
      change B₀ r (C.root α) = 0
      exact hr₀ α (Finset.mem_filter.mp ha).2.1
  have hrq : B₀ r y = B₀ r q := by
    have hdomr : C'.Dominant roots r := ⟨hr, fun α ha _ ↦ by
      change 0 ≤ B₀ r (C.root α)
      exact (hr₀ α ha).ge⟩
    have hdomn : C'.Dominant roots (-r) := ⟨C.realWeightSpace.neg_mem hr, fun α ha _ ↦ by
      change 0 ≤ B₀ (-r) (C.root α)
      rw [map_neg, LinearMap.neg_apply]
      exact neg_nonneg.mpr (hr₀ α ha).le⟩
    have h := (C'.projection_weightForm_support roots y q hLevi.2).2
    have hn := h (-r) hdomn
    rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_le_neg_iff] at hn
    exact le_antisymm (h r hdomr) hn
  have hry : B₀ r y₀ = B₀ r y := by
    simp only [y₀, y, map_sub, hR _ (Or.inl rfl), hR _ (Or.inr rfl), sub_zero]
  simp only [map_add, LinearMap.add_apply, hry, hrq] at hmain
  have hpair : B₀ p y₀ ≤ B₀ p q := by linarith
  let u := ξ + 2 • C.leviRhoCompact - C.rho roots
  have hsupport := (C.projection_weightForm_support roots u p hp.2).1
  have he : y₀ - u = ζ - ξ := by dsimp only [y₀, u, x]; abel
  have hpos : 0 ≤ B₀ p (y₀ - u) := by rwa [he, D.symmetric.eq p (ζ - ξ)]
  rw [map_sub, hsupport] at hpos
  have hnorm : B₀ q q - B₀ p p = 2 * (B₀ p q - B₀ p p) + B₀ (q - p) (q - p) := by
    have hsymm : B₀ p q = B₀ q p := D.symmetric.eq p q
    simp only [map_sub, LinearMap.sub_apply, hsymm]
    ring
  have hsq : 0 ≤ B₀ (q - p) (q - p) := by
    by_cases he : q = p
    · simp [he, B₀]
    · exact (D.positive _ (sub_ne_zero.mpr he)).le
  refine ⟨by linarith, fun heq ↦ ?_⟩
  by_contra hn
  have hstrict := D.positive _ (sub_ne_zero.mpr hn)
  linarith

/-- A Levi projection computed in any compatible compact Levi chamber
implies dominance and the projected parameter of the determinant shift. -/
theorem determinantShift_dominant_and_compatibleLambdaA_of_leviProjection
    (Eₗ : FiniteCoalgebraDecomposition B) (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ)
    (hξ : C.IsLeviLambdaAInSomePositiveSystem ξ («λ» - Q.rhoU.comp C.includeCompact))
    («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ») :
    C.compactDominant (ξ + C.noncompactShift) ∧
      C.IsCompatibleLambdaA (ξ + C.noncompactShift) «λ» := by
  obtain ⟨H, hreg, had, hc, hLevi⟩ := C.exists_refinement_of_leviProjection _ _ hξ
  let Q' := C.originalParabolicAtPositiveElement H hreg had
  let C' := C.originalBottomLayerCartanAtPositiveElement H hreg had hc
  have hdom : C'.Dominant (fun _ ↦ True) «λ» := by
    refine ⟨«hλ».1, fun α _ hb ↦ ?_⟩
    have hg := had α ((Q'.C.rootBase_isPos_iff α).mp hb)
    rcases hg.eq_or_lt with hzero | hgt
    · have he := hLevi.2.1.2 α hzero.symm hb
      change 0 ≤ D.weightForm («λ» - Q.rhoU.comp C.includeCompact) (C.root α) at he
      rw [map_sub, LinearMap.sub_apply, C.weightForm_rhoU_root_eq_zero α hzero.symm, sub_zero] at he
      exact he
    · exact (C.weightForm_lambdaA_pos_of_positive_grading «λ» «hλ» hq α hgt).le
  have «hλ'» := (C'.isLambdaA_of_leviLambdaA_of_weightShift ξ (ξ + C'.noncompactShift) «λ»
    hLevi rfl hdom hq).1
  exact ⟨C'.determinantShift_compactDominant_of_leviLambdaA Eₗ τ ξ «λ» hτ hLevi hdom hq,
    C'.isCompatibleLambdaA_of_isLambdaA _ _ «hλ'» hq⟩

end ClassicalFPP.BottomLayerCartan
