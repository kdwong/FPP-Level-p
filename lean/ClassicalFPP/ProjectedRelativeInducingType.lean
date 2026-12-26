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
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

open SectionFour

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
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

/-- Select the intermediate constituent using an isomorphism of the
two ambient inductions. Only its action on the prescribed compact
multiplicity and the uniqueness of the ambient constituent are used. -/
private theorem exists_intermediate_of_inductionIso
    {X : HarishChandraAction P V} (L : GKModule.{u} Q.leviPair)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ)
    (hd : δ.Occurs X.compactAction)
    (hscalar : ∀ x, L.action Q.gradingInLevi x = (ξ C.compactGrading) • x)
    (hfin : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ B T), letI := c; letI := L.coaction; Module.Finite ℂ (Hom ℂ B T L.V))
    (W : GKModule.{u} P.pairCoordinates)
    (e : W ≅ Q.rightCohomologicalInduction Q.degree L)
    (hsubX : GKModule.IsSubquotient X.toGKModule W)
    (huniq : ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible → δ.Occurs Y.coaction →
      GKModule.IsSubquotient Y W → Nonempty (X.toGKModule ≅ Y)) :
    ∃ Y : GKModule.{u} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧ τ.Occurs Y.coaction ∧
      GKModule.IsSubquotient Y L ∧ Nonempty (BottomLayerSubquotient Q Y X) := by
  let Eₐ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.ambientPoints C.ambient_isLinearlyReductive)
  let Eₗ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.leviPoints C.levi_isLinearlyReductive)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hocc : τ.Occurs L.coaction := by
    obtain ⟨M, i, q, hi, hq⟩ := hsubX
    letI := Eₐ.decidable
    letI := Eₗ.decidable
    letI := τ.action
    letI := δ.action
    letI := X.compactAction
    letI := M.coaction
    letI := (Q.rightCohomologicalInduction Q.degree L).coaction
    letI := L.coaction
    obtain ⟨f, hf⟩ := hd
    let p := toComoduleHom (morphism_intertwines q)
    obtain ⟨v, hv⟩ := postcompose_surjective C.ambient_isLinearlyReductive p hq f
    let j := toComoduleHom (morphism_intertwines (i ≫ e.hom))
    have hj : Function.Injective j := (injective_of_mono e.hom).comp hi
    let g := postcompose («U» := Fin δ.dim → ℂ) j v
    have hg : g ≠ 0 := by
      intro hz
      have h₀ : v = 0 := postcompose_injective («U» := Fin δ.dim → ℂ) j hj
        (hz.trans (postcompose («U» := Fin δ.dim → ℂ) j).map_zero.symm)
      apply hf
      rw [← hv, h₀, map_zero]
      rfl
    have hm := C.exists_ambientMultiplicityEquiv_leviMultiplicity_of_grading
      Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
      Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq L δ τ ξ hδ hτ (by
        intro x
        refine (Q.leviDeterminantTwist_apply L.action Q.gradingInLevi x).trans ?_
        exact (congrArg (· + Q.determinantTrace Q.gradingInLevi • x) (hscalar x)).trans
          (add_smul _ _ _).symm)
    obtain ⟨m⟩ := hm
    refine ⟨m g, ?_⟩
    intro hz
    exact hg (m.injective ((Hom.ext (LinearMap.congr_fun hz)).trans (map_zero m).symm))
  have hrelativeSource :=
    C.exists_leviSubquotient_preserving_inducedType Eₐ Eₗ L δ τ ξ hδ hτ hocc hscalar hfin
  obtain ⟨Y, hYHC, hY, hτY, hsub, X', hX', hδX', hsubY, hsubW⟩ := hrelativeSource
  obtain ⟨T, i, q, hi, hq⟩ := hsubW
  obtain ⟨Xiso⟩ := huniq X' hX' hδX' ⟨T, i ≫ e.inv, q, (injective_of_mono e.inv).comp hi, hq⟩
  obtain ⟨S, j, p', hj, hp'⟩ := hsubY
  exact ⟨Y, hYHC, hY, hτY, hsub, ⟨S, j, p' ≫ Xiso.inv, hj, (surjective_of_epi Xiso.inv).comp hp'⟩⟩

/-- The selected constituent of induction from the projected parabolic
is obtained by outer induction from an irreducible subquotient of the
actual relative cohomology, provided the prescribed relative type occurs
at the common outer grading and the fine induction has uniqueness on
the prescribed ambient type. -/
theorem exists_projectedRelativeInducingSubquotient
    {X : HarishChandraAction P V} (Z : GKModule.{u} (Q₁).leviPair)
    (hZ : Z.IsHarishChandra) (lam : Module.Dual ℂ (Q₁).C.h) (hχ : (Q₁).HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ)
    (S₀ : BottomLayerSubquotient Q₁ Z X) (hd : δ.Occurs X.compactAction)
    (hscalar : ∀ x, (U Z).action Q.gradingInLevi x = (ξ C.compactGrading) • x)
    (huniq : ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible → δ.Occurs Y.coaction →
      GKModule.IsSubquotient Y ((Q₁).rightCohomologicalInduction (Q₁).degree Z) →
        Nonempty (X.toGKModule ≅ Y)) :
    ∃ Y : GKModule.{u} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧ τ.Occurs Y.coaction ∧
      GKModule.IsSubquotient Y (U Z) ∧ Nonempty (BottomLayerSubquotient Q Y X) := by
  let C₀ := C.projectedParameterBottomLayerCartan a ha hNonzero hPoints hc
  let E₁ := Classical.choice (nonempty_finiteCoalgebraDecomposition hPoints C₀.levi_isLinearlyReductive)
  letI := E₁.decidable
  let l := CompactHecke.localUnit E₁.summand E₁.internal {E₁.trivial}
  have hl := CompactHecke.integralAtTrivial_left E₁.summand E₁.internal E₁.trivial E₁.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one E₁.summand E₁.internal E₁.trivial E₁.trivial_eq
  have hχ' := hχ
  obtain ⟨p, _, hcentral⟩ := hχ'
  obtain ⟨s, hs⟩ := (Q₁).exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hcentral
  have hfin₁ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ C₁ T) : letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ C₁ T Z.V) :=
    Z.finite_compactHom hZ T c
  have hfin (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ B T) : letI := c; letI := (U Z).coaction; Module.Finite ℂ (Hom ℂ B T (U Z).V) :=
    (N).finite_relativeRightInduction_compactHom hPoints C.leviPoints C₀.levi_isLinearlyReductive
      C.levi_isLinearlyReductive Z (C₀.tangent C₀.compactGrading)
      C₀.levi_inclusion_tangent_compactGrading s hs hfin₁ (R).degree T c
  exact C.exists_intermediate_of_inductionIso (U Z) δ τ ξ hδ hτ hd hscalar hfin
    ((Q₁).rightCohomologicalInduction (Q₁).degree Z) (C.projectedRightInductionStagesIsoObj a ha h Z hZ lam hχ)
    ⟨S₀.source, S₀.inclusion, S₀.quotient, S₀.injective, S₀.surjective⟩ huniq

/-- The selected inducing module with the prescribed compact type,
before any comparison of two parabolics. -/
private theorem exists_inducingData_of_lowest
    {X : HarishChandraAction P V} (hX : X.IsIrreducible)
    (δ : CompactType A₀) (μ b : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    (hb : C.IsLambdaA μ b) (hq : C.ContainsLambdaAParabolic b) :
    ∃ (Z : GKModule.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
      (lam : Module.Dual ℂ Q.C.h), Z.IsHarishChandra ∧ Z.IsIrreducible ∧
      Q.HasLeviInfinitesimalCharacter Z lam ∧ τ.Occurs Z.coaction ∧
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      (∀ v, Z.action Q.gradingInLevi v = ξ C.compactGrading • v) ∧
      Nonempty (BottomLayerSubquotient Q Z X) ∧
      ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
        GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
          δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y) := by
  have hredA := C.ambient_isLinearlyReductive
  have hredB := C.levi_isLinearlyReductive
  let Eₐ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.ambientPoints hredA)
  let Eₗ := Classical.choice (nonempty_finiteCoalgebraDecomposition C.leviPoints hredB)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hdata :=
    C.exists_prescribedLeviNilradicalSubquotient_of_gradedExactness X hX
      (fun _ ↦ hredB) δ μ b hδ hlow.1 hb hq
      (C.prescribedLevi_gradedExactness_of_lowest X hredA hredB δ μ b hlow hδ hb hq)
  obtain ⟨Z, τ, ξ, _, ψ, hZ, hsub, ho, hτ, hshift, _, _, hψ, _⟩ := hdata
  obtain ⟨lam, hχ⟩ := Q.exists_leviInfinitesimalParameter Z ψ hψ
  letI := Eₗ.decidable
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hHC := C.nilradicalCohomologySubquotient_isHarishChandra X hredA hredB l hl h₁
    Q.noncompactRadicalDegree Z hZ hsub
  have hsel := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient
    X C.leviConnected Eₐ Eₗ hredA hredB hX δ μ b hlow hδ hb hq Z lam hχ hZ hsub τ ξ hτ hshift ho
  obtain ⟨s, hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action ψ hψ
  have he := C.grading_scalar_eq_of_leviHighestWeight Z τ ξ hτ ho s hs
  exact ⟨Z, τ, ξ, lam, hHC, hZ, hχ, ho, hτ, hshift,
    fun v ↦ (hs v).trans (congrArg (fun c : ℂ ↦ c • v) he), hsel.1, hsel.2.1⟩

set_option maxHeartbeats 1900000 in
/-- For an ambient lowest type, the fine corresponding module and an
irreducible intermediate inducing module can be chosen together. The
intermediate module contains the prescribed coarse type and induces the
original ambient constituent as a subquotient. -/
theorem exists_projectedRelativeInducingSubquotient_of_lowest
    {X : HarishChandraAction P V} (hX : X.IsIrreducible)
    (δ : CompactType A₀) (μ ξ : C.Weight) (τ : LeviCompactType B)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ a) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    ∃ Z : GKModule.{u} (Q₁).leviPair, Z.IsHarishChandra ∧ Z.IsIrreducible ∧
      Nonempty (BottomLayerSubquotient Q₁ Z X) ∧
      ∃ ξ₀ : C.Weight, μ = ξ₀ + (Cfine).noncompactShift ∧
        (∀ v, Z.action (Q₁).gradingInLevi v = ξ₀ (Cfine).compactGrading • v) ∧
        (∃ (lam : Module.Dual ℂ (Q₁).C.h) (τ₀ : LeviCompactType C₁),
          (Q₁).HasLeviInfinitesimalCharacter Z lam ∧ (Cfine).IsLeviHighestWeight τ₀ ξ₀ ∧ τ₀.Occurs Z.coaction) ∧
      ∃ Y : GKModule.{u} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧ τ.Occurs Y.coaction ∧
        GKModule.IsSubquotient Y (U Z) ∧ Nonempty (BottomLayerSubquotient Q Y X) := by
  let C₀ := C.projectedParameterBottomLayerCartan a ha hNonzero hPoints hc
  have «hλ₀» : C₀.IsLambdaA μ a := «hλ»
  have hq₀ : C₀.ContainsLambdaAParabolic a := C.projectedParameterBottomLayerCartan_contains a ha hNonzero hPoints hc
  have hdata := C₀.exists_inducingData_of_lowest hX δ μ a hlow hδ «hλ₀» hq₀
  obtain ⟨Z, τ₀, ξ₀, lam, hZHC, hZ, hχ, hocc₀, hτ₀, hshift₀, hZscalar, hS₀, huniq⟩ := hdata
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  have hs := C.projectedParameterRadical_split a ha hNonzero h
  have hu : Q.u ≤ (Q₁).u := by
    change Q.u.toSubmodule ≤ (Q₁).u.toSubmodule
    rw [hs]
    exact le_sup_left
  have htrace := SectionFour.NestedNormalizedParabolicData.noncompactShift_eq_on_outerGrading C₀ C hu hs
  have hξ : ξ₀ C.compactGrading = ξ C.compactGrading := by
    have e := LinearMap.congr_fun (hshift₀.symm.trans hshift) C.compactGrading
    change ξ₀ C.compactGrading + C₀.noncompactShift C.compactGrading =
      ξ C.compactGrading + C.noncompactShift C.compactGrading at e
    rw [htrace] at e
    exact add_right_cancel e
  have hscalar (x : (U Z).V) : (U Z).action Q.gradingInLevi x = (ξ C.compactGrading) • x :=
    ((N).relativeRightInduction_gradingInOuterLevi C₀ C Z lam hχ τ₀ ξ₀ hτ₀ hocc₀ (R).degree x).trans
      (congrArg (fun s : ℂ ↦ s • x) hξ)
  have houter := C.exists_projectedRelativeInducingSubquotient a ha h Z hZHC lam hχ δ τ ξ
    (hshift ▸ hδ) hτ (Classical.choice hS₀) hlow.1 hscalar (fun Y hY ho hsy ↦ huniq Y hY hsy ho)
  exact ⟨Z, hZHC, hZ, hS₀, ξ₀, hshift₀, hZscalar, ⟨lam, τ₀, hχ, hτ₀, hocc₀⟩, houter⟩

end ClassicalFPP.BottomLayerCartan
