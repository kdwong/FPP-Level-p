import ClassicalFPP.CompactInductionEvaluation
import ClassicalFPP.MatrixCompactPeak
import ClassicalFPP.TypeATwoBlockCompactAtlas
import ClassicalFPP.TypeATwoBlockTangentSplit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothRepresentationRestriction
import ClassicalFPP.RetainedCompactInductionHaarSign

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open Matrix Representation MeasureTheory Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentSplitSumOrder

variable {A D V : Type*} [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [AddCommGroup V] [Module ℂ V]

local notation "e" => Equiv.refl (A ⊕ D)
local notation "m" => typeATwoBlockWeights e
local notation "P" => cocharacterMatrixStabilizer (B := ℝ) m
local notation "K" => typeAGeneralLinearOrthogonalSubgroup (A ⊕ D)
local notation "L" => typeAParabolicLeviSubgroup m
local notation "M" => ↥((K).comap (L).subtype)
local notation "C" => ↥(P ⊓ K)
local notation "N" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so A ℝ)) ×
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so D ℝ))
local notation "Skew" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (A ⊕ D) ℝ))
local notation "Iₙ" => 𝓘(ℝ, N)
local notation "Iₖ" => 𝓘(ℝ, Skew)
local notation "iₗ" => (parabolicCompactLeviEquiv m).toMulEquiv.toMonoidHom
local notation "iₖ" => Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)

local instance evaluationLeviChart : ChartedSpace N M := twoBlockLeviCompactChartedSpaceAll e
local instance evaluationLeviLie : LieGroup Iₙ ∞ M := lieGroup_twoBlockLeviCompactAll e
local instance evaluationIntersectionChart : ChartedSpace N C := twoBlockParabolicCompactChartedSpace e
local instance evaluationIntersectionLie : LieGroup Iₙ ∞ C := lieGroup_twoBlockParabolicCompact e
local instance evaluationIntersectionCompact : CompactSpace C := compactSpace_twoBlockParabolicCompact e
local instance evaluationAmbientSecondCountable : SecondCountableTopology (GL (A ⊕ D) ℝ) :=
  Units.isOpenEmbedding_val.toIsEmbedding.secondCountableTopology
local instance evaluationIntersectionSecondCountable : SecondCountableTopology C :=
  TopologicalSpace.Subtype.secondCountableTopology ((P ⊓ K) : Set (GL (A ⊕ D) ℝ))
local instance evaluationModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance evaluationScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

/-- Evaluation onto the actual Levi coefficient space is surjective. -/
theorem typeATwoBlock_evaluation_surjective (j : A ⊕ D) :
    letI : ChartedSpace Skew K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    ∀ (ρ : Representation ℂ M V), IsSmoothLocallyFinite (I := Iₙ) ρ →
      Function.Surjective
        (fun f : (smoothLocallyFinitePart Iₖ (coind iₖ (ρ.comp iₗ))).toSubmodule ↦ f.val.val 1) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  letI : MeasurableSpace C := borel C
  letI : BorelSpace C := ⟨rfl⟩
  letI : (Measure.haar : Measure C).IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  intro ρ hρ
  obtain ⟨q, hq, hq₀, hq₁, hpeak, hqsm⟩ := exists_orthogonalCompactScalar_peak j
  have hi : Continuous (iₖ : C → K) := continuous_subtype_val.subtype_mk _
  have hρC : IsSmoothLocallyFinite (I := Iₙ) (ρ.comp iₗ) :=
    IsSmoothLocallyFinite.comp hρ iₗ (contMDiff_twoBlockCompactMaps e).1
  exact CompactSections.compactInduced_evaluation_surjective (IC := Iₙ) (IK := Iₖ)
    (Measure.haar : Measure C)
    iₖ hi q hq hq₀ hq₁ (fun c hc ↦ hpeak (iₖ c)
      (fun h ↦ hc (Subtype.ext (congrArg (fun k : K ↦ k.val) h)))) hqsm
    (ρ.comp iₗ) hρC

/-- A nonzero inducing module has a nonzero common compact realization. -/
theorem nontrivial_typeATwoBlockCompactInduction [Nontrivial V] (j : A ⊕ D) :
    letI : ChartedSpace Skew K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    ∀ (ρ : Representation ℂ M V), IsSmoothLocallyFinite (I := Iₙ) ρ →
      Nontrivial (smoothLocallyFinitePart Iₖ (coind iₖ (ρ.comp iₗ))).toSubmodule := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  intro ρ hρ
  exact (typeATwoBlock_evaluation_surjective j ρ hρ).nontrivial

/-- The common Haar form detects both signs of every invariant Hermitian inducing form. -/
theorem typeATwoBlock_Haar_detects_signs (j : A ⊕ D) :
    letI : ChartedSpace Skew K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    letI : CompactSpace K := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
    ∀ (ρ : Representation ℂ M V) (_hρ : IsSmoothLocallyFinite (I := Iₙ) ρ)
      (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (_hb : b.IsSymm)
      (_hM : ∀ k v w, b (ρ k v) (ρ k w) = b v w),
    let S := smoothLocallyFinitePart Iₖ (coind iₖ (ρ.comp iₗ))
    letI : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    ∀ (H : S.toSubmodule →ₗ⋆[ℂ] S.toSubmodule →ₗ[ℂ] ℂ)
      (_hH : ∀ f g, H f g = ∫ k, b (f.val.val k) (g.val.val k) ∂(Measure.haar : Measure K)),
      (∀ v, (b v v).re < 0 → ∃ f, (H f f).re < 0) ∧
      (∀ v, 0 < (b v v).re → ∃ f, 0 < (H f f).re) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : CompactSpace K := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
  letI : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set (GL (A ⊕ D) ℝ))
  letI : CompleteSpace Skew := FiniteDimensional.complete ℝ _
  letI : MeasurableSpace C := borel C
  letI : BorelSpace C := ⟨rfl⟩
  letI : (Measure.haar : Measure C).IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  intro ρ hρ b hb hM S
  letI : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
  intro H hH
  obtain ⟨q, hq, hq₀, hq₁, hpeak, hqsm⟩ := exists_orthogonalCompactScalar_peak j
  have hi : Continuous (iₖ : C → K) := continuous_subtype_val.subtype_mk _
  have hρC : IsSmoothLocallyFinite (I := Iₙ) (ρ.comp iₗ) :=
    IsSmoothLocallyFinite.comp hρ iₗ (contMDiff_twoBlockCompactMaps e).1
  obtain ⟨hneg, hpos⟩ := compactInductionHaar_diagonal_detects_signs (IC := Iₙ) (IK := Iₖ)
    (Measure.haar : Measure C) (Measure.haar : Measure K) iₖ hi q hq hq₀ hq₁
    (fun c hc ↦ hpeak (iₖ c) (fun h ↦ hc (Subtype.ext (congrArg (fun k : K ↦ k.val) h))))
    hqsm (ρ.comp iₗ) hρC
    b hb (fun c ↦ hM (iₗ c))
  constructor
  · intro v hv
    obtain ⟨f, hf⟩ := hneg v hv
    exact ⟨f, by rw [hH]; exact hf⟩
  · intro v hv
    obtain ⟨f, hf⟩ := hpos v hv
    exact ⟨f, by rw [hH]; exact hf⟩

end ClassicalFPP.MatrixNormalization
