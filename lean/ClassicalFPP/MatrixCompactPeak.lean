import ClassicalFPP.TypeAOrthogonalAllCharts
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFaithfulPeak
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarMeasure
import Mathlib.LinearAlgebra.Matrix.ToLin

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

variable {K E H J : Type*} [Group K] [Fintype J] [DecidableEq J]

/-- The complex defining representation associated with real matrices. -/
def realMatrixComplexRepresentation (Q : K →* Matrix J J ℝ) :
    Representation ℂ K (J → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix J J ℂ ≃ₐ[ℂ] Module.End ℂ (J → ℂ)).toAlgHom.toMonoidHom.comp
    ((algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp Q)

theorem realMatrixComplexRepresentation_injective (Q : K →* Matrix J J ℝ)
    (hQ : Function.Injective Q) : Function.Injective (realMatrixComplexRepresentation Q) := by
  intro x y h
  apply hQ
  have hm := (Matrix.toLinAlgEquiv' : Matrix J J ℂ ≃ₐ[ℂ] Module.End ℂ (J → ℂ)).injective h
  ext a b
  exact Complex.ofReal_injective (congrArg (fun M : Matrix J J ℂ ↦ M a b) hm)

/-- Smooth real matrix entries give a smooth complex defining representation. -/
theorem isSmoothFinite_realMatrixComplexRepresentation
    [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
    (Q : K →* Matrix J J ℝ)
    (hQ : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun k ↦ Q k a b)) :
    IsSmoothFiniteRepresentation (I := I) inferInstance (realMatrixComplexRepresentation Q) := by
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  apply (isSmoothFiniteRepresentation_iff_contMDiff inferInstance
    (realMatrixComplexRepresentation Q) (LinearEquiv.refl ℂ (J → ℂ))).mpr
  intro v
  apply contMDiff_pi_space.mpr
  intro a
  change ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k ↦ ∑ b, (Q k a b : ℂ) * v b)
  apply contMDiff_finsetSum
  intro b _
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp (hQ a b)).mul contMDiff_const

local notation "O" => typeAGeneralLinearOrthogonalSubgroup J
local notation "Skew" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The full orthogonal group has a smooth finite scalar coefficient peaking at the identity. -/
theorem exists_orthogonalCompactScalar_peak (j : J) :
    letI : ChartedSpace Skew O := typeAOrthogonalChartedSpace j
    letI : LieGroup 𝓘(ℝ, Skew) ∞ O := lieGroup_typeAOrthogonal j
    ∃ q : O → ℝ, Continuous q ∧ (∀ k, 0 ≤ q k) ∧ q 1 = 1 ∧
      (∀ k ≠ 1, q k < 1) ∧
      trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
        smoothLocallyFinitePart 𝓘(ℝ, Skew) (coind (1 : PUnit.{1} →* O)
          (Representation.trivial ℂ PUnit.{1} ℂ)) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  letI : CompactSpace O := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
  letI : MeasurableSpace O := borel O
  letI : BorelSpace O := ⟨rfl⟩
  letI : SecondCountableTopology (GL J ℝ) :=
    Units.isOpenEmbedding_val.toIsEmbedding.secondCountableTopology
  letI : SecondCountableTopology O :=
    TopologicalSpace.Subtype.secondCountableTopology (O : Set (GL J ℝ))
  letI : (Measure.haar : Measure O).IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  letI : Nonempty J := ⟨j⟩
  let Q : O →* Matrix J J ℝ := (Units.coeHom (Matrix J J ℝ)).comp (O).subtype
  have hmat : ContMDiff 𝓘(ℝ, Skew) 𝓘(ℝ, Matrix J J ℝ) ∞ Q :=
    Units.contMDiff_val.comp (contMDiff_typeAOrthogonal_subtype j)
  have hQ (a b : J) : ContMDiff 𝓘(ℝ, Skew) 𝓘(ℝ, ℝ) ∞ (fun k ↦ Q k a b) := by
    let l : Matrix J J ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj b : (J → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.proj a : Matrix J J ℝ →ₗ[ℝ] (J → ℝ))).toContinuousLinearMap
    exact l.contMDiff.comp hmat
  have hfaith : Function.Injective Q := Units.val_injective.comp Subtype.val_injective
  exact exists_smoothCompactScalar_peak_of_faithful (Measure.haar : Measure O)
    (realMatrixComplexRepresentation Q) inferInstance
    (isSmoothFinite_realMatrixComplexRepresentation Q hQ)
    (realMatrixComplexRepresentation_injective Q hfaith)

end ClassicalFPP.MatrixNormalization
