import SharedGK.Modules.Basic
import ClassicalFPP.TypeATwoBlockHaar
import ClassicalFPP.NormalizedMixedInducing
import ClassicalFPP.RetainedCompactHaarMeasure

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open Matrix Representation MeasureTheory Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace ClassicalFPP.MatrixNormalization

open ClassicalFPP.NormalizedParabolic

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] parabolicChart parabolicLie parabolicComplete parabolicLocallyCompact
attribute [local instance] tangentSplitSumOrder
attribute [local instance] blockParabolicSecondCountable

variable {A D V : Type*} [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [AddCommGroup V] [Module ℂ V]

local notation "Mat" => Matrix (A ⊕ D) (A ⊕ D) ℝ
local notation "m" => typeATwoBlockWeights (Equiv.refl (A ⊕ D))
local notation "P" => cocharacterMatrixStabilizer (B := ℝ) m
local notation "T" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -m i))
local notation "K" => typeAGeneralLinearOrthogonalSubgroup (A ⊕ D)
local notation "Vₖ" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (A ⊕ D) ℝ))
local notation "Iₖ" => 𝓘(ℝ, Vₖ)
local notation "Iₚ" => 𝓘(ℝ, T)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔤" => GroupLieAlgebra Iₘ (GL (A ⊕ D) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ P
local notation "𝔨" => GroupLieAlgebra Iₖ K

local notation "L" => typeAParabolicLeviSubgroup m
local notation "Tₗ" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -m i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -(-m i)))
local notation "Iₗ" => 𝓘(ℝ, Tₗ)
local notation "𝔩" => GroupLieAlgebra Iₗ L

local instance twoBlockOppositeLeviChart : ChartedSpace Tₗ L :=
  typeAParabolicLeviChartedSpace m

local instance twoBlockOppositeLeviLie : LieGroup Iₗ ∞ L := lieGroup_typeAParabolicLevi m

local instance twoBlockOppositeLeviComplete : CompleteSpace Tₗ := FiniteDimensional.complete ℝ _

local instance twoBlockOppositeModuleReal : Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance twoBlockOppositeScalarTower : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

/-- The original two-block real general linear compact realization pairs
the actual normalized parameters ν and -conj ν by its Haar integral. -/
theorem exists_typeATwoBlock_oppositeParameterHaar (j : A ⊕ D) :
    letI : ChartedSpace Vₖ K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    letI : CompactSpace K := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
    let i := Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)
    let dP := LieGroups.homLieHom (P).subtype
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
    let dK := LieGroups.homLieHom (K).subtype (contMDiff_typeAOrthogonal_subtype j)
    ∀ (ρ : Representation ℂ ↥(P ⊓ K) V)
      (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (_hb : b.IsSymm)
      (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (_hσ : ∀ Y v w, b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w) = 0)
      (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ),
    let δ (η : (ℝ × ℝ) →ₗ[ℝ] ℂ) := normalizedParabolicInducingLieAction
      (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
      (normalizedParameterCharacter halfModularCharacter (blockLog (Equiv.refl (A ⊕ D))) η)
      (contMDiff_normalizedBlockCharacter (Equiv.refl (A ⊕ D)) η) σ
    let S := smoothLocallyFinitePart Iₖ (coind i ρ)
    let _ : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    ∀ (α₁ α₂ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule)
      (_hCov₁ : ∀ k X v, S.toRepresentation k (α₁ X v) =
        α₁ (complexifiedGroupAdjoint (I := Iₘ) (K).subtype k X) (S.toRepresentation k v))
      (_hCov₂ : ∀ k X v, S.toRepresentation k (α₂ X v) =
        α₂ (complexifiedGroupAdjoint (I := Iₘ) (K).subtype k X) (S.toRepresentation k v))
      (_hK₁ : ∀ Z : 𝔨, α₁ (1 ⊗ₜ[ℝ] dK Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Iₖ) (coind i ρ)) Z)
      (_hK₂ : ∀ Z : 𝔨, α₂ (1 ⊗ₜ[ℝ] dK Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Iₖ) (coind i ρ)) Z)
      (_hP₁ : ∀ Y (v : S.toSubmodule),
        (α₁ (1 ⊗ₜ[ℝ] dP Y) v).val.val 1 = δ ν (1 ⊗ₜ[ℝ] Y) (v.val.val 1))
      (_hP₂ : ∀ Y (v : S.toSubmodule),
        (α₂ (1 ⊗ₜ[ℝ] dP Y) v).val.val 1 = δ (oppositeParameter ν) (1 ⊗ₜ[ℝ] Y) (v.val.val 1)),
      ∃ H : S.toSubmodule →ₗ⋆[ℂ] S.toSubmodule →ₗ[ℂ] ℂ,
        (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂(Measure.haar : Measure K)) ∧
        H.IsSymm ∧ (∀ k v w, H (S.toRepresentation k v) (S.toRepresentation k w) = H v w) ∧
        ∀ X v w, H (realLieAction α₁ X v) w + H v (realLieAction α₂ X w) = 0 := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : CompleteSpace Vₖ := FiniteDimensional.complete ℝ _
  letI : CompactSpace K := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
  letI : SecondCountableTopology (GL (A ⊕ D) ℝ) :=
    Units.isOpenEmbedding_val.toIsEmbedding.secondCountableTopology
  letI : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set (GL (A ⊕ D) ℝ))
  letI : (Measure.haar : Measure K).IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  intro i dP dK ρ b hb σ hσ ν δ S _ α₁ α₂ hCov₁ hCov₂ hK₁ hK₂ hP₁ hP₂
  apply exists_typeATwoBlock_mixedHaar j ρ b hb
    (fun Y ↦ normalizedParabolicInducingLieAction
      (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
      (normalizedParameterCharacter halfModularCharacter (blockLog (Equiv.refl (A ⊕ D))) ν)
      (contMDiff_normalizedBlockCharacter (Equiv.refl (A ⊕ D)) ν) σ (1 ⊗ₜ[ℝ] Y))
    (fun Y ↦ normalizedParabolicInducingLieAction
      (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
      (normalizedParameterCharacter halfModularCharacter (blockLog (Equiv.refl (A ⊕ D)))
        (oppositeParameter ν))
      (contMDiff_normalizedBlockCharacter (Equiv.refl (A ⊕ D)) (oppositeParameter ν)) σ
        (1 ⊗ₜ[ℝ] Y))
    _ α₁ α₂ hCov₁ hCov₂ hK₁ hK₂ hP₁ hP₂
  intro Y v w
  exact halfModularInducing_mixed_trace
    (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
    (blockLog (Equiv.refl (A ⊕ D))) (contMDiff_blockLog (Equiv.refl (A ⊕ D))) σ b hσ
    (two_re_halfModularDifferential_eq_trace_ad (Equiv.refl (A ⊕ D))) ν Y v w

end ClassicalFPP.MatrixNormalization
