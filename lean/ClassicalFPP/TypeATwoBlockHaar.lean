import ClassicalFPP.TypeATwoBlockTangentSplit
import ClassicalFPP.OriginalMixedSplitHaar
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

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] parabolicChart parabolicLie parabolicComplete parabolicLocallyCompact
attribute [local instance] tangentSplitSumOrder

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

/-- The original real general linear two-block compact realization has the
mixed Haar pairing whenever the inducing actions satisfy their trace identity.
The fibre is an arbitrary complex vector space. -/
theorem exists_typeATwoBlock_mixedHaar (j : A ⊕ D) :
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
      (D₁ D₂ : 𝔭 → Module.End ℂ V)
      (_hD : ∀ Y v w, b (D₁ Y v) w + b v (D₂ Y w) =
        (LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y) : ℂ) * b v w),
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
        (α₁ (1 ⊗ₜ[ℝ] dP Y) v).val.val 1 = D₁ Y (v.val.val 1))
      (_hP₂ : ∀ Y (v : S.toSubmodule),
        (α₂ (1 ⊗ₜ[ℝ] dP Y) v).val.val 1 = D₂ Y (v.val.val 1)),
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
  intro i dP dK ρ b hb D₁ D₂ hD S _ α₁ α₂ hCov₁ hCov₂ hK₁ hK₂ hP₁ hP₂
  obtain ⟨iN, iW, rP, rW, rN, sW, hG, hK, hP, hW, hN, _⟩ :=
    exists_typeATwoBlockTangentSplit (A := A) (D := D) j
  have hai : Function.Injective dP := by
    have hleft : Function.LeftInverse rP dP := DFunLike.congr_fun hP
    exact hleft.injective
  have hid : Function.Injective (LieGroups.homLieDifferential
      (I := Iₘ) (J := Iₘ) (MonoidHom.id (GL (A ⊕ D) ℝ))) := by
    rw [LieGroups.homLieDifferential_id]
    exact Function.injective_id
  exact ClassicalFPP.CompactSections.exists_invariantHaarPairing_of_original_mixed_split
    (P).subtype (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
    (K).subtype (contMDiff_typeAOrthogonal_subtype j)
    (Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)) ρ
    hai iN iW rP rW rN sW hG hK hP hW
    trace_generalLinear_lie_ad (trace_typeAOrthogonal_lie_ad j) hN
    (Measure.haar : Measure K) (MonoidHom.id (GL (A ⊕ D) ℝ)) contMDiff_id hid
    b hb D₁ D₂ hD α₁ α₂ hCov₁ hCov₂ hK₁ hK₂ hP₁ hP₂

end ClassicalFPP.MatrixNormalization
