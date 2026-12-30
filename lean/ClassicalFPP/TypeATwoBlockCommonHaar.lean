import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.TypeATwoBlockCompactAtlas
import ClassicalFPP.TypeATwoBlockOppositeHaar
import ClassicalFPP.OriginalParameterAffine
import ClassicalFPP.PositiveCompactHaarForm
import ClassicalFPP.RetainedTypeAParabolicOrthogonalTangent

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

open Matrix Representation MeasureTheory Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace ClassicalFPP.MatrixNormalization

open ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] parabolicChart parabolicLie parabolicComplete parabolicLocallyCompact
attribute [local instance] tangentSplitSumOrder blockParabolicSecondCountable

variable {A D V : Type*} [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [AddCommGroup V] [Module ℂ V]

local notation "e" => Equiv.refl (A ⊕ D)
local notation "Mat" => Matrix (A ⊕ D) (A ⊕ D) ℝ
local notation "m" => typeATwoBlockWeights e
local notation "P" => cocharacterMatrixStabilizer (B := ℝ) m
local notation "T" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -m i))
local notation "K" => typeAGeneralLinearOrthogonalSubgroup (A ⊕ D)
local notation "Vₖ" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (A ⊕ D) ℝ))
local notation "N" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so A ℝ)) ×
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so D ℝ))
local notation "Iₙ" => 𝓘(ℝ, N)
local notation "Iₖ" => 𝓘(ℝ, Vₖ)
local notation "Iₚ" => 𝓘(ℝ, T)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔤" => GroupLieAlgebra Iₘ (GL (A ⊕ D) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ P
local notation "𝔨" => GroupLieAlgebra Iₖ K
local notation "L" => typeAParabolicLeviSubgroup m
local notation "M" => ↥((K).comap (L).subtype)
local notation "C" => ↥(P ⊓ K)
local notation "Tₗ" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -m i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -(-m i)))
local notation "Iₗ" => 𝓘(ℝ, Tₗ)
local notation "𝔩" => GroupLieAlgebra Iₗ L
local notation "kₗ" => ((K).comap (L).subtype).subtype
local notation "iₗ" => (parabolicCompactLeviEquiv m).toMulEquiv.toMonoidHom
local notation "iₖ" => Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)

private theorem commonHaarTangentSpan (j : A ⊕ D) :
    letI : ChartedSpace Vₖ K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    Function.Surjective
      ((LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (P).subtype).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) (K).subtype).toLinearMap) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  have hm := antitone_typeATwoBlockWeights e (fun a d ↦ by
    change (toLex (.inl a) : A ⊕ₗ D) < toLex (.inr d)
    exact Sum.Lex.sep a d)
  exact surjective_typeAParabolicOrthogonal_tangentSum j hm

local instance commonHaarLeviChart : ChartedSpace Tₗ L := typeAParabolicLeviChartedSpace m
local instance commonHaarLeviLie : LieGroup Iₗ ∞ L := lieGroup_typeAParabolicLevi m
local instance commonHaarCompactLeviChart : ChartedSpace N M := twoBlockLeviCompactChartedSpaceAll e
local instance commonHaarCompactLeviLie : LieGroup Iₙ ∞ M := lieGroup_twoBlockLeviCompactAll e
local instance commonHaarCompactLeviCompact : CompactSpace M := compactSpace_twoBlockLeviCompactAll e
local instance commonHaarIntersectionChart : ChartedSpace N C := twoBlockParabolicCompactChartedSpace e
local instance commonHaarIntersectionLie : LieGroup Iₙ ∞ C := lieGroup_twoBlockParabolicCompact e
local instance commonHaarIntersectionCompact : CompactSpace C := compactSpace_twoBlockParabolicCompact e
local instance commonHaarCompactComplete : CompleteSpace N := FiniteDimensional.complete ℝ _
local instance commonHaarLeviComplete : CompleteSpace Tₗ := FiniteDimensional.complete ℝ _
local instance commonHaarModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance commonHaarScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

/-- The actual two-block real general linear induction of an original Levi
Harish-Chandra module has a common compact realization and mixed Haar form
at all opposite normalized parameters. The original actions are constructed. -/
private def TwoBlockCommonHaar (j : A ⊕ D) : Prop :=
    letI : ChartedSpace Vₖ K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    letI : CompactSpace K := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
    ∀ (ρ : Representation ℂ M V) (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (_h : SmoothCompactCompatibility (IG := Iₗ) (IK := Iₙ) kₗ ρ σ)
      (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
      (_hb : IsInvariantHermitianForm ρ (realLieAction σ) b),
    let δ (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) := normalizedParabolicInducingLieAction
      (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
      (contMDiff_normalizedBlockCharacter e ν) σ
    let S := smoothLocallyFinitePart Iₖ (coind iₖ (ρ.comp iₗ))
    letI : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    let π := S.toRepresentation
    ∃ α : ((ℝ × ℝ) →ₗ[ℝ] ℂ) → ((ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule),
      (∀ ν u X (f : S.toSubmodule), π u (α ν X f) =
        α ν (complexifiedGroupAdjoint (I := Iₘ) (K).subtype u X) (π u f)) ∧
      (∀ ν (Z : 𝔨), α ν (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
          (I := Iₖ) (J := Iₘ) (K).subtype Z) =
        smoothLocallyFiniteDifferential
          (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ) (coind iₖ (ρ.comp iₗ))) Z) ∧
      (∀ ν (Y : 𝔭) (f : S.toSubmodule),
        (α ν (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (P).subtype Y) f).val.val 1 =
          δ ν (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) ∧
      (∀ (ν η : (ℝ × ℝ) →ₗ[ℝ] ℂ) (z : ℂ) (X : ℂ ⊗[ℝ] 𝔤),
        α (ν + z • η) X = α ν X + z • (α (ν + η) X - α ν X)) ∧
      ∃ H : S.toSubmodule →ₗ⋆[ℂ] S.toSubmodule →ₗ[ℂ] ℂ,
        (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂(Measure.haar : Measure K)) ∧
        H.IsSymm ∧ (∀ k v w, H (π k v) (π k w) = H v w) ∧
        ((∀ v ≠ 0, 0 < (b v v).re) → ∀ v ≠ 0, 0 < (H v v).re) ∧
        ∀ ν X v w, H (realLieAction (α ν) X v) w +
          H v (realLieAction (α (oppositeParameter ν)) X w) = 0

theorem exists_typeATwoBlock_parameterActions_commonHaar (j : A ⊕ D) :
    TwoBlockCommonHaar (V := V) j := by
  unfold TwoBlockCommonHaar
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : CompactSpace K := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
  letI : CompleteSpace Vₖ := FiniteDimensional.complete ℝ _
  letI : SecondCountableTopology (GL (A ⊕ D) ℝ) :=
    Units.isOpenEmbedding_val.toIsEmbedding.secondCountableTopology
  letI : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set (GL (A ⊕ D) ℝ))
  letI : (Measure.haar : Measure K).IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  intro ρ σ h b hb δ S
  letI : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
  intro π
  let W := S.toSubmodule
  have hP := (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
  have hK := contMDiff_typeAOrthogonal_subtype j
  have hC := (contMDiff_twoBlockCompactMaps e).2.2
  have hi := (contMDiff_twoBlockCompactMaps e).1
  have hspan := commonHaarTangentSpan (A := A) (D := D) j
  have hid : Function.Injective (LieGroups.homLieDifferential
      (I := Iₘ) (J := Iₘ) (MonoidHom.id (GL (A ⊕ D) ℝ))) := by
    rw [LieGroups.homLieDifferential_id]
    exact Function.injective_id
  have hacts := exists_affine_parameterCompactLieActions
    (EG := Mat) (EB := T) (EP := T) (EK := Vₖ) (EC := N) (EL := Tₗ) (EM := N)
    P P K le_rfl hP hK hC hspan
    (MonoidHom.id (GL (A ⊕ D) ℝ)) contMDiff_id hid
    (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
    kₗ iₗ hi (parabolicCompactLeviEquiv_retraction m) ρ σ h
    (blockLog e) (contMDiff_blockLog e) (blockLog_comp_compact_eq_one e)
  let α : ((ℝ × ℝ) →ₗ[ℝ] ℂ) → ((ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ W) := Classical.choose hacts
  have hCov := (Classical.choose_spec hacts).1
  have hActK := (Classical.choose_spec hacts).2.1
  have hActP := (Classical.choose_spec hacts).2.2.1
  have hAff := (Classical.choose_spec hacts).2.2.2
  apply Exists.intro α
  refine And.intro hCov (And.intro hActK (And.intro hActP (And.intro hAff ?_)))
  have hhaar := exists_compactInductionHaarHermitianForm
    (IK := Iₖ) iₖ (ρ.comp iₗ) (Measure.haar : Measure K) b hb.1
  let H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := Classical.choose hhaar
  have hH := (Classical.choose_spec hhaar).1
  have hsym := (Classical.choose_spec hhaar).2.1
  have hHK := (Classical.choose_spec hhaar).2.2
  refine ⟨H, hH, hsym, hHK, ?_, ?_⟩
  · intro hpos
    exact compactHaarForm_positive iₖ (ρ.comp iₗ) (Measure.haar : Measure K) b hpos H hH
  · intro ν
    have hν := exists_typeATwoBlock_oppositeParameterHaar j
      (ρ.comp iₗ) b hb.1 σ hb.2.2 ν (α ν) (α (oppositeParameter ν))
      (hCov ν) (hCov (oppositeParameter ν)) (hActK ν) (hActK (oppositeParameter ν))
      (hActP ν) (hActP (oppositeParameter ν))
    let Hν : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := Classical.choose hν
    have hHν := (Classical.choose_spec hν).1
    have hLν := (Classical.choose_spec hν).2.2.2
    have heq : Hν = H := by
      ext v w
      exact (hHν v w).trans (hH v w).symm
    change ∀ X v w, Hν (realLieAction (α ν) X v) w +
      Hν v (realLieAction (α (oppositeParameter ν)) X w) = 0 at hLν
    rwa [heq] at hLν

end ClassicalFPP.MatrixNormalization
