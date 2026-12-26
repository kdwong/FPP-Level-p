import ClassicalFPP.TypeABlockAdjointTrace
import ClassicalFPP.TypeAOrthogonalTangent
import ClassicalFPP.TwoBlockCompactSplit
import Mathlib.Data.Sum.Order

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Matrix Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] parabolicChart parabolicLie parabolicComplete parabolicLocallyCompact

variable {A D : Type*} [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local instance tangentSplitSumOrder : LinearOrder (A ⊕ D) :=
  inferInstanceAs (LinearOrder (A ⊕ₗ D))

local notation "Mat" => Matrix (A ⊕ D) (A ⊕ D) ℝ
local notation "m" => typeATwoBlockWeights (Equiv.refl (A ⊕ D))
local notation "P" => cocharacterMatrixStabilizer (B := ℝ) m
local notation "T" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -m i))
local notation "K" => typeAGeneralLinearOrthogonalSubgroup (A ⊕ D)
local notation "S[" B "]" => ↥(LieAlgebra.Orthogonal.so (B) ℝ)
local notation "Vₖ" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (A ⊕ D) ℝ))
local notation "Iₖ" => 𝓘(ℝ, Vₖ)
local notation "Iₚ" => 𝓘(ℝ, T)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔤" => GroupLieAlgebra Iₘ (GL (A ⊕ D) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ P
local notation "𝔨" => GroupLieAlgebra Iₖ K
local notation "N" => S[A] × S[D]
local notation "W" => Matrix D A ℝ

/-- The two-block splittings on the original general linear, parabolic and
full orthogonal tangent algebras, preserving their actual inclusion maps. -/
theorem exists_typeATwoBlockTangentSplit (j : A ⊕ D) :
    letI : ChartedSpace Vₖ K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    let dP := LieGroups.homLieHom (P).subtype
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
    let dK := LieGroups.homLieHom (K).subtype (contMDiff_typeAOrthogonal_subtype j)
    let E := LieGroups.unitsLieAlgebraEquiv (A := Mat)
    ∃ (iN : N →ₗ[ℝ] 𝔨) (iW : W →ₗ[ℝ] 𝔨) (rP : 𝔤 →ₗ[ℝ] 𝔭)
      (rW : 𝔤 →ₗ[ℝ] W) (rN : 𝔨 →ₗ[ℝ] N) (sW : 𝔨 →ₗ[ℝ] W),
      dP.toLinearMap.comp rP + (dK.toLinearMap.comp iW).comp rW = LinearMap.id ∧
      iN.comp rN + iW.comp sW = LinearMap.id ∧
      rP.comp dP.toLinearMap = LinearMap.id ∧
      rW.comp dK.toLinearMap = sW ∧
      (∀ C, rN.comp ((LieAlgebra.ad ℝ 𝔨 (iW C)).comp iN) = 0) ∧
      (∀ X, E (dK (iN X)) = Matrix.fromBlocks X.1.val 0 0 X.2.val) ∧
      (∀ C, E (dK (iW C)) = Matrix.fromBlocks 0 (-Cᵀ) C 0) ∧
      (∀ X, E (dP (rP X)) = Matrix.fromBlocks (E X).toBlocks₁₁
        ((E X).toBlocks₁₂ + (E X).toBlocks₂₁ᵀ) 0 (E X).toBlocks₂₂) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  dsimp only
  let dP := LieGroups.homLieHom (P).subtype
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
  let dK := LieGroups.homLieHom (K).subtype (contMDiff_typeAOrthogonal_subtype j)
  let E := LieGroups.unitsLieAlgebraEquiv (A := Mat)
  obtain ⟨EP, hEP⟩ := exists_typeAParabolicLieAlgebraEquiv m
  obtain ⟨EK, hEK⟩ := exists_typeAOrthogonal_matrixLieEquiv j
  obtain ⟨iN, iW, rP, rW, rN, sW, hG, hK, hP, hW, hN, hiN, hiW, hrP⟩ :=
    exists_twoBlockParabolicCompactSplit (𝕜 := ℝ) (A := A) (D := D)
  have hp (Y : 𝔭) : E (dP Y) = (EP Y : Mat) := (hEP Y).symm
  have hk (Y : 𝔨) : E (dK Y) = (EK Y : Mat) := (hEK Y).symm
  refine ⟨EK.symm.toLinearEquiv.toLinearMap.comp iN,
    EK.symm.toLinearEquiv.toLinearMap.comp iW,
    EP.symm.toLinearEquiv.toLinearMap.comp (rP.comp E.toLinearEquiv.toLinearMap),
    rW.comp E.toLinearEquiv.toLinearMap,
    rN.comp EK.toLinearEquiv.toLinearMap,
    sW.comp EK.toLinearEquiv.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro X
    apply E.injective
    have h := DFunLike.congr_fun hG (E X)
    change E (dP (EP.symm (rP (E X))) + dK (EK.symm (iW (rW (E X))))) = E X
    rw [map_add, hp, hk, EP.apply_symm_apply, EK.apply_symm_apply]
    exact h
  · apply LinearMap.ext
    intro X
    apply EK.injective
    change EK (EK.symm (iN (rN (EK X))) + EK.symm (iW (sW (EK X)))) = EK X
    rw [map_add, EK.apply_symm_apply, EK.apply_symm_apply]
    exact DFunLike.congr_fun hK (EK X)
  · apply LinearMap.ext
    intro X
    apply EP.injective
    change EP (EP.symm (rP (E (dP X)))) = EP X
    rw [EP.apply_symm_apply, hp]
    exact DFunLike.congr_fun hP (EP X)
  · apply LinearMap.ext
    intro X
    change rW (E (dK X)) = sW (EK X)
    rw [hk]
    exact DFunLike.congr_fun hW (EK X)
  · intro C
    apply LinearMap.ext
    intro X
    change rN (EK ⁅EK.symm (iW C), EK.symm (iN X)⁆) = 0
    rw [EK.map_lie, EK.apply_symm_apply, EK.apply_symm_apply]
    exact DFunLike.congr_fun (hN C) X
  · intro X
    change E (dK (EK.symm (iN X))) = _
    rw [hk, EK.apply_symm_apply]
    exact hiN X
  · intro C
    change E (dK (EK.symm (iW C))) = _
    rw [hk, EK.apply_symm_apply]
    exact hiW C
  · intro X
    change E (dP (EP.symm (rP (E X)))) = _
    rw [hp, EP.apply_symm_apply]
    exact hrP (E X)

end ClassicalFPP.MatrixNormalization
