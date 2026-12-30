import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourStagedEvaluation
import ClassicalFPP.SectionFourZeroPrincipalTemperedStage

/-! The original minimal inducing datum inside a split flag Levi. -/

noncomputable section

open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

section InverseCharacter

variable {D h k : Type} [CommRing D] [HopfAlgebra ℂ D]
  [LieRing h] [LieAlgebra ℂ h] [LieRing k] [LieAlgebra ℂ k]
  {J : GKCoordinates D h} {K : GKCoordinates D k}
  (j : h →ₗ⁅ℂ⁆ k) (hj : j.comp J.inclusion = K.inclusion)
  (ha : (j.toLinearMap.rTensor D).comp J.adjoint.coact = K.adjoint.coact.comp j.toLinearMap)
  (ρ χ : PairCharacter K) (hρ : (ρ.value : D) = 1) (hχ : (χ.value : D) = 1)

private def stageSumCharacter : PairCharacter K :=
  PairCharacter.finiteTrivialSum (fun i : Bool ↦ if i then χ else ρ)
    (fun i ↦ by
      cases i
      · exact hρ
      · exact hχ)

private def stageInverseCharacter : PairCharacter J :=
  (OrdinaryInduction.trivialCompactScale K (stageSumCharacter ρ χ hρ hχ) (fun x ↦ by
    calc
      _ = tangentFunctional D x (1 : D) := (stageSumCharacter ρ χ hρ hχ).tangent x
      _ = 0 := by
        change Coalgebra.counit (R := ℂ) (x.val 1) = 0
        rw [x.val.map_one_eq_zero, map_zero]) (-1)).pullbackAlong j hj ha

private theorem stageInverseCharacter_differential (x : h) :
    (stageInverseCharacter j hj ha ρ χ hρ hχ).differential x =
      -(ρ.differential (j x) + χ.differential (j x)) := by
  have h (u : k) : (stageSumCharacter ρ χ hρ hχ).differential u =
      ρ.differential u + χ.differential u := by
    change (∑ i : Bool, (if i then χ else ρ).differential.toLinearMap) u = _
    simp [Fintype.sum_bool] <;> exact add_comm _ _
  change (-1 : ℂ) * (stageSumCharacter ρ χ hρ hχ).differential (j x) = _
  rw [h, neg_one_mul]

end InverseCharacter

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (c : Fin n → ℝ)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c

private local instance : Module.Free ℂ C := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ C := Module.Flat.of_free
private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free

local notation "L" => lemma47OriginalSplitLeviLie n c
local notation "P" => lemma47SplitLeviPair c
local notation "r" => lemma47SplitCompactComplexRestriction c
local notation "s" => zeroSignRestriction n

local notation "S" => zeroPrincipalStageParabolic c

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)

section Comparison

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "p" => lemma47OriginalSplitParabolicLie n c
local notation "K" => originalSymplecticCartanPair n
local notation "N" => zeroOrdinaryNormalizedData n
local notation "F" => lemma47SplitNormalizedData c
local notation "M" => zeroPrincipalStageNormalizedData c f hf

set_option maxHeartbeats 400000 in
/-- Normalized algebraic induction through the actual coarse split
Levi, with the original finite sign coefficient and the composite
ordinary inducing evaluation. -/
theorem zeroPrincipalStage_existsIso
    (h : ∀ (i j : Fin n ⊕ Fin n), w c i < w c j →
      w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j)
    (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = -φ x)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (hν : ∀ i, ν (Pi.single i 1) = φ (c i))
    (Z : Representations.{0} (zeroSignCartanPair n)) :
    let χ := zeroPrincipalStageParameter c φ
    let ξ := zeroPrincipalStageZeroCharacter c f hf
    let χ₀ := zeroSplitParameterCharacter n ν
    (F).StagedEvaluation (M) (K).preservesBracket
      (zeroPrincipalStage_levi_preservesBracket c) χ ξ Z (N) χ₀ := by
  intro χ ξ χ₀
  let j : L →ₗ⁅ℂ⁆ p := LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n c)
  let a := LieSubalgebra.inclusion (zeroPrincipalStage_parabolic_le c h)
  let b := zeroPrincipalStage_projection c h
  let k := zeroPrincipalStage_inclusion c
  have hj : j.comp (P).inclusion = (lemma47SplitParabolicPair c).inclusion := rfl
  have hj' : (j.toLinearMap.rTensor C).comp (P).adjoint.coact =
      (lemma47SplitParabolicPair c).adjoint.coact.comp j.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply (Module.Flat.rTensor_preserves_injective_linearMap («M» := C) (p).incl.toLinearMap
      Subtype.val_injective)
    change (p).incl.toLinearMap.rTensor C (j.toLinearMap.rTensor C ((P).adjoint.coact x)) =
      (p).incl.toLinearMap.rTensor C ((lemma47SplitParabolicPair c).adjoint.coact (j x))
    rw [← LinearMap.rTensor_comp_apply]
    change (L).incl.toLinearMap.rTensor C ((P).adjoint.coact x) = _
    exact (LinearMap.congr_fun (lemma47SplitLeviPair_adjoint c) x).trans
      (LinearMap.congr_fun (lemma47SplitParabolicPair_adjoint c) (j x)).symm
  let ψ := stageInverseCharacter j hj hj' (F).halfDensity χ (F).compact_trivial rfl
  have hsection : (lemma47OriginalSplitLeviProjection n c).comp j = LieHom.id := by
    apply LieHom.ext
    intro v
    exact lemma47OriginalSplitLeviProjection_retraction n c v
  have hr := congrArg (fun t : A →ₐc[ℂ] B ↦ t.toCoalgHom.toLinearMap) hf
  have hd (z : zeroSplitParabolic n) :
      (N).halfDensity.differential z + χ₀.differential z =
        (F).halfDensity.differential (a z) + χ.differential (a z) +
          ((M).halfDensity.differential (b z) + ξ.differential (b z)) := by
    have hχ : χ.differential (a z) = χ₀.differential z :=
      zeroPrincipalStageParameter_restrict c φ hφ ν hν (zeroPrincipalStage_parabolic_le c h) z
    have hξ : ξ.differential (b z) = 0 :=
      zero_mul ((M).halfDensity.differential (b z))
    have hparam := hχ.symm.trans
      ((add_zero _).symm.trans (congrArg (fun x : ℂ ↦ χ.differential (a z) + x) hξ.symm))
    exact (congrArg₂ (fun x y : ℂ ↦ x + y)
      (zeroPrincipalStage_halfDensity_add c f hf h z) hparam).trans (add_add_add_comm _ _ _ _)
  have hdNil (u : p) (hu : lemma47OriginalSplitLeviProjection n c u = 0) :
      (F).halfDensity.differential u + χ.differential u = 0 := by
    obtain ⟨x, y, rfl⟩ := lemma47SplitLeviProjection_kernel_exists_bracket c u hu
    have hzero (z₁ z₂ : ℂ) : ⁅z₁, z₂⁆ = 0 := sub_eq_zero.mpr (mul_comm z₁ z₂)
    exact (congrArg₂ (fun x y : ℂ ↦ x + y)
      (((F).halfDensity.differential.map_lie x y).trans (hzero _ _))
      ((χ.differential.map_lie x y).trans (hzero _ _))).trans (add_zero _)
  have hψd := stageInverseCharacter_differential j hj hj' (F).halfDensity χ (F).compact_trivial rfl
  have hIso := (F).stagedEvaluation_of_nested_parabolics (M) (K).preservesBracket
    (zeroPrincipalStage_levi_preservesBracket c) χ ξ Z (N) χ₀ j hsection
    (lemma47SplitLeviPair_inclusion c) (lemma47SplitLeviPair_adjoint c)
    a b k rfl rfl rfl rfl (zeroPrincipalStage_radical_le c h)
    hr hd hdNil ψ rfl hψd rfl rfl rfl
    (lemma47_original_parabolic_compact_tangent_span n c)
    (zeroPrincipalStage_tangent_span c (zeroPrincipalStage_parabolic_le c h))
  with_reducible assumption

end Comparison

end ClassicalFPP.SectionFour
