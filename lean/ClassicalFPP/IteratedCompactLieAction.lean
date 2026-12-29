import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.NestedLeviCompactAction
import ClassicalFPP.SmoothTwoBlockCompactAction

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator ContDiff Manifold TensorProduct

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedLeviStageChartedSpace lieGroup_nestedLeviStage
  twoBlockLeviCompactChartedSpaceAll lieGroup_twoBlockLeviCompactAll
  nestedLeviCompactChartedSpace lieGroup_nestedLeviCompact
  compactSpace_nestedLeviCompact
  locallyCompactSpace_nestedLeviStage secondCountableTopology_nestedLeviStage

run_cmd Lean.modifyEnv fun env ↦
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_iteratedNormalizedCompactLieActions"

private local instance actionFiniteComplete (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private local instance actionLeviChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))
      (typeAParabolicLeviSubgroup m) := typeAParabolicLeviChartedSpace m

private local instance actionLeviLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))) ∞
      (typeAParabolicLeviSubgroup m) := lieGroup_typeAParabolicLevi m

private local instance actionReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance actionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "M[" e "]" => (K[J]).comap (L[e]).subtype
local notation "D[" e "," f "]" => matrixParabolicInLevi m[e] n[e,f]
local notation "C[" e "," f "]" => ↥(D[e,f] ⊓ M[e])
local notation "R[" e "]" => (Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m[e] i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m[e] i)))
local notation "S[" X "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (X) ℝ))
local notation "T[" f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m[f] i))
local notation "I_L[" e "]" => 𝓘(ℝ, ↥R[e])
local notation "I_D[" f "]" => 𝓘(ℝ, Matrix A A ℝ × T[f])
local notation "I_M" => 𝓘(ℝ, S[A] × S[D])
local notation "I_C" => 𝓘(ℝ, S[A] × (S[B] × S[C]))
local notation "I_F[" e "," f "]" => 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ
  (fun i ↦ -n[e,f] i) ⊓ Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-n[e,f] i))))
local notation "c_D[" e "," f "]" => Subgroup.inclusion
  (show D[e,f] ⊓ M[e] ≤ D[e,f] from inf_le_left)
local notation "c_M[" e "," f "]" => Subgroup.inclusion
  (show D[e,f] ⊓ M[e] ≤ M[e] from inf_le_right)

attribute [local irreducible] HasSmoothTwoBlockCompactLieAction smoothLocallyFinitePart

set_option diagnostics true in
/-- The complete iterated ambient action exists without finite generation of the intermediate module. -/
theorem exists_iteratedNormalizedCompactLieActions
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ρ : Representation ℂ C[e,f] V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_F[e,f]
      (typeAParabolicLeviSubgroup n[e,f])) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : SmoothCompactCompatibility (IG := I_F[e,f]) (IK := I_C)
      ((matrixStageRetraction m[e] n[e,f]).comp c_D[e,f]) ρ σ)
    (μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    let δ := normalizedParabolicInducingLieAction (IP := I_D[f]) (IL := I_F[e,f])
      (matrixStageRetraction m[e] n[e,f]) (contMDiff_matrixStageRetraction_nested e f)
      (normalizedParameterCharacter halfModularCharacter
        ((blockLog f).comp (nestedLeviStageSecond e f)) μ)
      (contMDiff_normalizedLeviStageCharacter e f μ) σ
    let S := smoothLocallyFinitePart I_M (coind c_M[e,f] ρ)
    let W := S.toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV c_M[e,f] ρ) W
    let π := S.toRepresentation
    ∃ τ : (ℂ ⊗[ℝ] GroupLieAlgebra I_L[e] L[e]) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ k X (v : W), π k (τ X v) =
        τ (complexifiedGroupAdjoint (I := I_L[e]) (M[e]).subtype k X) (π k v)) ∧
      (∀ Z, τ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
        (I := I_M) (J := I_L[e]) (M[e]).subtype Z) =
        smoothLocallyFiniteDifferential
          (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I_M) (coind c_M[e,f] ρ)) Z) ∧
      (∀ Y (v : W), (τ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
        (I := I_D[f]) (J := I_L[e]) (D[e,f]).subtype Y) v).val.val 1 =
        δ (1 ⊗ₜ[ℝ] Y) (v.val.val 1)) ∧
      (∀ ν : (ℝ × ℝ) →ₗ[ℝ] ℂ, HasSmoothTwoBlockCompactLieAction (V := W) e π τ ν) := by
  trace "Entered the iterated action proof."
  intro δ S W _ π
  trace "Introduced the compact realizations."
  have hn := exists_normalizedNestedLeviCompactLieAction e f ρ σ h μ
  trace "Applied the intermediate action theorem."
  unfold HasNestedLeviCompactLieAction at hn
  obtain ⟨τ, hCov, hK, hP⟩ := hn
  trace "Obtained the intermediate action."
  refine ⟨τ, hCov, hK, hP, ?_⟩
  trace "Applying the outer action theorem."
  exact exists_smoothTwoBlockCompactLieAction e π
    (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I_M) (coind c_M[e,f] ρ))
    τ hK hCov
  trace "Completed the iterated action proof."

end ClassicalFPP.MatrixNormalization
