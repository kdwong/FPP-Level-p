import ClassicalFPP.SmoothParabolicCompactCompatibility
import ClassicalFPP.CoinducedCompatibleDomainEquiv
import ClassicalFPP.CompactActionEquivTransport
import ClassicalFPP.TypeATwoBlockCompactAtlas
import ClassicalFPP.TypeABlockDifferential
import ClassicalFPP.WeightedParabolicTangent
import ClassicalFPP.RetainedOriginalParabolicCompactLieAction

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Matrix Representation Langlands.RealCoveringGroups
open ClassicalFPP.NormalizedParabolic ClassicalFPP.CompactSections
open scoped Matrix.Norms.Operator ContDiff Manifold TensorProduct

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] twoBlockLeviCompactChartedSpaceAll lieGroup_twoBlockLeviCompactAll
  twoBlockParabolicCompactChartedSpace lieGroup_twoBlockParabolicCompact
  compactSpace_twoBlockLeviCompactAll compactSpace_twoBlockParabolicCompact
  locallyCompactSpace_typeAParabolic secondCountableTopology_typeAGeneralLinear

run_cmd Lean.modifyEnv fun env ↦
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_smoothTwoBlockCompactLieAction"

private local instance blockFiniteComplete (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private local instance blockReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance blockTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private local instance blockParabolicChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))
      (cocharacterMatrixStabilizer (B := ℝ) m) := typeAParabolicChartedSpace m

private local instance blockParabolicLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))) ∞
      (cocharacterMatrixStabilizer (B := ℝ) m) := lieGroup_typeAParabolic m

private local instance blockLeviChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))
      (typeAParabolicLeviSubgroup m) := typeAParabolicLeviChartedSpace m

private local instance blockLeviLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))) ∞
      (typeAParabolicLeviSubgroup m) := lieGroup_typeAParabolicLevi m

private local instance blockOrthogonalChart {I : Type*} [Fintype I] [LinearOrder I] :
    ChartedSpace ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))
      (typeAGeneralLinearOrthogonalSubgroup I) := orthogonalChartedSpaceAll

private local instance blockOrthogonalLie {I : Type*} [Fintype I] [LinearOrder I] :
    LieGroup 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))) ∞
      (typeAGeneralLinearOrthogonalSubgroup I) := lieGroup_orthogonalAll

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "M[" e "]" => (K).comap (L[e]).subtype
local notation "C[" e "]" => ↥(P[e] ⊓ K)
local notation "T[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m[e] i))
local notation "T_L[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m[e] i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m[e] i)))
local notation "S[" X "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (X) ℝ))
local notation "I_G" => 𝓘(ℝ, Matrix J J ℝ)
local notation "I_P[" e "]" => 𝓘(ℝ, T[e])
local notation "I_L[" e "]" => 𝓘(ℝ, T_L[e])
local notation "I_K" => 𝓘(ℝ, S[J])
local notation "I_M" => 𝓘(ℝ, S[A] × S[D])
local notation "j[" e "]" => (L[e]).subtype.subgroupComap K
local notation "c_P[" e "]" => Subgroup.inclusion (show P[e] ⊓ K ≤ P[e] from inf_le_left)
local notation "c_K[" e "]" => Subgroup.inclusion (show P[e] ⊓ K ≤ K from inf_le_right)

/-- The original normalized ambient action on the compact Levi realization. -/
def HasSmoothTwoBlockCompactLieAction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (ρ : Representation ℂ M[e] V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_L[e] L[e]) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) : Prop :=
    let δ := normalizedParabolicInducingLieAction (IP := I_P[e]) (IL := I_L[e])
      (typeAParabolicLeviRetraction m[e]) (contMDiff_typeAParabolicLeviRetraction m[e])
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
      (contMDiff_normalizedBlockCharacter e ν) σ
    let S := smoothLocallyFinitePart I_K (coind j[e] ρ)
    let W := S.toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV j[e] ρ) W
    let π := S.toRepresentation
    ∃ Γ : (ℂ ⊗[ℝ] GroupLieAlgebra I_G (GL J ℝ)) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ k X (v : W), π k (Γ X v) =
        Γ (complexifiedGroupAdjoint (I := I_G) (K).subtype k X) (π k v)) ∧
      (∀ Z, Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := I_K) (J := I_G) (K).subtype Z) =
        smoothLocallyFiniteDifferential
          (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I_K) (coind j[e] ρ)) Z) ∧
      (∀ Y (v : W), (Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
        (I := I_P[e]) (J := I_G) (P[e]).subtype Y) v).val.val 1 =
        δ (1 ⊗ₜ[ℝ] Y) (v.val.val 1))

set_option diagnostics true in
/-- The outer normalized action uses only smooth compact compatibility and covariance. -/
theorem exists_smoothTwoBlockCompactLieAction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (ρ : Representation ℂ M[e] V)
    (hρ : IsSmoothLocallyFinite (I := I_M) ρ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_L[e] L[e]) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hD : ∀ Z, σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
      (I := I_M) (J := I_L[e]) (M[e]).subtype Z) = smoothLocallyFiniteDifferential hρ Z)
    (hCov : ∀ k X v, ρ k (σ X v) =
      σ (complexifiedGroupAdjoint (I := I_L[e]) (M[e]).subtype k X) (ρ k v))
    (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) : HasSmoothTwoBlockCompactLieAction e ρ σ ν := by
  unfold HasSmoothTwoBlockCompactLieAction
  intro δ S W _ π
  let i := (parabolicCompactLeviEquiv m[e]).toMulEquiv.toMonoidHom
  have hj : ContMDiff I_M I_P[e] ∞ c_P[e] :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_M) (I' := I_P[e]) c_P[e]
      (continuous_subtype_val.subtype_mk _)
  have hc := normalizedInducingCompactCompatibility_of_differential
    (IP := I_P[e]) (IL := I_L[e]) (IM := I_M) (IC := I_M)
    (typeAParabolicLeviRetraction m[e]) (contMDiff_typeAParabolicLeviRetraction m[e])
    (M[e]).subtype (contMDiff_twoBlockCompactMaps e).2.1 i (contMDiff_twoBlockCompactMaps e).1
    c_P[e] hj (parabolicCompactLeviEquiv_retraction m[e])
    (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
    (contMDiff_normalizedBlockCharacter e ν) (normalizedCharacter_comp_compact_eq_one e ν)
    ρ hρ σ hD hCov
  have hid : Function.Injective (LieGroups.homLieDifferential (I := I_G) (J := I_G)
      (MonoidHom.id (GL J ℝ))) := by
    rw [LieGroups.homLieDifferential_id]
    exact Function.injective_id
  obtain ⟨A₀, hA₀Cov, hA₀K, hA₀P⟩ := exists_originalParabolicCompactLieAction
    (G := GL J ℝ) (EG := Matrix J J ℝ) (EB := T[e]) (EP := T[e])
    (EK := S[J]) (EC := S[A] × S[D]) (R := Matrix J J ℝ)
    (P[e]) (P[e]) K le_rfl
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m[e]).1
    (TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_K) (I' := I_G) (K).subtype
      continuous_subtype_val)
    (contMDiff_twoBlockCompactMaps e).2.2
    (surjective_weightedParabolicOrthogonal_tangentSum m[e])
    (MonoidHom.id (GL J ℝ)) contMDiff_id hid (ρ.comp i) (hρ.comp i (contMDiff_twoBlockCompactMaps e).1)
    δ hc.1 hc.2
  let S₀ := smoothLocallyFinitePart I_K (coind c_K[e] (ρ.comp i))
  letI : AddCommGroup S₀.toSubmodule := Submodule.addCommGroup (R := ℂ) _
  let E : Representation.Equiv S₀.toRepresentation π :=
    compactInducedCompatibleDomainEquiv (IK := I_K) (parabolicCompactLeviEquiv m[e]).toMulEquiv
      c_K[e] j[e] (parabolicCompactLeviEquiv_compact m[e]) ρ
  have ht := exists_compactLieAction_of_equiv
    (IK := I_K) (g := ℂ ⊗[ℝ] GroupLieAlgebra I_G (GL J ℝ))
    c_K[e] j[e] (ρ.comp i) ρ E (LinearMap.id) (fun _ ↦ rfl)
    (complexifiedGroupAdjoint (I := I_G) (K).subtype)
    (fun Y : GroupLieAlgebra I_P[e] P[e] ↦ (1 : ℂ) ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := I_P[e]) (J := I_G) (P[e]).subtype Y)
    (fun Z : GroupLieAlgebra I_K K ↦ (1 : ℂ) ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := I_K) (J := I_G) (K).subtype Z)
    (fun Y ↦ δ ((1 : ℂ) ⊗ₜ[ℝ] Y)) (fun Y ↦ δ ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (fun _ _ ↦ rfl) A₀ hA₀Cov hA₀K hA₀P
  obtain ⟨Γ, hΓCov, hΓK, hΓP, _⟩ := ht
  exact ⟨Γ, hΓCov, hΓK, hΓP⟩

end ClassicalFPP.MatrixNormalization
