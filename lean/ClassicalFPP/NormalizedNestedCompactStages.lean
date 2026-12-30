import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.IteratedCompactLieAction
import ClassicalFPP.FineFlagInducingCharacter
import ClassicalFPP.NestedParabolicTangent
import ClassicalFPP.CompactInducedLieAction

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic ClassicalFPP.CompactSections
open scoped Matrix.Norms.Operator ContDiff Manifold TensorProduct

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedLeviStageChartedSpace lieGroup_nestedLeviStage
  twoBlockLeviCompactChartedSpaceAll lieGroup_twoBlockLeviCompactAll
  nestedLeviCompactChartedSpace lieGroup_nestedLeviCompact
  nestedBlockChartedSpace lieGroup_nestedBlock
  compactSpace_nestedLeviCompact
  locallyCompactSpace_nestedLeviStage secondCountableTopology_nestedLeviStage
  locallyCompactSpace_typeAParabolic locallyCompactSpace_nestedBlockParabolic
  secondCountableTopology_nestedBlockParabolic secondCountableTopology_typeAGeneralLinear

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


private local instance stageParabolicChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))
      (cocharacterMatrixStabilizer (B := ℝ) m) := typeAParabolicChartedSpace m

private local instance stageParabolicLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))) ∞
      (cocharacterMatrixStabilizer (B := ℝ) m) := lieGroup_typeAParabolic m

private local instance stageOrthogonalChart {I : Type*} [Fintype I] [LinearOrder I] :
    ChartedSpace ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))
      (typeAGeneralLinearOrthogonalSubgroup I) := orthogonalChartedSpaceAll

private local instance stageOrthogonalLie {I : Type*} [Fintype I] [LinearOrder I] :
    LieGroup 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))) ∞
      (typeAGeneralLinearOrthogonalSubgroup I) := lieGroup_orthogonalAll

private local instance stagePartGroup {G X E H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IG : ModelWithCorners ℝ E H} [ChartedSpace H G] [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ G X) : AddCommGroup (smoothLocallyFinitePart IG ρ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "T_N[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -n[e,f] i))
local notation "I_G" => 𝓘(ℝ, Matrix J J ℝ)
local notation "I_P[" e "]" => 𝓘(ℝ, T[e])
local notation "I_N[" e "," f "]" => 𝓘(ℝ, T_N[e,f])
local notation "I_K" => 𝓘(ℝ, S[J])
local notation "j[" e "]" => (L[e]).subtype.subgroupComap K[J]
local notation "k[" e "," f "]" => Subgroup.inclusion
  (show nestedBlockCompact (e) (f) ≤ K[J] from inf_le_right)
local notation "r[" e "," f "]" => (P[e]).subtype.comp (nestedBlockParabolic (e) (f)).subtype
local notation "ρf[" e "," f "," ρ "]" => (ρ).comp (nestedLeviCompactEquiv (e) (f)).toMulEquiv.toMonoidHom
local notation "W[" e "," f "," ρ "]" => smoothLocallyFinitePart I_M (coind c_M[e,f] (ρ))
local notation "U[" e "," f "," ρ "]" => smoothLocallyFinitePart I_K (coind j[e] (W[e,f,ρ]).toRepresentation)
local notation "F[" e "," f "," ρ "]" => smoothLocallyFinitePart I_K (coind k[e,f] ρf[e,f,ρ])

attribute [local irreducible] smoothLocallyFinitePart

run_cmd Lean.modifyEnv fun env ↦
  (["normalizedNestedCompactEquiv", "normalizedNestedCompactEquiv_apply",
    "exists_normalizedNestedCompactLieStages", "normalizedNestedCompactLieAction_unique",
    "normalizedNestedCompactLieAction_iff_flag"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

/-- Compact transitivity from the original intermediate intersection to the original fine compact subgroup. -/
def normalizedNestedCompactEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ρ : Representation ℂ C[e,f] V) :
    Representation.Equiv (U[e,f,ρ]).toRepresentation (F[e,f,ρ]).toRepresentation := by
  have he : (j[e].comp c_M[e,f]).comp
      (nestedLeviCompactEquiv e f).toMulEquiv.toMonoidHom = k[e,f] := by
    apply MonoidHom.ext
    intro c
    apply Subtype.ext
    rfl
  exact (compactInducedTransitivity (ID := I_M) (IK := I_K) c_M[e,f] j[e] ρ
    (contMDiff_nestedCompactStageMaps e f).2).trans
      (compactInducedCompatibleDomainEquiv (IK := I_K) (nestedLeviCompactEquiv e f).toMulEquiv
        k[e,f] (j[e].comp c_M[e,f]) he ρ).symm

@[simp]
theorem normalizedNestedCompactEquiv_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ρ : Representation ℂ C[e,f] V)
    (u : (U[e,f,ρ]).toSubmodule) (k : K[J]) :
    (normalizedNestedCompactEquiv e f ρ u).val.val k = (u.val.val k).val.val 1 := rfl

local notation "α_K" => complexifiedGroupAdjoint (I := I_G) (K[J]).subtype
local notation "α_M[" e "]" => complexifiedGroupAdjoint (I := I_L[e]) (M[e]).subtype
local notation "a_P[" e "]" => (LieGroups.homLieDifferential
  (I := I_P[e]) (J := I_G) (P[e]).subtype).toLinearMap
local notation "a_N[" e "," f "]" => (LieGroups.homLieDifferential
  (I := I_N[e,f]) (J := I_G) r[e,f]).toLinearMap
local notation "b_K" => (LieGroups.homLieDifferential
  (I := I_K) (J := I_G) (K[J]).subtype).toLinearMap
local notation "a_Q[" e "," f "]" => (LieGroups.homLieDifferential
  (I := I_D[f]) (J := I_L[e]) (D[e,f]).subtype).toLinearMap
local notation "b_M[" e "]" => (LieGroups.homLieDifferential
  (I := I_M) (J := I_L[e]) (M[e]).subtype).toLinearMap
local notation "d_N[" e "," f "]" => LieGroups.homLieDifferential
  (I := I_N[e,f]) (J := I_P[e]) (nestedBlockParabolic (e) (f)).subtype
local notation "δ_Q[" e "," f "," μ "," σ "]" =>
  normalizedParabolicInducingLieAction (IP := I_D[f]) (IL := I_F[e,f])
    (matrixStageRetraction m[e] n[e,f]) (contMDiff_matrixStageRetraction_nested (e) (f))
    (normalizedParameterCharacter halfModularCharacter
      ((blockLog (f)).comp (nestedLeviStageSecond (e) (f))) (μ))
    (contMDiff_normalizedLeviStageCharacter (e) (f) (μ)) (σ)
local notation "δ_P[" e "," ν "," τ "]" =>
  normalizedParabolicInducingLieAction (IP := I_P[e]) (IL := I_L[e])
    (typeAParabolicLeviRetraction m[e]) (contMDiff_typeAParabolicLeviRetraction m[e])
    (normalizedParameterCharacter halfModularCharacter (blockLog (e)) (ν))
    (contMDiff_normalizedBlockCharacter (e) (ν)) (τ)
local notation "δ_N[" e "," f "," ν "," μ "," σ "]" =>
  normalizedParabolicInducingLieAction (IP := I_N[e,f]) (IL := I_F[e,f])
    ((typeAParabolicLeviRetraction n[e,f]).comp
      (nestedBlockFlagEquiv (e) (f)).toMulEquiv.toMonoidHom)
    (contMDiff_nestedFineLeviRetraction (e) (f))
    (normalizedParameterCharacter halfModularCharacter (nestedBlockLog (e) (f))
      (stagedBlockParameter (ν) (μ)))
    (contMDiff_normalizedNestedCharacter (e) (f) (stagedBlockParameter (ν) (μ))) (σ)

/-- The original compact transitivity equivalence intertwines the complete normalized ambient actions. -/
theorem exists_normalizedNestedCompactLieStages
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ρ : Representation ℂ C[e,f] V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_F[e,f]
      (typeAParabolicLeviSubgroup n[e,f])) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : SmoothCompactCompatibility (IG := I_F[e,f]) (IK := I_C)
      ((matrixStageRetraction m[e] n[e,f]).comp c_D[e,f]) ρ σ)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    ∃ τ : (ℂ ⊗[ℝ] GroupLieAlgebra I_L[e] L[e]) →ₗ⁅ℂ⁆ Module.End ℂ (W[e,f,ρ]).toSubmodule,
      IsCompactInducedLieAction (IK := I_M) c_M[e,f] ρ α_M[e]
        a_Q[e,f] b_M[e] (δ_Q[e,f,μ,σ]).toLinearMap τ.toLinearMap ∧
    ∃ Γ : (ℂ ⊗[ℝ] GroupLieAlgebra I_G (GL J ℝ)) →ₗ⁅ℂ⁆ Module.End ℂ (U[e,f,ρ]).toSubmodule,
    ∃ Γf : (ℂ ⊗[ℝ] GroupLieAlgebra I_G (GL J ℝ)) →ₗ⁅ℂ⁆ Module.End ℂ (F[e,f,ρ]).toSubmodule,
      IsCompactInducedLieAction (IK := I_K) j[e] (W[e,f,ρ]).toRepresentation α_K
        a_P[e] b_K (δ_P[e,ν,τ]).toLinearMap Γ.toLinearMap ∧
      IsCompactInducedLieAction (IK := I_K) k[e,f] ρf[e,f,ρ] α_K
        a_N[e,f] b_K (δ_N[e,f,ν,μ,σ]).toLinearMap Γf.toLinearMap ∧
      (∀ X u, normalizedNestedCompactEquiv e f ρ (Γ X u) =
        Γf X (normalizedNestedCompactEquiv e f ρ u)) := by
  have hi := exists_iteratedNormalizedCompactLieActions e f ρ σ h μ
  obtain ⟨τ, hτC, hτK, hτP, hOuter⟩ := hi
  have ho := hOuter ν
  unfold HasSmoothTwoBlockCompactLieAction at ho
  obtain ⟨Γ, hΓC, hΓK, hΓP⟩ := ho
  let q : (W[e,f,ρ]).toSubmodule →ₗ[ℂ] V :=
    (compactCoinducedEvaluation (IK := I_M) c_M[e,f] ρ).toLinearMap
  have hNP (Y : GroupLieAlgebra I_N[e,f] N[e,f]) (u : (U[e,f,ρ]).toSubmodule) :
      (Γ ((1 : ℂ) ⊗ₜ[ℝ] a_N[e,f] Y) u).val.val 1 =
        δ_P[e,ν,τ] ((1 : ℂ) ⊗ₜ[ℝ] d_N[e,f] Y) (u.val.val 1) := by
    have hd : a_N[e,f] Y = a_P[e] (d_N[e,f] Y) := DFunLike.congr_fun (LieGroups.homLieDifferential_comp
      (nestedBlockParabolic e f).subtype (P[e]).subtype
      (contMDiff_nestedBlock_inclusion e f)
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m[e]).1) Y
    exact (congrArg (fun X ↦ (Γ ((1 : ℂ) ⊗ₜ[ℝ] X) u).val.val 1) hd).trans
      (hΓP (d_N[e,f] Y) u)
  have hq (Y : GroupLieAlgebra I_N[e,f] N[e,f]) (w : (W[e,f,ρ]).toSubmodule) :
      q (δ_P[e,ν,τ] ((1 : ℂ) ⊗ₜ[ℝ] d_N[e,f] Y) w) =
        δ_N[e,f,ν,μ,σ] ((1 : ℂ) ⊗ₜ[ℝ] Y) (q w) := by
    have he := normalizedNestedInducingEvaluation e f ν μ τ σ q
      (fun Z w ↦ hτP Z w) ((1 : ℂ) ⊗ₜ[ℝ] Y) w
    simpa only [LinearMap.baseChange_tmul, ContinuousLinearMap.coe_coe] using he
  have ht := exists_compactLieAction_of_equiv
    (IK := I_K) (g := ℂ ⊗[ℝ] GroupLieAlgebra I_G (GL J ℝ))
    j[e] k[e,f] (W[e,f,ρ]).toRepresentation ρf[e,f,ρ]
    (normalizedNestedCompactEquiv e f ρ) q (fun u ↦ normalizedNestedCompactEquiv_apply e f ρ u 1)
    α_K (fun Y ↦ (1 : ℂ) ⊗ₜ[ℝ] a_N[e,f] Y) (fun Z ↦ (1 : ℂ) ⊗ₜ[ℝ] b_K Z)
    (fun Y ↦ δ_P[e,ν,τ] ((1 : ℂ) ⊗ₜ[ℝ] d_N[e,f] Y))
    (fun Y ↦ δ_N[e,f,ν,μ,σ] ((1 : ℂ) ⊗ₜ[ℝ] Y)) hq Γ hΓC hΓK hNP
  obtain ⟨Γf, hΓfC, hΓfK, hΓfP, hE⟩ := ht
  exact ⟨τ, ⟨hτC, hτK, hτP⟩, Γ, Γf, ⟨hΓC, hΓK, hΓP⟩, ⟨hΓfC, hΓfK, hΓfP⟩, hE⟩

/-- The direct fine normalized action is uniquely determined by its original defining identities. -/
theorem normalizedNestedCompactLieAction_unique
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ρ : Representation ℂ C[e,f] V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_F[e,f]
      (typeAParabolicLeviSubgroup n[e,f])) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (Γ Γ' : (ℂ ⊗[ℝ] GroupLieAlgebra I_G (GL J ℝ)) →ₗ⁅ℂ⁆
      Module.End ℂ (F[e,f,ρ]).toSubmodule)
    (hΓ : IsCompactInducedLieAction (IK := I_K) k[e,f] ρf[e,f,ρ] α_K
      a_N[e,f] b_K (δ_N[e,f,ν,μ,σ]).toLinearMap Γ.toLinearMap)
    (hΓ' : IsCompactInducedLieAction (IK := I_K) k[e,f] ρf[e,f,ρ] α_K
      a_N[e,f] b_K (δ_N[e,f,ν,μ,σ]).toLinearMap Γ'.toLinearMap) : Γ = Γ' := by
  have he := compactInducedLieAction_unique (IK := I_K) k[e,f] ρf[e,f,ρ] α_K
    a_N[e,f] b_K (δ_N[e,f,ν,μ,σ]).toLinearMap Γ.toLinearMap Γ'.toLinearMap
    (surjective_nestedBlockOrthogonal_tangentSum e f) hΓ hΓ'
  apply DFunLike.ext
  intro X
  exact DFunLike.congr_fun he X

local notation "P_f[" e "," f "]" => cocharacterMatrixStabilizer (B := ℝ) n[e,f]
local notation "a_f[" e "," f "]" => (LieGroups.homLieDifferential
  (I := I_N[e,f]) (J := I_G) (P_f[e,f]).subtype).toLinearMap
local notation "δ_f[" e "," f "," ν "," μ "," σ "]" =>
  normalizedParabolicInducingLieAction (IP := I_N[e,f]) (IL := I_F[e,f])
    (typeAParabolicLeviRetraction n[e,f]) (contMDiff_typeAParabolicLeviRetraction n[e,f])
    (fineFlagNormalizedCharacter (e) (f) (ν) (μ))
    (contMDiff_fineFlagNormalizedCharacter (e) (f) (ν) (μ)) (σ)

/-- The nested and weighted flag evaluations specify the same direct ambient action. -/
theorem normalizedNestedCompactLieAction_iff_flag
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ρ : Representation ℂ C[e,f] V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_F[e,f]
      (typeAParabolicLeviSubgroup n[e,f])) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (Γ : (ℂ ⊗[ℝ] GroupLieAlgebra I_G (GL J ℝ)) →ₗ⁅ℂ⁆ Module.End ℂ (F[e,f,ρ]).toSubmodule) :
    IsCompactInducedLieAction (IK := I_K) k[e,f] ρf[e,f,ρ] α_K
      a_N[e,f] b_K (δ_N[e,f,ν,μ,σ]).toLinearMap Γ.toLinearMap ↔
    IsCompactInducedLieAction (IK := I_K) k[e,f] ρf[e,f,ρ] α_K
      a_f[e,f] b_K (δ_f[e,f,ν,μ,σ]).toLinearMap Γ.toLinearMap := by
  let E := LieGroups.equivLieEquiv (nestedBlockFlagEquiv e f).toMulEquiv
    (contMDiff_nestedBlockFlagEquiv e f).1 (contMDiff_nestedBlockFlagEquiv e f).2
  have hd (Y : GroupLieAlgebra I_N[e,f] N[e,f]) : a_f[e,f] (E Y) = a_N[e,f] Y := by
    have hh := LieGroups.homLieDifferential_comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom
      (P_f[e,f]).subtype (contMDiff_nestedBlockFlagEquiv e f).1
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype n[e,f]).1
    have hc : (P_f[e,f]).subtype.comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom =
        r[e,f] := MonoidHom.ext fun _ ↦ rfl
    rw [hc] at hh
    exact (DFunLike.congr_fun hh Y).symm
  have hδ (Y : GroupLieAlgebra I_N[e,f] N[e,f]) (v : V) :
      δ_f[e,f,ν,μ,σ] ((1 : ℂ) ⊗ₜ[ℝ] E Y) v =
        δ_N[e,f,ν,μ,σ] ((1 : ℂ) ⊗ₜ[ℝ] Y) v := by
    simpa only [E, LieGroups.equivLieEquiv_apply, LinearMap.baseChange_tmul,
      ContinuousLinearMap.coe_coe] using
      fineFlagNormalizedInducingAction_pullback e f ν μ σ ((1 : ℂ) ⊗ₜ[ℝ] Y) v
  constructor
  · rintro ⟨hC, hK, hN⟩
    refine ⟨hC, hK, ?_⟩
    intro Y v
    obtain ⟨Z, rfl⟩ := E.surjective Y
    change (Γ ((1 : ℂ) ⊗ₜ[ℝ] a_f[e,f] (E Z)) v).val.val 1 =
      δ_f[e,f,ν,μ,σ] ((1 : ℂ) ⊗ₜ[ℝ] E Z) (v.val.val 1)
    exact (congrArg (fun X ↦ (Γ ((1 : ℂ) ⊗ₜ[ℝ] X) v).val.val 1) (hd Z)).trans
      ((hN Z v).trans (hδ Z (v.val.val 1)).symm)
  · rintro ⟨hC, hK, hf⟩
    refine ⟨hC, hK, ?_⟩
    intro Y v
    exact (congrArg (fun a ↦ (Γ ((1 : ℂ) ⊗ₜ[ℝ] a) v).val.val 1) (hd Y).symm).trans
      ((hf (E Y) v).trans (hδ Y (v.val.val 1)))

end ClassicalFPP.MatrixNormalization
