import ClassicalFPP.NestedBlockCompact
import ClassicalFPP.NestedBlockLieGroup

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedBlockChartedSpace lieGroup_nestedBlock
  locallyCompactSpace_nestedBlockParabolic secondCountableTopology_nestedBlockParabolic

private local instance compactOrthogonalChart {I : Type*} [Fintype I] [DecidableEq I] :
    ChartedSpace ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))
      (typeAGeneralLinearOrthogonalSubgroup I) := orthogonalChartedSpaceAll

private local instance compactOrthogonalLie {I : Type*} [Fintype I] [DecidableEq I] :
    LieGroup 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))) ∞
      (typeAGeneralLinearOrthogonalSubgroup I) := lieGroup_orthogonalAll

private theorem lieGroup_compactProduct
    {U V H K : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] [ChartedSpace U H] [ChartedSpace V K]
    [LieGroup 𝓘(ℝ, U) ∞ H] [LieGroup 𝓘(ℝ, V) ∞ K] :
    letI : ChartedSpace (U × V) (H × K) := prodChartedSpace U H V K
    LieGroup 𝓘(ℝ, U × V) ∞ (H × K) := by
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, U)) (I' := 𝓘(ℝ, V))

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "C[" f "]" => ↥(P[f] ⊓ K[D])
local notation "C[" e "," f "]" => ↥(nestedBlockCompact (e) (f))
local notation "S[" X "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (X) ℝ))
local notation "T[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -nestedBlockWeights (e) (f) i))
local notation "I[" e "," f "]" => 𝓘(ℝ, T[e,f])
local notation "I_C" => 𝓘(ℝ, S[A] × (S[B] × S[C]))

private local instance innerCompactChart (f : D ≃ B ⊕ C) :
    ChartedSpace (S[B] × S[C]) C[f] := twoBlockParabolicCompactChartedSpace f

private local instance innerCompactLie (f : D ≃ B ⊕ C) :
    LieGroup 𝓘(ℝ, S[B] × S[C]) ∞ C[f] := lieGroup_twoBlockParabolicCompact f

private local instance stagedCompactChart (f : D ≃ B ⊕ C) :
    ChartedSpace (S[A] × (S[B] × S[C])) (K[A] × C[f]) :=
  prodChartedSpace S[A] K[A] (S[B] × S[C]) C[f]

private local instance stagedCompactLie (f : D ≃ B ⊕ C) :
    LieGroup I_C ∞ (K[A] × C[f]) := lieGroup_compactProduct

/-- The product of the three original orthogonal atlases, including empty factors. -/
@[instance_reducible]
def nestedBlockCompactChartedSpace (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ChartedSpace (S[A] × (S[B] × S[C])) C[e,f] :=
  localHomeomorphPullbackChartedSpace (V := S[A] × (S[B] × S[C]))
    (nestedBlockCompactEquiv e f).symm.toHomeomorph.isLocalHomeomorph

theorem lieGroup_nestedBlockCompact (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    letI : ChartedSpace (S[A] × (S[B] × S[C])) C[e,f] := nestedBlockCompactChartedSpace e f
    LieGroup I_C ∞ C[e,f] := by
  letI := nestedBlockCompactChartedSpace e f
  exact localHomeomorphPullback_lieGroup (V := S[A] × (S[B] × S[C]))
    (nestedBlockCompactEquiv e f).symm.toMulEquiv.toMonoidHom
    (nestedBlockCompactEquiv e f).symm.toHomeomorph.isLocalHomeomorph

attribute [local instance] nestedBlockCompactChartedSpace lieGroup_nestedBlockCompact

theorem contMDiff_nestedBlockCompactEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_C I_C ∞ (nestedBlockCompactEquiv e f) ∧
      ContMDiff I_C I_C ∞ (nestedBlockCompactEquiv e f).symm :=
  ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (nestedBlockCompactEquiv e f).toMulEquiv (nestedBlockCompactEquiv e f).continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (nestedBlockCompactEquiv e f).symm.toMulEquiv (nestedBlockCompactEquiv e f).symm.continuous⟩

/-- All three maps are the original subgroup inclusions. -/
theorem contMDiff_nestedBlockCompactMaps (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_C I[e,f] ∞ (nestedBlockCompactInclusion e f) ∧
      ContMDiff I_C 𝓘(ℝ, S[J]) ∞
        (Subgroup.inclusion (show nestedBlockCompact e f ≤ K[J] from inf_le_right)) ∧
      ContMDiff I_C 𝓘(ℝ, Matrix J J ℝ) ∞ (nestedBlockCompact e f).subtype :=
  ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      ((nestedBlockFlagEquiv e f).symm.continuous.comp (continuous_subtype_val.subtype_mk _)),
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ (continuous_subtype_val.subtype_mk _),
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ continuous_subtype_val⟩

theorem nestedBlockLog_comp_compact_eq_one (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (nestedBlockLog e f).comp (nestedBlockCompactInclusion e f) = 1 := by
  apply MonoidHom.ext
  intro c
  obtain ⟨q, rfl⟩ := (nestedBlockCompactEquiv e f).surjective c
  apply Multiplicative.toAdd.injective
  have ha := logAbsDet_eq_zero_of_orthogonal q.1.val
    ((Matrix.mem_orthogonalGroup_iff' A ℝ).mp
      ((mem_typeAGeneralLinearOrthogonalSubgroup _).mp q.1.property))
  have hd := DFunLike.congr_fun (blockLog_comp_compact_eq_one f) q.2
  change blockLog f ⟨q.2.val, q.2.property.1⟩ = 1 at hd
  change ((logAbsDet (nestedBlockProjection e f
      (nestedBlockCompactInclusion e f (nestedBlockCompactEquiv e f q))).1).toAdd,
    (blockLog f (nestedBlockProjection e f
      (nestedBlockCompactInclusion e f (nestedBlockCompactEquiv e f q))).2).toAdd) = (0,(0,0))
  rw [nestedBlockCompactEquiv_projection]
  exact Prod.ext ha (congrArg Multiplicative.toAdd hd)

theorem normalizedNestedCharacter_comp_compact_eq_one (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ζ : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] ℂ) :
    (normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f) ζ).comp
      (nestedBlockCompactInclusion e f) = 1 := by
  rw [normalizedCharacter_eq_nestedParameterCharacter]
  exact parameterCharacter_comp _ _ _ (nestedBlockLog_comp_compact_eq_one e f)

end ClassicalFPP.MatrixNormalization
