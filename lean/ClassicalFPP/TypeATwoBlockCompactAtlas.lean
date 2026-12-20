import ClassicalFPP.TypeACompactLeviIntersection
import ClassicalFPP.TypeAOrthogonalAllCharts
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviCharts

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

private theorem lieGroup_compactProduct
    {U V H K : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] [ChartedSpace U H] [ChartedSpace V K]
    [LieGroup 𝓘(ℝ, U) ∞ H] [LieGroup 𝓘(ℝ, V) ∞ K] :
    letI : ChartedSpace (U × V) (H × K) := prodChartedSpace U H V K
    LieGroup 𝓘(ℝ, U × V) ∞ (H × K) := by
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, U)) (I' := 𝓘(ℝ, V))

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "K[" B "]" => typeAGeneralLinearOrthogonalSubgroup (B)
local notation "M[" e "]" => ↥((K[J]).comap (L[e]).subtype)
local notation "C[" e "]" => ↥(P[e] ⊓ K[J])
local notation "S[" B "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (B) ℝ))
local notation "N" => S[A] × S[D]
local notation "Iₙ" => 𝓘(ℝ, N)
local notation "Tₗ[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -m[e] i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -(-m[e] i)))
local notation "Iₗ[" e "]" => 𝓘(ℝ, Tₗ[e])

local instance compactAtlasLeviChart (e : J ≃ A ⊕ D) : ChartedSpace Tₗ[e] L[e] :=
  typeAParabolicLeviChartedSpace m[e]

local instance compactAtlasLeviLie (e : J ≃ A ⊕ D) : LieGroup Iₗ[e] ∞ L[e] :=
  lieGroup_typeAParabolicLevi m[e]

/-- The original compact Levi product atlas, including empty factors. -/
@[instance_reducible]
def twoBlockLeviCompactChartedSpaceAll (e : J ≃ A ⊕ D) : ChartedSpace N M[e] :=
  letI : ChartedSpace S[A] K[A] := orthogonalChartedSpaceAll
  letI : ChartedSpace S[D] K[D] := orthogonalChartedSpaceAll
  letI : ChartedSpace N (K[A] × K[D]) := prodChartedSpace S[A] K[A] S[D] K[D]
  localHomeomorphPullbackChartedSpace (V := N)
    (typeATwoBlockLeviCompactEquiv e).symm.toHomeomorph.isLocalHomeomorph

theorem lieGroup_twoBlockLeviCompactAll (e : J ≃ A ⊕ D) :
    letI : ChartedSpace N M[e] := twoBlockLeviCompactChartedSpaceAll e
    LieGroup Iₙ ∞ M[e] := by
  letI : ChartedSpace S[A] K[A] := orthogonalChartedSpaceAll
  letI : ChartedSpace S[D] K[D] := orthogonalChartedSpaceAll
  letI : LieGroup 𝓘(ℝ, S[A]) ∞ K[A] := lieGroup_orthogonalAll
  letI : LieGroup 𝓘(ℝ, S[D]) ∞ K[D] := lieGroup_orthogonalAll
  letI : ChartedSpace N (K[A] × K[D]) := prodChartedSpace S[A] K[A] S[D] K[D]
  letI : LieGroup Iₙ ∞ (K[A] × K[D]) := lieGroup_compactProduct
  exact localHomeomorphPullback_lieGroup (V := N)
    (typeATwoBlockLeviCompactEquiv e).symm.toMulEquiv.toMonoidHom
    (typeATwoBlockLeviCompactEquiv e).symm.toHomeomorph.isLocalHomeomorph

theorem compactSpace_twoBlockLeviCompactAll (e : J ≃ A ⊕ D) : CompactSpace M[e] := by
  letI : CompactSpace K[A] := compactSpace_orthogonalAll
  letI : CompactSpace K[D] := compactSpace_orthogonalAll
  exact (typeATwoBlockLeviCompactEquiv e).surjective.compactSpace
    (typeATwoBlockLeviCompactEquiv e).continuous

/-- The compact intersection atlas transported by the original matrix identification. -/
@[instance_reducible]
def twoBlockParabolicCompactChartedSpace (e : J ≃ A ⊕ D) : ChartedSpace N C[e] :=
  letI : ChartedSpace N M[e] := twoBlockLeviCompactChartedSpaceAll e
  localHomeomorphPullbackChartedSpace (V := N)
    (parabolicCompactLeviEquiv m[e]).toHomeomorph.isLocalHomeomorph

theorem lieGroup_twoBlockParabolicCompact (e : J ≃ A ⊕ D) :
    letI : ChartedSpace N C[e] := twoBlockParabolicCompactChartedSpace e
    LieGroup Iₙ ∞ C[e] := by
  letI : ChartedSpace N M[e] := twoBlockLeviCompactChartedSpaceAll e
  letI : LieGroup Iₙ ∞ M[e] := lieGroup_twoBlockLeviCompactAll e
  exact localHomeomorphPullback_lieGroup (V := N)
    (parabolicCompactLeviEquiv m[e]).toMulEquiv.toMonoidHom
    (parabolicCompactLeviEquiv m[e]).toHomeomorph.isLocalHomeomorph

theorem compactSpace_twoBlockParabolicCompact (e : J ≃ A ⊕ D) : CompactSpace C[e] := by
  letI : CompactSpace M[e] := compactSpace_twoBlockLeviCompactAll e
  exact (parabolicCompactLeviEquiv m[e]).symm.surjective.compactSpace
    (parabolicCompactLeviEquiv m[e]).symm.continuous

/-- The original compact Levi identification and both original ambient inclusions
are smooth for the actual product and intersection atlases. -/
theorem contMDiff_twoBlockCompactMaps (e : J ≃ A ⊕ D) :
    letI : ChartedSpace N M[e] := twoBlockLeviCompactChartedSpaceAll e
    letI : ChartedSpace N C[e] := twoBlockParabolicCompactChartedSpace e
    ContMDiff Iₙ Iₙ ∞ (parabolicCompactLeviEquiv m[e]) ∧
      ContMDiff Iₙ Iₗ[e] ∞ ((K[J]).comap (L[e]).subtype).subtype ∧
      ContMDiff Iₙ 𝓘(ℝ, Matrix J J ℝ) ∞ (P[e] ⊓ K[J]).subtype := by
  letI : ChartedSpace N M[e] := twoBlockLeviCompactChartedSpaceAll e
  letI : ChartedSpace N C[e] := twoBlockParabolicCompactChartedSpace e
  letI : LieGroup Iₙ ∞ M[e] := lieGroup_twoBlockLeviCompactAll e
  letI : LieGroup Iₙ ∞ C[e] := lieGroup_twoBlockParabolicCompact e
  exact ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (parabolicCompactLeviEquiv m[e]).toMulEquiv.toMonoidHom
      (parabolicCompactLeviEquiv m[e]).continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      ((K[J]).comap (L[e]).subtype).subtype continuous_subtype_val,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (P[e] ⊓ K[J]).subtype continuous_subtype_val⟩

end ClassicalFPP.MatrixNormalization
