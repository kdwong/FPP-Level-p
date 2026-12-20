import ClassicalFPP.TypeAOrthogonalTangent

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Matrix Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "V" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "Iₖ" => 𝓘(ℝ, V)

/-- The original orthogonal Cayley atlas, with the unique zero-dimensional
atlas when the index set is empty. -/
@[instance_reducible]
def orthogonalChartedSpaceAll : ChartedSpace V K := by
  classical
  exact if h : Nonempty J then typeAOrthogonalChartedSpace (Classical.choice h)
  else by
    letI : IsEmpty J := not_nonempty_iff.mp h
    letI : Unique V := { default := 0, uniq := fun _ ↦ Subsingleton.elim _ _ }
    exact ChartedSpace.ofDiscreteTopology

theorem lieGroup_orthogonalAll :
    letI : ChartedSpace V K := orthogonalChartedSpaceAll
    LieGroup Iₖ ∞ K := by
  classical
  by_cases h : Nonempty J
  · rw [orthogonalChartedSpaceAll, dif_pos h]
    exact lieGroup_typeAOrthogonal (Classical.choice h)
  · letI : IsEmpty J := not_nonempty_iff.mp h
    letI : Unique V := { default := 0, uniq := fun _ ↦ Subsingleton.elim _ _ }
    letI : ChartedSpace V K := ChartedSpace.ofDiscreteTopology
    haveI : IsManifold Iₖ ∞ K := IsManifold.of_discreteTopology ∞
    have hL : LieGroup Iₖ ∞ K :=
      { contMDiff_mul := contMDiff_of_subsingleton
        contMDiff_inv := contMDiff_of_subsingleton }
    rw [orthogonalChartedSpaceAll, dif_neg h]
    exact hL

theorem contMDiff_orthogonalAll_subtype :
    letI : ChartedSpace V K := orthogonalChartedSpaceAll
    ContMDiff Iₖ 𝓘(ℝ, Matrix J J ℝ) ∞ (K).subtype := by
  classical
  by_cases h : Nonempty J
  · rw [orthogonalChartedSpaceAll, dif_pos h]
    exact contMDiff_typeAOrthogonal_subtype (Classical.choice h)
  · letI : IsEmpty J := not_nonempty_iff.mp h
    letI : ChartedSpace V K := orthogonalChartedSpaceAll
    exact contMDiff_of_discreteTopology

theorem compactSpace_orthogonalAll : CompactSpace K := by
  classical
  by_cases h : Nonempty J
  · exact compactSpace_typeAGeneralLinearOrthogonalSubgroup (Classical.choice h)
  · letI : IsEmpty J := not_nonempty_iff.mp h
    infer_instance

end ClassicalFPP.MatrixNormalization
