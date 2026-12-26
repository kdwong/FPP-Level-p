import ClassicalFPP.RetainedTypeAParabolicLieGroup
import TauCeti.Geometry.Lie.AutomaticSmoothness

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)
local notation "R[" m "]" => (Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(m) i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-(m) i)))
local notation "I_L[" m "]" => 𝓘(ℝ, ↥R[m])

private local instance leviUnitsComplete (m : J → ℤ) : CompleteSpace ↥R[m] :=
  FiniteDimensional.complete ℝ _

private local instance leviUnitsChart (m : J → ℤ) : ChartedSpace ↥R[m] L[m] :=
  typeAParabolicLeviChartedSpace m

private local instance leviUnitsLie (m : J → ℤ) : LieGroup I_L[m] ∞ L[m] :=
  lieGroup_typeAParabolicLevi m

/-- The original matrix Levi is the units group of its original block-diagonal algebra. -/
def matrixLeviUnitsEquiv (m : J → ℤ) : L[m] ≃ₜ* (↥R[m])ˣ where
  toFun g := ⟨⟨g.val.val, g.property⟩, ⟨g.val.inv, (L[m]).inv_mem g.property⟩,
    Subtype.ext g.val.val_inv, Subtype.ext g.val.inv_val⟩
  invFun u := ⟨Units.map (R[m]).val.toMonoidHom u, u.val.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_induced_rng.mpr (Units.continuous_val.comp continuous_subtype_val),
      continuous_induced_rng.mpr (Units.continuous_coe_inv.comp continuous_subtype_val)⟩
  continuous_invFun := continuous_induced_rng.mpr (Units.continuous_iff.mpr
    ⟨continuous_subtype_val.comp Units.continuous_val,
      continuous_subtype_val.comp Units.continuous_coe_inv⟩)

theorem contMDiff_matrixLeviUnitsEquiv (m : J → ℤ) :
    ContMDiff I_L[m] I_L[m] ∞ (matrixLeviUnitsEquiv m) ∧
      ContMDiff I_L[m] I_L[m] ∞ (matrixLeviUnitsEquiv m).symm := by
  letI : LocallyCompactSpace L[m] :=
    (matrixLeviUnitsEquiv m).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  exact ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_L[m]) (I' := I_L[m])
      (matrixLeviUnitsEquiv m).toMulEquiv (matrixLeviUnitsEquiv m).continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_L[m]) (I' := I_L[m])
      (matrixLeviUnitsEquiv m).symm.toMulEquiv (matrixLeviUnitsEquiv m).symm.continuous⟩

theorem injective_matrixLeviUnitsDifferential (m : J → ℤ) :
    Function.Injective (LieGroups.homLieDifferential (I := I_L[m]) (J := I_L[m])
      (matrixLeviUnitsEquiv m).toMulEquiv.toMonoidHom) :=
  (LieGroups.equivLieEquiv (matrixLeviUnitsEquiv m).toMulEquiv
    (contMDiff_matrixLeviUnitsEquiv m).1 (contMDiff_matrixLeviUnitsEquiv m).2).injective

end ClassicalFPP.MatrixNormalization
