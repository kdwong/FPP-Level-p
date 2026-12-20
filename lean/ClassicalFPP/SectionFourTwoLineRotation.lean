import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearPlaneDifferential

/-! The actual rotation in the real orthogonal two-line group. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "O₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ)
local notation "I_G" => 𝓘(ℝ, M₂)
local notation "I_K" => 𝓘(ℝ, ↥O₂)

private local instance : ChartedSpace ↥O₂ K₂ := typeAOrthogonalChartedSpace (0 : Fin 2)

def twoLinePlaneIndex : Fin 2 ⊕ Fin 0 ≃ Fin 2 where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv x := by cases x with
    | inl x => rfl
    | inr x => exact Fin.elim0 x
  right_inv _ := rfl

def twoLineCompactRotation (t : ℝ) : K₂ :=
  (GeneralLinearGroup.det.comp (K₂).subtype).ker.subtype
    (typeASpecialOrthogonalToDeterminantKernel
      (typeACompactPlaneRotation twoLinePlaneIndex t))

theorem twoLineCompactRotation_defining_matrix (t : ℝ) :
    (twoLineCompactRotation t).val.val = (sl2Rotation t).val := by
  change (typeACompactPlaneRotation twoLinePlaneIndex t).val = _
  rw [typeACompactPlaneRotation_matrix]
  rfl

/-- The actual two-line rotation is smooth, has its subgroup law, and
has period two pi in the original orthogonal subgroup. -/
theorem twoLineCompactRotation_geometry :
    ContMDiff 𝓘(ℝ, ℝ) I_K ∞ twoLineCompactRotation ∧
    twoLineCompactRotation 0 = 1 ∧
    (∀ s t : ℝ, twoLineCompactRotation (s+t) = twoLineCompactRotation s * twoLineCompactRotation t) ∧
    twoLineCompactRotation (2 * Real.pi) = 1 := by
  obtain ⟨φ, _, _, _, hr⟩ := exists_typeAGeneralLinearPlaneDifferential (0 : Fin 2) twoLinePlaneIndex
  change IsNormalizedRootRotation (IG := I_G) (IK := I_K) (K₂).subtype φ twoLineCompactRotation at hr
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  simp only [twoLineCompactRotation, typeACompactPlaneRotation_two_pi, map_one]

end ClassicalFPP.SectionFour
