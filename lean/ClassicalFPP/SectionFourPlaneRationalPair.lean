import ClassicalFPP.SectionFourPlaneDiscreteRationalDifferential
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalLieAction
import ClassicalFPP.AlgebraicCohomology

/-! The full rational orthogonal-plane pair in the existing compact
Cartan coordinates of the traceless plane Lie algebra. -/

noncomputable section

open Matrix Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "V" => planeDiscreteCarrier
local notation "b" => TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans

theorem planeOrthogonalGenericMatrix_det_groupLike : IsGroupLikeElem ℂ (M).det := by
  letI := definingMatrixComodule (M) planeOrthogonalGenericMatrix_comul
    planeOrthogonalGenericMatrix_counit
  have h := isGroupLikeElem_det_coefficientMatrix (C := O) (Pi.basisFun ℂ (Fin 2))
  rw [definingMatrixComodule_coefficients (M) planeOrthogonalGenericMatrix_comul
    planeOrthogonalGenericMatrix_counit] at h
  exact h

/-- The adjoint coefficient matrix in the ordered basis E,F,H. -/
def planeOrthogonalAdjointCoefficient : Matrix (Fin 3) (Fin 3) O :=
  !![(M) 0 0 ^ 2, (M) 0 1 ^ 2, 0;
     (M) 1 0 ^ 2, (M) 1 1 ^ 2, 0;
     0, 0, (M).det]

private theorem adjoint_comul (i j : Fin 3) :
    Coalgebra.comul (R := ℂ) (planeOrthogonalAdjointCoefficient i j) =
      ∑ l, planeOrthogonalAdjointCoefficient i l ⊗ₜ[ℂ]
        planeOrthogonalAdjointCoefficient l j := by
  have hpow (i j : Fin 2) := planeOrthogonalGenericMatrix_pow_comul 2 (by decide) i j
  simp only [Fin.sum_univ_two] at hpow
  have hdet := planeOrthogonalGenericMatrix_det_groupLike.comul_eq_tmul_self
  fin_cases i <;> fin_cases j <;>
    simp [planeOrthogonalAdjointCoefficient, Fin.sum_univ_three,
      hpow 0 0, hpow 0 1, hpow 1 0, hpow 1 1, hdet]

private theorem adjoint_counit (i j : Fin 3) :
    Coalgebra.counit (R := ℂ) (planeOrthogonalAdjointCoefficient i j) =
      if i = j then 1 else 0 := by
  have hpow (i j : Fin 2) := planeOrthogonalGenericMatrix_pow_counit 2 (by decide) i j
  have hdet := planeOrthogonalGenericMatrix_det_groupLike.counit_eq_one
  fin_cases i <;> fin_cases j <;>
    simp [planeOrthogonalAdjointCoefficient, hpow 0 0, hpow 0 1,
      hpow 1 0, hpow 1 1, hdet]

/-- The rational adjoint action of the full orthogonal group on the
existing traceless plane Lie algebra. -/
def planeOrthogonalAdjoint : TauCeti.Comodule ℂ O planeLie :=
  transport (definingMatrixComodule planeOrthogonalAdjointCoefficient
    adjoint_comul adjoint_counit) (b).equivFun

theorem planeOrthogonalAdjoint_basis (i : Fin 3) :
    planeOrthogonalAdjoint.coact ((b) i) =
      ∑ j, (b) j ⊗ₜ[ℂ] planeOrthogonalAdjointCoefficient j i := by
  let e := (b).equivFun
  have he (j : Fin 3) : e ((b) j) = Pi.basisFun ℂ (Fin 3) j := by
    ext l
    simp [e, Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have he' (j : Fin 3) : e.symm (Pi.basisFun ℂ (Fin 3) j) = (b) j := by
    rw [← he j, e.symm_apply_apply]
  change (e.rTensor O).symm
      (definingMatrixCoact planeOrthogonalAdjointCoefficient (e ((b) i))) = _
  rw [he, definingMatrixCoact_basis]
  simp only [map_sum, LinearEquiv.symm_rTensor, LinearEquiv.rTensor_tmul, he']

theorem planeOrthogonalAdjoint_E :
    planeOrthogonalAdjoint.coact planeE =
      planeE ⊗ₜ[ℂ] ((M) 0 0 ^ 2) + planeF ⊗ₜ[ℂ] ((M) 1 0 ^ 2) := by
  simpa [planeOrthogonalAdjointCoefficient, Fin.sum_univ_three] using
    planeOrthogonalAdjoint_basis 0

theorem planeOrthogonalAdjoint_F :
    planeOrthogonalAdjoint.coact planeF =
      planeE ⊗ₜ[ℂ] ((M) 0 1 ^ 2) + planeF ⊗ₜ[ℂ] ((M) 1 1 ^ 2) := by
  simpa [planeOrthogonalAdjointCoefficient, Fin.sum_univ_three] using
    planeOrthogonalAdjoint_basis 1

theorem planeOrthogonalAdjoint_H :
    planeOrthogonalAdjoint.coact planeH = planeH ⊗ₜ[ℂ] (M).det := by
  simpa [planeOrthogonalAdjointCoefficient, Fin.sum_univ_three] using
    planeOrthogonalAdjoint_basis 2

/-- The diagonal defining coefficient of a compact tangent. -/
def planeOrthogonalTangentCoefficient : AlgebraicGroupLieAlgebra ℂ O →ₗ[ℂ] ℂ where
  toFun D := tangentFunctional O D ((M) 0 0)
  map_add' D E := by
    change Coalgebra.counit (D.val ((M) 0 0) + E.val ((M) 0 0)) = _
    exact map_add Coalgebra.counit _ _
  map_smul' z D := by
    change Coalgebra.counit (z • D.val ((M) 0 0)) = _
    exact map_smul Coalgebra.counit z _

private theorem tangentCoefficient_lie (D E : AlgebraicGroupLieAlgebra ℂ O) :
    planeOrthogonalTangentCoefficient ⁅D, E⁆ = 0 := by
  letI := planeDiscreteRationalCompact 2 (by decide)
  let A := lieAction (B := O) V
  have hA (T : AlgebraicGroupLieAlgebra ℂ O) :
      A T = planeOrthogonalTangentCoefficient T • planeDiscreteH 2 :=
    planeDiscreteRationalCompact_differential 2 (by decide) T
  have hcomm : A ⁅D, E⁆ = 0 := by
    rw [A.map_lie, hA, hA]
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (planeOrthogonalTangentCoefficient D)
      (planeOrthogonalTangentCoefficient E), sub_self]
  rw [hA] at hcomm
  have he := LinearMap.congr_fun hcomm (planeDiscreteBasis true 0)
  rw [LinearMap.smul_apply, planeDiscreteH_basis 2] at he
  have he' := congrArg (fun v : V ↦ v (true, 0)) he
  simpa [planeDiscreteWeight, planeDiscreteBasis, smul_smul] using he'

/-- The compact infinitesimal inclusion in the original Cartan basis. -/
def planeOrthogonalCompactInclusion : AlgebraicGroupLieAlgebra ℂ O →ₗ⁅ℂ⁆ planeLie where
  toLinearMap := (LinearMap.toSpanSingleton ℂ planeLie planeH).comp
    planeOrthogonalTangentCoefficient
  map_lie' := by
    intro D E
    change planeOrthogonalTangentCoefficient ⁅D, E⁆ • planeH =
      ⁅planeOrthogonalTangentCoefficient D • planeH,
        planeOrthogonalTangentCoefficient E • planeH⁆
    rw [tangentCoefficient_lie]
    simp only [zero_smul, smul_lie, lie_smul, lie_self, smul_zero]

def planeRationalPair : PairCoordinates O planeLie where
  inclusion := planeOrthogonalCompactInclusion
  adjoint := planeOrthogonalAdjoint

end ClassicalFPP.SectionFour.RealPlane
