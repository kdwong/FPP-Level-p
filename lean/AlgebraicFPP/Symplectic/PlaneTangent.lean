import ClassicalFPP.SectionFourPlaneRationalPair
import ClassicalFPP.SectionFourTangentDualNumbers

/-! The derivative of both components of the rational orthogonal plane. -/

noncomputable section
open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "Q" => planeOrthogonalIsotropicForm


/-- The derivatives of the four matrix entries are determined by the
first diagonal entry in isotropic coordinates. -/
theorem planeOrthogonalCompactInclusion_injective :
    Function.Injective planeOrthogonalCompactInclusion := by
  intro Z W h
  have hz : tangentFunctional O Z ((M) 0 0) = tangentFunctional O W ((M) 0 0) :=
    smul_left_injective ℂ plane_sl2.h_ne_zero h
  obtain ⟨z₁,z₂,z₃⟩ := planeOrthogonal_tangent_entries Z
  obtain ⟨w₁,w₂,w₃⟩ := planeOrthogonal_tangent_entries W
  have hm : (M).map (tangentDualNumberPoint Z) = (M).map (tangentDualNumberPoint W) := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · rfl
    · change tangentFunctional O Z ((M) i j) = tangentFunctional O W ((M) i j)
      fin_cases i <;> fin_cases j
      · exact hz
      · exact z₁.trans w₁.symm
      · exact z₂.trans w₂.symm
      · exact z₃.trans ((congrArg Neg.neg hz).trans w₃.symm)
  have hf := bilinearStabilizerCoordinate_ext (DualNumber ℂ) (Q) hm
  apply algebraicTangent_ext
  intro a
  exact congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hf a)

/-- On the basis of the standard triple the differential has weights
two, minus two and zero. -/
theorem planeOrthogonalAdjoint_differential (D : AlgebraicGroupLieAlgebra ℂ O)
    (X : planeLie) :
    LinearMap.tensorComponent (tangentFunctional O D) (planeOrthogonalAdjoint.coact X) =
      ⁅planeOrthogonalCompactInclusion D, X⁆ := by
  obtain ⟨hb,hc,hd⟩ := planeOrthogonal_tangent_entries D
  have ea : Coalgebra.counit (R := ℂ) ((M) 0 0) = 1 := by
    simpa using planeOrthogonalGenericMatrix_counit 0 0
  have ed : Coalgebra.counit (R := ℂ) ((M) 1 1) = 1 := by
    simpa using planeOrthogonalGenericMatrix_counit 1 1
  have hz : tangentFunctional O D (M).det = 0 := by
    rw [Matrix.det_fin_two, map_sub, tangentFunctional_mul, tangentFunctional_mul, ea, ed, hb, hc, hd]
    ring
  let b := TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans
  let t := (LinearMap.tensorComponent (tangentFunctional O D)).comp planeOrthogonalAdjoint.coact
  let r := ad ℂ planeLie (planeOrthogonalCompactInclusion D)
  have he : t = r := by
    apply b.ext
    intro i
    change LinearMap.tensorComponent (tangentFunctional O D) (planeOrthogonalAdjoint.coact (b i)) =
      ⁅tangentFunctional O D ((M) 0 0) • planeH, b i⁆
    fin_cases i
    · change LinearMap.tensorComponent (tangentFunctional O D) (planeOrthogonalAdjoint.coact (b 0)) =
        ⁅tangentFunctional O D ((M) 0 0) • planeH, b 0⁆
      rw [show b (0 : Fin 3) = planeE from TauCeti.basisOfIsSl2Triple_zero plane_sl2 plane_sl2_spans,
        planeOrthogonalAdjoint_E, map_add, LinearMap.tensorComponent_tmul,
        LinearMap.tensorComponent_tmul, pow_two, pow_two, tangentFunctional_mul,
        tangentFunctional_mul, ea, hc, smul_lie, plane_sl2.lie_h_e_smul ℂ, smul_smul]
      simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_smul]
      rw [mul_two]
    · change LinearMap.tensorComponent (tangentFunctional O D) (planeOrthogonalAdjoint.coact (b 1)) =
        ⁅tangentFunctional O D ((M) 0 0) • planeH, b 1⁆
      rw [show b (1 : Fin 3) = planeF from TauCeti.basisOfIsSl2Triple_one plane_sl2 plane_sl2_spans,
        planeOrthogonalAdjoint_F, map_add, LinearMap.tensorComponent_tmul,
        LinearMap.tensorComponent_tmul, pow_two, pow_two, tangentFunctional_mul,
        tangentFunctional_mul, ed, hb, hd, smul_lie, plane_sl2.lie_lie_smul_f ℂ]
      simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, zero_smul,
        smul_neg, smul_smul]
      rw [← neg_smul]
      congr 1
      ring
    · change LinearMap.tensorComponent (tangentFunctional O D) (planeOrthogonalAdjoint.coact (b 2)) =
        ⁅tangentFunctional O D ((M) 0 0) • planeH, b 2⁆
      rw [show b (2 : Fin 3) = planeH from TauCeti.basisOfIsSl2Triple_two plane_sl2 plane_sl2_spans,
        planeOrthogonalAdjoint_H, LinearMap.tensorComponent_tmul, hz, zero_smul, smul_lie,
        lie_self, smul_zero]
  exact LinearMap.congr_fun he X

end ClassicalFPP.SectionFour.RealPlane
