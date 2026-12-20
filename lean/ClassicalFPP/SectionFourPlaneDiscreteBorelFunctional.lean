import ClassicalFPP.SectionFourPlaneRationalAdjointMatrix
import ClassicalFPP.SectionFourPlaneDiscreteLowestFunctional

/-! The lowest coefficient functional on the upper triangular
subalgebra in the prescribed isotropic coordinates. -/

noncomputable section

open Matrix
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The lowest functional has character k times the positive isotropic
diagonal coordinate and annihilates the positive root direction. -/
theorem planeDiscreteLowestFunctional_upper_triangular
    (k : ℕ) (X : planeLie) (hX : planeIsotropicLieMatrix X 1 0 = 0) :
    planeDiscreteLowestFunctional.comp (planeDiscreteLieAction k X) =
      ((k : ℂ) * planeIsotropicLieMatrix X 0 0) • planeDiscreteLowestFunctional := by
  have hmem : X ∈ plane_sl2.toLieSubalgebra ℂ := by
    rw [plane_sl2_spans]
    trivial
  obtain ⟨a, b, c, he⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hmem
  rw [plane_sl2.lie_e_f] at he
  have hi := congrArg planeIsotropicLieMatrix he
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    planeIsotropicLieMatrix_E, planeIsotropicLieMatrix_F, planeIsotropicLieMatrix_H] at hi
  have hb : b = 0 := by
    have h := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦ Z 1 0) hi
    simpa [hX] using h.symm
  have hc : planeIsotropicLieMatrix X 0 0 = c := by
    have h := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦ Z 0 0) hi
    simpa using h
  rw [hc, he, hb]
  simp only [zero_smul, add_zero, map_add, map_smul, planeDiscreteLieAction_E,
    planeDiscreteLieAction_H, LinearMap.comp_add, LinearMap.comp_smul,
    planeDiscreteLowestFunctional_E, planeDiscreteLowestFunctional_H,
    smul_zero, zero_add, smul_smul]
  rw [mul_comm]

end ClassicalFPP.SectionFour.RealPlane
