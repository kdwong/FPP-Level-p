import ClassicalFPP.SectionFourPlaneDiscreteBorelFunctional

/-! The adjoint character of the positive plane root line. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

theorem plane_lie_positiveRoot_of_upper
    (X : planeLie) (hX : planeIsotropicLieMatrix X 1 0 = 0) :
    ⁅X, planeE⁆ = (2 * planeIsotropicLieMatrix X 0 0) • planeE := by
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
  simp only [zero_smul, add_zero, add_lie, smul_lie, lie_self, smul_zero, zero_add,
    IsSl2Triple.lie_h_e_smul ℂ plane_sl2, smul_smul]
  rw [mul_comm]

end ClassicalFPP.SectionFour.RealPlane
