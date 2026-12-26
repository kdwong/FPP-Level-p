import ClassicalFPP.SectionSixPolarizedRealStructure

/-! Exact Clifford coordinates of the original real unitary Spin
pullback. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- The actual original Spin element is the explicitly constructed
full exterior Clifford lift of its unitary and half-determinant coordinates. -/
theorem realSpinUnitary_clifford_lift (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d) :
    realSpinPolarizationUnits n d s.val = polarizedCliffordLift n
      (realSpinUnitaryProjection n d s).val (realSpinHalfDeterminant n d hd s) := by
  apply Units.ext
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply]
  apply LinearMap.ext
  intro x
  rw [realSpinUnitary_exterior_action, polarizedCliffordLift_action]
  congr 1
  change (realSpinUnitaryVacuumCharacter n d hd s : ℂ) =
    ((realSpinUnitaryVacuumCharacter n d hd s : ℂ)⁻¹)⁻¹
  exact (inv_inv _).symm

/-- The unitary projection and the actual half-determinant together
determine an element of the original real Spin pullback uniquely. -/
theorem realSpinUnitary_coordinates_injective (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) :
    Function.Injective (fun s : realSpinUnitaryPullback n d ↦
      (realSpinUnitaryProjection n d s, realSpinHalfDeterminant n d hd s)) := by
  intro s t h
  have hA := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  change realSpinUnitaryProjection n d s = realSpinUnitaryProjection n d t at hA
  change realSpinHalfDeterminant n d hd s = realSpinHalfDeterminant n d hd t at hz
  have hCl : realSpinPolarizationUnits n d s.val = realSpinPolarizationUnits n d t.val := by
    rw [realSpinUnitary_clifford_lift n d hd s, realSpinUnitary_clifford_lift n d hd t, hA, hz]
  apply Subtype.ext
  apply Subtype.ext
  apply realSpinPolarizationClifford_injective n d hd
  exact congrArg Units.val hCl

end ClassicalFPP.SectionSix
