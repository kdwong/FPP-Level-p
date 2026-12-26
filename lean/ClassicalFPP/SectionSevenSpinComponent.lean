import ClassicalFPP.SectionSevenConnectedGL
import ClassicalFPP.SectionSevenSpinLevi
import ClassicalFPP.SectionSevenContinuousExterior

/-! The lift is a continuous homomorphism into the identity
component, including after extension by the residual quadratic space. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix

variable (n : ℕ) (hn : 0 < n)
local notation "Q" => splitForm n

theorem positiveLift_injective : Function.Injective (positiveLift n hn) := by
  intro A B h
  apply Subtype.ext
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  have e := positiveLift_projects n hn A v 0
  rw [h, positiveLift_projects] at e
  have t := congrArg (fun z : Fin n ⊕ Fin n → ℝ ↦ fun i ↦ z (.inl i)) e
  have ht (i : Fin n) := congrFun t i
  funext i
  simpa [isotropicCoordinates, Matrix.mulVec_zero] using (ht i).symm

variable [TopologicalSpace (CliffordAlgebra (splitForm n))]
  [IsModuleTopology ℝ (CliffordAlgebra (splitForm n))]

theorem positiveLift_continuous : Continuous (positiveLift n hn) :=
  (realExterior_continuous n).subtype_mk _

theorem positiveLift_connected [Nontrivial (Fin n)] (A : GLPos (Fin n) ℝ) :
    positiveLift n hn A ∈ connectedComponent (1 : spinGroup (Q)) :=
  positive_maps_into_component _ (positiveLift_continuous n hn) A

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {R : QuadraticForm ℝ W}
    [TopologicalSpace (CliffordAlgebra R)] [IsModuleTopology ℝ (CliffordAlgebra R)]
    (f : splitForm n →qᵢ R)

theorem spinLevi_continuous :
    Continuous ((spinMap f).comp (positiveLift n hn)) :=
  (continuous_spinMap f).comp (positiveLift_continuous n hn)

theorem spinLevi_connected [Nontrivial (Fin n)] (A : GLPos (Fin n) ℝ) :
    spinMap f (positiveLift n hn A) ∈ connectedComponent (1 : spinGroup R) :=
  positive_maps_into_component _ (spinLevi_continuous n hn f) A

end ClassicalFPP.SectionSeven
