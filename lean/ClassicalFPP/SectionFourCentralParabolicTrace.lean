import ClassicalFPP.TraceRootFunctional
import ClassicalFPP.SectionFourCentralOrdinaryFrameAdjoint
import ClassicalFPP.SectionFourOriginalContentParabolic

/-! Trace orthogonality for the actual original content parabolic. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Idx" => Fin n ⊕ Fin n

/-- Any positive grading eigenvector is trace-orthogonal to the actual
original parabolic, in the same real split frame as the plane factors. -/
theorem centralOriginalParabolic_trace_positive
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    (E : g) (a : ℝ) (ha : 0 < a)
    (hE : ⁅originalNativeParameterElement n (signedContent mu), E⁆ = (a : ℂ) • E)
    (X : (originalContentParabolic n mu hmu hc).q) :
    Matrix.trace (centralRealSplitMatrixLinear s hs E *
      centralRealSplitMatrixLinear s hs X.val) = 0 := by
  let f : g →ₗ⁅ℂ⁆ Matrix Idx Idx ℂ :=
    (LieSubalgebra.incl (LieAlgebra.Symplectic.sp (Fin n) ℂ)).comp
      (centralRealSplitCoordinates s hs).toLieHom
  have h := traceRootFunctional_vanishes_nonnegative
    (originalNativeFullCartan n)
    (originalNativeFullCartanParameter n (signedContent mu)) f E a ha hE
  exact h X.property

end ClassicalFPP.SectionFour
