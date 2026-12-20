import ClassicalFPP.SectionFourCentralParabolicTrace

/-! The actual positive radical is trace-orthogonal to every
commuting grading direction and, in particular, to its original Levi. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

theorem traceRootFunctional_commuting_vanishes_positive
    {g I : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] [Fintype I] [DecidableEq I]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H : h) (f : g →ₗ⁅ℂ⁆ Matrix I I ℂ) (E : g) (hE : ⁅H.val, E⁆ = 0) :
    (positiveRootSubalgebra h H).toSubmodule ≤ LinearMap.ker (traceRootFunctional f E) := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun alpha ↦ iSup_le fun halpha ↦ ?_
  intro X hX
  change traceRootFunctional f E X = 0
  have he := congrArg (traceRootFunctional f E)
    (IsKilling.lie_eq_smul_of_mem_rootSpace hX H)
  change traceRootFunctional f E ⁅H.val, X⁆ = traceRootFunctional f E (alpha H • X) at he
  rw [traceRootFunctional_adjoint f H.val E 0 (by simpa only [zero_smul] using hE),
    neg_zero, zero_mul, map_smul, smul_eq_mul] at he
  have hn : alpha H ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at halpha
    exact (lt_irrefl 0) halpha
  exact (mul_eq_zero.mp he.symm).resolve_left hn

namespace SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Idx" => Fin n ⊕ Fin n

theorem centralOriginalRadical_trace_commuting
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    (E : g) (hE : ⁅originalNativeParameterElement n (signedContent mu), E⁆ = 0)
    (X : (originalContentParabolic n mu hmu hc).u) :
    Matrix.trace (centralRealSplitMatrixLinear s hs E *
      centralRealSplitMatrixLinear s hs X.val) = 0 := by
  let f : g →ₗ⁅ℂ⁆ Matrix Idx Idx ℂ :=
    (LieSubalgebra.incl (LieAlgebra.Symplectic.sp (Fin n) ℂ)).comp
      (centralRealSplitCoordinates s hs).toLieHom
  exact traceRootFunctional_commuting_vanishes_positive
    (originalNativeFullCartan n)
    (originalNativeFullCartanParameter n (signedContent mu)) f E hE X.property

theorem centralOriginalRadical_trace_levi
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    (E : (originalContentParabolic n mu hmu hc).l)
    (X : (originalContentParabolic n mu hmu hc).u) :
    Matrix.trace (centralRealSplitMatrixLinear s hs E.val *
      centralRealSplitMatrixLinear s hs X.val) = 0 := by
  apply centralOriginalRadical_trace_commuting s hs mu hmu hc E.val
  exact (originalNativeParameterElement_centralizer n (signedContent mu) E.val).mpr E.property

end SectionFour
end ClassicalFPP
