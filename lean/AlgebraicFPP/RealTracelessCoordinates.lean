import SharedGK.Modules.Basic
import AlgebraicFPP.RealFormFixedImage
import AlgebraicFPP.TypeACartan

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

open SectionNine
local notation "V" => Matrix I I ℂ

/-- A faithful real representation identifying the real Lie algebra
with the fixed traceless matrices of the conjugation s. -/
structure IsFixedSpecialLinear (s : (Matrix I I ℂ) →ₗ⋆[ℂ] Matrix I I ℂ)
    (f : g →ₗ⁅ℝ⁆ Matrix I I ℂ) : Prop where
  faithful : Function.Injective f
  fixed (x : g) : s (f x) = f x
  traceless (x : g) : (f x).trace = 0
  onto (Y : Matrix I I ℂ) : Y.trace = 0 → s Y = Y → ∃ x, f x = Y

/-- In a real form of the special linear Lie algebra, all off-diagonal
matrix units occur after extension of scalars. -/
theorem IsFixedSpecialLinear.realization
    {s : (Matrix I I ℂ) →ₗ⋆[ℂ] Matrix I I ℂ} {f : g →ₗ⁅ℝ⁆ Matrix I I ℂ}
    (h : IsFixedSpecialLinear s f)
    (hs : Function.Involutive s) (ht : ∀ Y : V, Y.trace = 0 → (s Y).trace = 0) :
    ∃ M : MatrixRealization (ℂ ⊗[ℝ] g) I, ∀ X,
      M.φ (complexificationConjugation g X) = s (M.φ X) := by
  refine ⟨⟨extendReal f,extendReal_injective f s h.fixed h.faithful,?_⟩,
    extendReal_conj f s h.fixed⟩
  intro i j hij
  have hy := trace_single_eq_of_ne i j (1 : ℂ) hij
  exact extendReal_mem_of_fixed f s (LinearMap.ker (Matrix.traceLinearMap I ℂ ℂ))
    h.onto _ hy (ht _ hy) (hs _)

end Complexification
end ClassicalFPP.ABPTV
