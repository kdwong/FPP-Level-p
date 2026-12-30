import SharedGK.Modules.Basic
import AlgebraicFPP.RealFormFixedImage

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

/-- A real representation onto the fixed subalgebra of a complex
matrix Lie algebra. -/
structure IsFixedMatrixLie (W : LieSubalgebra ℂ (Matrix I I ℂ))
    (s : Matrix I I ℂ →ₗ⋆[ℂ] Matrix I I ℂ) (f : g →ₗ⁅ℝ⁆ Matrix I I ℂ) : Prop where
  faithful : Function.Injective f
  fixed (x : g) : s (f x) = f x
  mem (x : g) : f x ∈ W
  onto (Y : Matrix I I ℂ) : Y ∈ W → s Y = Y → ∃ x, f x = Y

/-- The complexification identifies with the whole algebra when the
matrix equations are preserved by the conjugation. -/
theorem IsFixedMatrixLie.realization
    {W : LieSubalgebra ℂ (Matrix I I ℂ)}
    {s : Matrix I I ℂ →ₗ⋆[ℂ] Matrix I I ℂ} {f : g →ₗ⁅ℝ⁆ Matrix I I ℂ}
    (h : IsFixedMatrixLie W s f) (hs : Function.Involutive s) (ht : ∀ X ∈ W, s X ∈ W) :
    ∃ φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ W, ∀ X,
      (φ (complexificationConjugation g X)).val = s (φ X).val := by
  let F : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ W := {
    toLinearMap := (extendReal f).toLinearMap.codRestrict W.toSubmodule
      (extendReal_lands f W.toSubmodule h.mem)
    map_lie' := by
      intro x y
      exact Subtype.ext ((extendReal f).map_lie x y) }
  have hi : Function.Injective F := by
    intro X Y hXY
    exact extendReal_injective f s h.fixed h.faithful (congrArg Subtype.val hXY)
  have he : Function.Surjective F := by
    rintro ⟨Y,hY⟩
    obtain ⟨X,hX⟩ := extendReal_mem_of_fixed f s W.toSubmodule h.onto Y hY (ht _ hY) (hs Y)
    exact ⟨X,Subtype.ext hX⟩
  exact ⟨LieEquiv.ofBijective F ⟨hi,he⟩,extendReal_conj f s h.fixed⟩

end Complexification
end ClassicalFPP.ABPTV
