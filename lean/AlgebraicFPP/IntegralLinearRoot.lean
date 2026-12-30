import SharedGK.Modules.Basic
import AlgebraicFPP.TypeACoroot
import AlgebraicFPP.IntegralCorootAxis

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

open ABPTV.InvariantDifferentials

theorem integral_difference (Z : C.h) {i j : I} (hij : i ≠ j)
    (h : ∀ k, M.e k Z = (if k = i then 1 else 0) - (if k = j then 1 else 0)) :
    IntegralAxis C.h C.positiveElement Z := by
  obtain ⟨α,hα⟩ := M.differences i j hij
  have he : Z = IsKilling.coroot α.val := by
    apply Subtype.ext
    apply M.injective
    rw [M.diagonal Z,M.diagonal (IsKilling.coroot α.val)]
    congr 1
    funext k
    exact (h k).trans (M.coroot α i j hij hα k).symm
  rw [he]
  exact IntegralAxis.of_root C.h C.positiveElement C.regular α

end DiagonalRepresentation
end ClassicalFPP.SectionNine
