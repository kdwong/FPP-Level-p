import SharedGK.Modules.Basic
import AlgebraicFPP.TypeALeviPermutations

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

/-- For a scalar grading every permutation of the diagonal is allowed.
In this case the ambient central character suffices. -/
theorem block_spectrum_of_central_character {grade v : I → ℝ}
    (hg : ∀ i j, grade i = grade j) {ξ η : Module.Dual ℂ C.h}
    (he : C.centralCharacter ξ = C.centralCharacter η)
    (h : M.HasBlockSpectrum grade v η) : M.HasBlockSpectrum grade v ξ := by
  obtain ⟨w,hw⟩ := (C.centralCharacter_eq_iff _ _).mp he
  rw [hw]
  clear hw
  obtain ⟨w,hw⟩ := w
  change M.HasBlockSpectrum grade v (w • η)
  clear he
  revert η
  induction hw using RootPairing.weylGroup.induction with
  | mem α =>
    intro η hη
    obtain ⟨i,j,hij,hα⟩ := M.roots α
    rw [RootPairing.Equiv.reflection_smul]
    exact M.block_reflection α i j hij hα (hg i j) hη
  | one =>
    intro η hη
    rwa [one_smul]
  | mul x y _ _ hx hy =>
    intro η hη
    rw [mul_smul]
    exact hx (hy hη)

end DiagonalRepresentation
end ClassicalFPP.SectionNine
