import SharedGK.Modules.Basic
import AlgebraicFPP.LeviParameterOrbit
import AlgebraicFPP.TypeALeviPermutations

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

open SectionNine
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerivedCartan_isCartan leviDerived_isKilling
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "D" => Q.leviDerived
local notation "hD" => Q.leviDerivedCartan
local notation "C₀" => Q.leviDerivedPositiveCartan
local notation "pr" => Q.leviDerivedCartanProjection
local notation "inc" => Q.leviDerivedCartanInclusion

local notation "S" => Q.leviDerivedPositiveCartan.rootSystem
local notation "R" => Q.C.rootSystem
local notation "V" => Module.Dual ℂ Q.C.h

variable {I : Type} [Fintype I] [DecidableEq I]
  (M : DiagonalRepresentation Q.C I)

/-- Equality of the normalized infinitesimal characters on the inducing
module permits precisely a reordering inside the equal-grade blocks. -/
theorem block_spectrum_of_levi_character [Q.ambientPair.Presentation]
    (Z : Representations.{0} Q.leviPair) [Nontrivial Z.V]
    {ξ η : V} {grade v : I → ℝ}
    (hg : ∀ i j, M.e i Q.grading = M.e j Q.grading → grade i = grade j)
    (hξ : Q.HasLeviInfinitesimalCharacter Z (ξ - Q.rhoU))
    (hη : Q.HasLeviInfinitesimalCharacter Z (η - Q.rhoU))
    (h : M.HasBlockSpectrum grade v η) : M.HasBlockSpectrum grade v ξ := by
  refine Q.shifted_parameter_invariant Z hξ hη (M.HasBlockSpectrum grade v) ?_ h
  intro α ha x hx
  obtain ⟨i,j,hij,he⟩ := M.roots α
  refine M.block_reflection α i j hij he (hg i j ?_) hx
  exact sub_eq_zero.mp ((LinearMap.congr_fun he Q.grading).symm.trans ha)

end ClassicalFPP.ProperThetaStableParabolic
