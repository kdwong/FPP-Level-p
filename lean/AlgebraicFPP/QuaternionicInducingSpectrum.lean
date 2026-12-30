import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicSelected
import AlgebraicFPP.QuaternionicDiagonalSpectrum
import AlgebraicFPP.AngularInducingParameter

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
variable (hD : D.HasKillingNorm) {μ : Fin n → ℕ} (hm : Antitone μ)

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (K : CompactRealization A₀)
  (hP : P.AdjointDefinedOverReal) (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  (X : HC.{0} (ambient P ha))

/-- The spectral assertion for a lowest-type realization at the angular
parabolic. In the scalar case the character is the ambient one. -/
def HasInducingSpectrum (u : Fin n → ℝ) : Prop := by
  classical
  letI := ambientPresentation P ha
  exact ∃ ξ : Module.Dual ℂ C.fullCartan.h,
    C.HasSpectrum μ u ξ ∧
    if hp : μ ≠ 0 then
      let Q := C.parabolic hD hm hp
      letI := restrictedPresentation Q (K.reductiveLevis hP Q)
      let T := (C.chambers hD hm hp).bottom hD hk hP
      T.IsInducingParameter X (weight C.q (row μ)) ξ
    else
      HasInfinitesimalCharacter X.obj.lieAction (C.fullCartan.centralCharacter ξ)

end Matrices
end TypeC
end ClassicalFPP.SectionNine
