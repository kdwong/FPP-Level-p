import AlgebraicFPP.QuaternionicProjection
import AlgebraicFPP.HCBottomLayerInput
import AlgebraicFPP.QuaternionicHighest

/-! The input of Theorem 2.3 for a nonzero quaternionic highest weight. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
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

variable (hD : D.HasKillingNorm) {μ : Fin n → ℕ} (hm : Antitone μ) (hne : μ ≠ 0)
variable (T : BottomLayerCartan (B := compactGradingStabilizer P (C.grading μ).val) D
  (C.parabolic hD hm hne))

open CategoryTheory Langlands.HarishChandra ABPTV
variable [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}

def bottomInput (hX : Simple X) {τ : CompactType A₀}
    (hτ : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction τ)
    (hν : D.IsHighestWeight τ (weight C.q (row μ))) :
    BottomLayerInput T X where
  lowestType := τ
  weight := weight C.q (row μ)
  lambdaA := weight C.q (shiftedRow μ)
  irreducible := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hX
  lowest := hτ
  highest := hν
  dominant := by
    refine ⟨C.real_weight hD _, ?_⟩
    intro α hα
    obtain ⟨m,hm⟩ := hν.coroot_nat hD α hα
    rw [hm, Complex.natCast_re]
    exact Nat.cast_nonneg _
  projection := C.isLambdaA hD hm hne T
  contains := C.contains_parameter hD hm hne T


end Matrices
end TypeC
end ClassicalFPP.SectionNine
