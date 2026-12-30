import AlgebraicFPP.RealProjection
import AlgebraicFPP.HCBottomLayerInput
import AlgebraicFPP.CompactHighestIntegral

/-! The lowest compact type and its projected parameter in the real case. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hv : Antitone v) (hp : ∃ i, 1 < v i)
variable (T : BottomLayerCartan (B := compactGradingStabilizer P (C.grading v).val) D
  (C.parabolic hD hn hv hp))

open CategoryTheory Langlands.HarishChandra ABPTV
variable [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}

def bottomInput (h₀ : ∀ i, 0 ≤ v i) (hX : Simple X) {τ : CompactType A₀}
    (hτ : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction τ)
    (hν : D.IsHighestWeight τ (weight C.q v)) :
    BottomLayerInput T X where
  lowestType := τ
  weight := weight C.q v
  lambdaA := weight C.q (shiftedRow v)
  irreducible := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hX
  lowest := hτ
  highest := hν
  dominant := by
    refine ⟨C.real_weight hn _, ?_⟩
    intro α hα
    obtain ⟨m,hm⟩ := hν.coroot_nat hD α hα
    rw [hm, Complex.natCast_re]
    exact Nat.cast_nonneg _
  projection := C.isLambdaA hD hn hv hp T h₀
  contains := C.contains_parameter hD hn hv hp T


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
