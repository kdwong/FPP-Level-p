import SharedGK.Modules.Basic
import AlgebraicFPP.TypeALeviSpectrum
import AlgebraicFPP.RealDiagonalSpectrum
import AlgebraicFPP.RealAngularParabolic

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

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)

theorem spectrum_of_proper_character (hp : ∃ i, 1 < planeRow hN μ i)
    [(C.parabolic hD hn (planeRow_antitone hN hm) hp).ambientPair.Presentation]
    (Z : Representations.{0} (C.parabolic hD hn (planeRow_antitone hN hm) hp).leviPair)
    [Nontrivial Z.V]
    {ξ η : Module.Dual ℂ (C.parabolic hD hn (planeRow_antitone hN hm) hp).C.h}
    (hξ : (C.parabolic hD hn (planeRow_antitone hN hm) hp).HasLeviInfinitesimalCharacter Z
      (ξ - (C.parabolic hD hn (planeRow_antitone hN hm) hp).rhoU))
    (hη : (C.parabolic hD hn (planeRow_antitone hN hm) hp).HasLeviInfinitesimalCharacter Z
      (η - (C.parabolic hD hn (planeRow_antitone hN hm) hp).rhoU))
    (hv : C.HasSpectrum hN hm u η) : C.HasSpectrum hN hm u ξ := by
  refine (C.parabolic hD hn (planeRow_antitone hN hm) hp).block_spectrum_of_levi_character
    C.fullCoordinates Z (ξ := ξ) (η := η) (grade := planeEntries (odd := odd) (angularRow (planeRow hN μ)))
    (v := realSpectrum hN hm u) ?_ hξ hη hv
  intro i j h
  exact Complex.ofReal_injective (((C.grading_entry (planeRow hN μ) i).symm.trans h).trans
    (C.grading_entry (planeRow hN μ) j))

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
