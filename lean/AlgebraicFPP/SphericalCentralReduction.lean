import AlgebraicFPP.SphericalInvariantExtension
import AlgebraicFPP.CentralModuloCharacter
import ClassicalFPP.SphericalActiveAdjointTrace

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

open ABPTV
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {P : GKCoordinates A l} [P.Presentation] [FiniteDimensional ℂ l]
variable (ρ : Matrix T T ℂ →ₗ[ℂ] Matrix T T ℂ)

/-- The compact centralizer acts on spherical vectors through the center
of the universal enveloping algebra. The compact group may be disconnected. -/
theorem central_spherical [Nonempty T]
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
    (h₁ : ρ 1 = 1) (hi : Function.Involutive ρ)
    (hm : ∀ a b, ρ (a*b) = ρ b * ρ a)
    (ht : ∀ a, Matrix.trace (ρ a) = Matrix.trace a)
    (hc : ∀ a, ρ a = a → ∃ c : ℂ, a = c • 1)
    (hred : RationalComodule.IsLinearlyReductive.{0} A) :
    CentralModuloCharacter P.inclusion (fun _ ↦ 0) :=
  central_modulo_trivial (P := P) (symmetricSpace L ρ)
    (symmetricSpace_isCompl L P.inclusion ρ hK hi)
    (matrixTracePairing L) (matrixTracePairing_nondegenerate L)
    (matrixTracePairing_invariant L) (matrixTracePairing_comm L)
    (symmetricSpace_orthogonal L P.inclusion ρ hK hm ht)
    (invariant_extension L P.inclusion ρ hK h₁ hm hc) hred

end ClassicalFPP.SectionNine.CompactInduction
