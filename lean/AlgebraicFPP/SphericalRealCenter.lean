import AlgebraicFPP.SphericalCentralReduction
import ClassicalFPP.SphericalActiveRealQuaternionicAdjoints

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "T" => Fin 1
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ



open ABPTV
variable {l : Type} [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
  {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {P : GKCoordinates A l} [P.Presentation]

theorem real_center
    (L : l ≃ₗ⁅ℂ⁆ (Full))
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew Matrix.transpose (L Z))
    (hred : RationalComodule.IsLinearlyReductive.{0} A) :
    CentralModuloCharacter P.inclusion (fun _ ↦ 0) :=
  central_spherical (P := P) L orthogonalAdjoint hK
    Matrix.transpose_one Matrix.transpose_transpose Matrix.transpose_mul
    Matrix.trace_transpose (fun a _ ↦ scalar_of_size_one a) hred

end ClassicalFPP.SectionNine.CompactInduction
