import AlgebraicFPP.AdjointMatrixProduct
import AlgebraicFPP.SphericalMatrixAdjoint
import ClassicalFPP.InnerMatrixAutomorphism

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I


namespace CompactInduction
open ActiveBlock CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Small" => Matrix T T ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ
variable (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable [FiniteDimensional ℂ l]

/-- For a connected compact group the adjoint action on the full matrix
Lie algebra is by inner automorphisms. A lift of the defining matrix
representation to the group is unnecessary. -/
theorem inner_adjoint_of_connected
    (hconn : ∀ b : ℂ ⊗[ℝ] A, b * b = b → b = 0 ∨ b = 1)
    (k : R.K) : ∃ g : (Full)ˣ, ∀ Z, matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full) :=
  inner_of_matrix_mul (matrixAdjoint R L k).toLinearEquiv
    (adjoint_product_of_connected R hconn L k)

end CompactInduction
end SectionNine
end ClassicalFPP
