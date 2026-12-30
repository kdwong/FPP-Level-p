import AlgebraicFPP.WeightPointPair
import AlgebraicFPP.SphericalMatrixAdjoint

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
open ActiveBlock
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Small" => Matrix T T ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ
variable (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

open WeightLattice
variable (Γ : PairConjugation P)

/-- The half-turn is a real point of the given compact group, even for
a covering group on which no defining matrix action was specified. -/
theorem matrix_half_turn (X : Full) (hX : L.symm X ∈ P.inclusion.range)
    (hr : Γ.lie (L.symm X) = L.symm X) :
    ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      (∀ Z, ⁅X,Z⁆ = 0 → matrixAdjoint R L k Z = Z) ∧
      (∀ Z, ⁅X,⁅X,Z⁆⁆ = -Z → matrixAdjoint R L k Z = -Z) := by
  obtain ⟨k,hk,hf,hg⟩ := adjoint_half_turn R Γ (L.symm X) hX hr
  refine ⟨k,hk,fun Z hz ↦ ?_,fun Z hz ↦ ?_⟩
  · have h : ⁅L.symm X,L.symm Z⁆ = 0 := by rw [← L.symm.map_lie,hz,map_zero]
    rw [matrixAdjoint_apply,hf _ h,L.apply_symm_apply]
  have h : ⁅L.symm X,⁅L.symm X,L.symm Z⁆⁆ = -(L.symm Z) := by
    rw [← L.symm.map_lie,← L.symm.map_lie,hz,map_neg]
  rw [matrixAdjoint_apply,hg _ h,map_neg,L.apply_symm_apply]

end CompactInduction
end SectionNine
end ClassicalFPP
