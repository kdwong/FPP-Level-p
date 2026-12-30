import AlgebraicFPP.SphericalHalfTurn
import ClassicalFPP.SphericalActiveHalfTurn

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

variable (Γ : PairConjugation P)

/-- Real compact tangent directions suffice to realize all transpositions
of the diagonal projections. -/
theorem axis_transpositions
    (ρ : Matrix T T ℂ → Matrix T T ℂ) (hc : ∀ z : ℂ, ρ (z • 1) = z • 1)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
    (hr : ∀ i j, Γ.lie (L.symm (planeRotation T i j)) = L.symm (planeRotation T i j))
    (x y : I) :
    ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      ∀ j, matrixAdjoint R L k (axis T (Equiv.swap x y j)) = axis T j := by
  by_cases h : x = y
  · subst y
    refine ⟨1,by rw [map_one,CoordinateConjugation.point_one],fun j ↦ ?_⟩
    rw [Equiv.swap_self,Equiv.refl_apply,matrixAdjoint_apply]
    simp
  have hX : L.symm (planeRotation T x y) ∈ P.inclusion.range := by
    rw [hK,L.apply_symm_apply]
    exact planeRotation_skew ρ hc x y
  obtain ⟨k,hk,hf,hg⟩ := matrix_half_turn (R := R) L Γ _ hX (hr x y)
  exact ⟨k,hk,swap_of_half_turn _ x y (hf _ (planeRotation_pair x y h))
    (hg _ (planeRotation_square x y h)) (fun a ha hb ↦ hf _ (planeRotation_fixed ha hb))⟩

end CompactInduction
end SectionNine
end ClassicalFPP
