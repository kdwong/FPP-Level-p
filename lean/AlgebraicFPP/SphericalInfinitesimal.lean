import AlgebraicFPP.SphericalShiftedCharacter
import AlgebraicFPP.SphericalCentralAction

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n t : ℕ}
local notation "I" => Fin (n+1)
local notation "T" => Fin t
local notation "J" => Fin (n+1) × Fin t
local notation "N" => (n+1)*t
local notation "Full" => Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ
local notation "Flat" => Matrix (Fin ((n+1)*t)) (Fin ((n+1)*t)) ℂ

variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ)

variable [NeZero t]
open scoped TensorProduct
open Langlands.HarishChandra

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] [FiniteDimensional ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]

/-- Evaluation at $1$ and all its compact translates determine the
infinitesimal character, also in the presence of a split centre. -/
theorem spherical_infinitesimalCharacter (ν : I → ℝ)
    {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
    (he : ∀ (Y : upperBlocks L) x, F.value (X.lieAction Y.val x) =
      normalizedExponent ((Fintype.card T : ℝ)^2) ν (Equiv.refl I)
        (blockCharacter L Y.val) * F.value x)
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full)) :
    HasInfinitesimalCharacter X.lieAction (sphericalCharacter L ν) := by
  rw [sphericalCharacter_eq]
  apply matrix_character_of_functional (N) (orderedLie L) X.lieAction
    (fun k ↦ X.compactAction k) F.value (diagonalExponent t ν)
    F.separates (compact_center_commute L X hinner)
  · intro Y v
    have h := he ⟨_,orderedLie_diagonal L Y⟩ v
    rw [normalizedExponent_diagonal] at h
    exact h
  · intro Y v
    have h := he ⟨_,orderedLie_lower L Y⟩ v
    rw [orderedLie_lower_zero,zero_mul] at h
    exact h

end ClassicalFPP.SectionNine.CompactInduction
