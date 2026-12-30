import ClassicalFPP.SphericalActiveSkewPart
import AlgebraicFPP.SphericalMatrixAdjoint
import AlgebraicFPP.Symplectic.TraceCoordinates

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
    (ρ : Matrix T T ℂ → Matrix T T ℂ)
    (h₀ : ρ 0 = 0) (hn : ∀ X, ρ (-X) = -ρ X) (hi : Function.Involutive ρ)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))

include h₀ hn hi hK in
theorem matrix_splitting (Z : l) :
    ∃ U : upperBlocks L, blockCharacter L U.val = blockCharacter L Z ∧
      ∃ W ∈ P.inclusion.range, Z = U.val + W := by
  let W := L.symm (skewPart ρ (L Z))
  have hw : L W = skewPart ρ (L Z) := L.apply_symm_apply _
  have h₁ : W ∈ P.inclusion.range := by
    rw [hK,hw]
    exact skewPart_skew ρ h₀ hn hi _
  have h₂ : Z - W ∈ upperBlocks L := by
    change L (Z - W) ∈ triangular n T
    rw [map_sub,hw]
    exact skewPart_upper ρ _
  refine ⟨⟨Z-W,h₂⟩,?_,W,h₁,(sub_add_cancel _ _).symm⟩
  change ActiveBlock.diagonal (L (Z - W)) = ActiveBlock.diagonal (L Z)
  rw [map_sub,hw,skewPart_diagonal]

include h₀ hn hi hK in
theorem matrix_splitting_lift (R : P.Presentation) (Z : l) :
    ∃ U : upperBlocks L, blockCharacter L U.val = blockCharacter L Z ∧
      ∃ D : R.pair.group.Lie, Z = U.val + R.pair.embedding D := by
  obtain ⟨U,hu,W,⟨D,rfl⟩,hz⟩ := matrix_splitting L ρ h₀ hn hi hK Z
  obtain ⟨E,rfl⟩ := R.onto D
  exact ⟨U,hu,E,by rw [← R.embedding]; exact hz⟩

include h₀ hn hi hK in
theorem matrix_compact_span :
    (upperBlocks L).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := by
  apply top_unique
  intro X _
  obtain ⟨U,_,W,hW,hX⟩ := matrix_splitting L ρ h₀ hn hi hK X
  exact Submodule.mem_sup.mpr ⟨U.val,U.property,W,hW,hX.symm⟩

end CompactInduction
end SectionNine
end ClassicalFPP
