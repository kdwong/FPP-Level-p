import ClassicalFPP.SectionTenProductRoots
import ClassicalFPP.ProductCompactRho

/-! The half-sum of positive roots of a product. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen.ProductSystem

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M] [IsKilling ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (E : N ≃ₗ⁅ℂ⁆ (L × M)) (C : PositiveCartan L) (D : PositiveCartan M)


theorem rho : (positive E C D).rho = join E C D (C.rho,D.rho) := by
  classical
  let f (γ : (cartan E C D).root) :=
    if 0 < (γ.val (direction E C D)).re then γ.val.toLinear else 0
  let a (α : C.h.root) := if 0 < (α.val C.positiveElement).re then α.val.toLinear else 0
  let b (β : D.h.root) := if 0 < (β.val D.positiveElement).re then β.val.toLinear else 0
  have h₁ (α : C.h.root) : f (roots E C D (.inl α)) = join E C D (a α,0) := by
    change f (left E C D α) = _
    dsimp only [f,a]
    rw [left_direction]
    split_ifs
    · exact left_linear E C D α
    exact (join E C D).map_zero.symm
  have h₂ (β : D.h.root) : f (roots E C D (.inr β)) = join E C D (0,b β) := by
    change f (right E C D β) = _
    dsimp only [f,b]
    rw [right_direction]
    split_ifs
    · exact right_linear E C D β
    exact (join E C D).map_zero.symm
  have hsum := sum_of_sum_equiv (roots E C D) (join E C D).toLinearMap f a b h₁ h₂
  simp only [PositiveCartan.rho, Finset.sum_filter]
  change (1 / 2 : ℂ) • (∑ γ, f γ) =
    join E C D ((1 / 2 : ℂ) • (∑ α, a α), (1 / 2 : ℂ) • (∑ β, b β))
  rw [hsum]
  exact ((join E C D).map_smul (1 / 2 : ℂ) (∑ α, a α, ∑ β, b β)).symm

end ClassicalFPP.SectionTen.ProductSystem
