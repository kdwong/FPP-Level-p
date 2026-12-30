import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCrossExtremal

/-! The change of the compact weight evaluated on an arbitrary diagonal. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

theorem extremal_difference {μ ν : UnitaryWeight p q} (i j : I)
    (hw : RowExtremal (topBracket p q) μ.top ν.top (single i j 1))
    (hw' : RowExtremal (bottomBracket p q) μ.bottom ν.bottom (single i j 1))
    (a : (I) → ℂ) :
    (∑ k, ν.matrixEntry k * a k) =
      (∑ k, μ.matrixEntry k * a k) + (a i - a j) := by
  let α : Fin p → ℂ := fun l ↦ a (finSumFinEquiv (Sum.inl l : Fin p ⊕ Fin q))
  let β : Fin q → ℂ := fun l ↦ a (finSumFinEquiv (Sum.inr l : Fin p ⊕ Fin q))
  have he : unitaryBlockDiagonal (diagonal α) (diagonal β) = diagonal a := by
    rw [block_diagonal_join]
    congr 1
    funext u
    obtain ⟨l|l,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective u <;>
      simp [α,β]
  have hh := congrArg (fun t : Module.End ℂ (M) ↦ t (single i j 1))
    (show topBracket p q (diagonal α) + bottomBracket p q (diagonal β) =
      LieAlgebra.ad ℂ (M) (diagonal a) by
        unfold topBracket bottomBracket
        rw [LieHom.comp_apply,LieHom.comp_apply,← map_add,blocks_add,he])
  rw [LinearMap.add_apply,hw.2.1,hw'.2.1,← add_smul] at hh
  change _ = ⁅diagonal a,single i j (1:ℂ)⁆ at hh
  rw [bracket_diag] at hh
  have e := smul_left_injective ℂ hw.1 hh
  simp only [sub_mul,Finset.sum_sub_distrib] at e
  rw [sum_matrix_entries,sum_matrix_entries,← e]
  unfold α β
  abel

end UnitaryMatrixCoordinates

end ClassicalFPP
