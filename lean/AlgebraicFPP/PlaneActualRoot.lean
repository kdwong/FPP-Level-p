import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingParameter
import AlgebraicFPP.PlaneRelativeIntegrals

/-! Actual restricted eigenvectors and their weights in a signed matrix resolution. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

/-- A joint restricted weight of the given Lie algebra. -/
def Joint (β : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ X : G, X ≠ 0 ∧ ∀ z, ⁅F.H z,X⁆ = (β z:ℂ) • X

variable {F} {β : (Fin r → ℝ) → ℝ}

theorem Joint.difference (h : F.Joint β) :
    ∃ i j : Spaces r, ∀ z, β z = eigenvalue z i - eigenvalue z j := by
  obtain ⟨X,hX,h⟩ := h
  obtain ⟨i,j,hn⟩ : ∃ i j, F.R.block i j (F.L X) ≠ 0 := by
    by_contra! hz
    refine hX (F.faithful ?_)
    rw [map_zero]
    exact F.R.ext_block (fun i j ↦ by rw [hz,map_zero])
  refine ⟨i,j,fun z ↦ ?_⟩
  have he := (F.axes z).bracket i j (F.L X)
  rw [← F.L.map_lie,h,map_smul,map_smul] at he
  apply Complex.ofReal_injective
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show
    ((β z:ℂ) - ((eigenvalue z i - eigenvalue z j : ℝ):ℂ)) • F.R.block i j (F.L X) = 0 by
      rw [sub_smul,he,sub_self])).resolve_right hn)

theorem Joint.relative (h : F.Joint β) : RelativeWeight (id : Spaces r → Spaces r) β := by
  obtain ⟨i,j,he⟩ := h.difference
  refine ⟨Matrix.single i j 1, ?_, fun z ↦ ?_⟩
  · intro e
    have hh := congrArg (fun M : Matrix (Spaces r) (Spaces r) ℂ ↦ M i j) e
    simp at hh
  ext p q
  rw [Matrix.sub_apply,planeDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul,Matrix.single_apply]
  split
  · rename_i hp
    rcases hp with ⟨rfl,rfl⟩
    simp [he]
  simp

#print axioms Joint.relative
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
