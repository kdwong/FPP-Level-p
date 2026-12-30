import AlgebraicFPP.UnitarySectionRotation
import AlgebraicFPP.UnitarySectionTrace
import AlgebraicFPP.PairedPowerSums

/-! Permutation symmetry and extension of the restriction to the section. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ
namespace Frame
variable (T : Frame s J)

theorem swapped (i j : J) (h : i ≠ j) (a : J) :
    ⁅T.rotation i j,T.direction a + T.direction (Equiv.swap i j a)⁆ = 0 ∧
    ⁅T.rotation i j,⁅T.rotation i j,T.direction a - T.direction (Equiv.swap i j a)⁆⁆ =
      -(T.direction a - T.direction (Equiv.swap i j a)) := by
  by_cases hi : a = i
  · subst a
    rw [Equiv.swap_apply_left,lie_add,T.rotation_left i j h,T.rotation_right i j h,
      lie_sub,T.rotation_left i j h,T.rotation_right i j h,
      lie_sub,lie_smul,lie_smul,T.rotation_cross i j h]
    constructor <;> module
  by_cases hj : a = j
  · subst a
    rw [Equiv.swap_apply_right,lie_add,T.rotation_left i j h,T.rotation_right i j h,
      lie_sub,T.rotation_left i j h,T.rotation_right i j h,
      lie_sub,lie_smul,lie_smul,T.rotation_cross i j h]
    constructor <;> module
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  simp [lie_add,T.rotation_other i j a hi hj]

variable {n : ℕ} (f : Module.Dual ℂ (Sym[ℂ]^n (Matrix I I ℂ)))
  (hf : ∀ A : compact s, InvariantAt f ((compact s).incl A))

include hf in
theorem section_permutations (σ : Equiv.Perm J) (x : J → ℂ) :
    diagonalValue f (T.sectionMap (x ∘ σ)) = diagonalValue f (T.sectionMap x) := by
  rw [T.sectionMap_directions,T.sectionMap_directions]
  refine diagonal_permutations f T.direction ?_ σ x
  intro i j h
  exact ⟨T.rotation i j,hf ⟨_,T.rotation_mem i j⟩,
    fun a ↦ (T.swapped i j h a).1,fun a ↦ (T.swapped i j h a).2⟩

include hf in
/-- Restricted to a matching, a compact-invariant polynomial is a
polynomial in the traces of even powers of the defining matrix. -/
theorem section_polynomial :
    (fun x ↦ diagonalValue f (T.sectionMap x)) ∈ Algebra.adjoin ℂ
      (restrictedInvariants T.sectionMap : Set ((J → ℂ) → ℂ)) := by
  refine paired_polynomial_mem f T.root ?_ (T.section_permutations f hf) _ T.even_power_mem
  intro j
  exact ⟨T.mat (j,false) (j,false),hf ⟨_,T.mat_compact (j,false) (j,false) rfl⟩,
    T.axis_weight j⟩

end Frame
end UnitarySection

end ClassicalFPP
