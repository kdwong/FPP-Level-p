import SharedGK.Modules.Basic
import TauCeti.LinearAlgebra.Eigenspace.BaseChange
import ClassicalFPP.RetainedLieResults

/-! The eigenspaces of the complexified Cartan involution. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.SectionSix
theorem cartan_compact_iff_complexTheta_fixed
    {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    (P : CartanPair A₀ g₀) (X : ℂ ⊗[ℝ] g₀) :
    X ∈ P.k ↔ complexificationLieEquiv P.theta X = X := by
  have hfix : (fixedLieSubalgebra P.theta).toSubmodule =
      Module.End.eigenspace P.theta.toLinearMap 1 := by
    ext x
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact mem_fixedLieSubalgebra P.theta x
  change X ∈ (fixedLieSubalgebra P.theta).toSubmodule.baseChange ℂ ↔ _
  rw [hfix, ← Module.End.eigenspace_baseChange_of_flat, Module.End.mem_eigenspace_iff]
  simp only [map_one, one_smul]
  rfl

section
universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
theorem cartan_noncompact_iff_complexTheta_neg (X : 𝔤) :
    X ∈ P.p ↔ complexificationLieEquiv P.theta X = -X := by
  change X ∈ (Module.End.eigenspace P.theta.toLinearMap (-1)).baseChange ℂ ↔ _
  rw [← Module.End.eigenspace_baseChange_of_flat]
  rw [Module.End.mem_eigenspace_iff]
  simp only [map_neg, map_one, neg_one_smul]
  rfl
end

section
universe a g
variable {A₀ : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}
local notation "θ" => complexificationLieEquiv P.theta

theorem parabolic_complexTheta_involutive : Function.Involutive θ := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    simp only [complexificationLieEquiv_tmul]
    rw [P.isCartan.1 x]
end
end ClassicalFPP.SectionSix
