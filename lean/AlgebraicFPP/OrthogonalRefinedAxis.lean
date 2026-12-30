import AlgebraicFPP.OrthogonalRefinedLevi

/-! Identification of a single coordinate in the first refined summand. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g


variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'}
local notation "L₁" => block φ s Q.grading.val
local notation "L₂" => block φ sᶜ Q.grading.val
local notation "L₃" => block φ s Q'.grading.val
local notation "L₄" => block φ sᶜ Q'.grading.val

namespace OrthogonalRefinement

variable (D : OrthogonalRefinement Q Q' φ s)
  {l : Type} [LieRing l] [LieAlgebra ℂ l]
  (S : LieSubalgebra ℂ l)

theorem first_axis {Y : Type} (u : (L₃) ≃ₗ⁅ℂ⁆ S)
    (M : S → Y) (N : (L₃) → Y) (h : ∀ z, M (u z) = N z)
    (x : Q'.l) (y : Y) (hx : ∃ z : L₃, N z = y ∧ x.val = z.val) :
    ∃ v : S, M v = y ∧ x = D.product S u (v,0) := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨u z,(h z).trans hz,Subtype.ext ?_⟩
  rw [D.product_apply,u.symm_apply_apply]
  exact he.trans (add_zero _).symm

end OrthogonalRefinement
end ClassicalFPP.CompactFactor
