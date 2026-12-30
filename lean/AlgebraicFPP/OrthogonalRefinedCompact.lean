import ClassicalFPP.CartanEigenspaces
import AlgebraicFPP.OrthogonalRefinedLevi

/-! Projection of a compact element of the refined Levi onto its
first summand remains compact. -/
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
  (e : (block φ s Q.grading.val) ≃ₗ⁅ℂ⁆ l) (S : LieSubalgebra ℂ l)
  (h : ∀ (x : block φ s Q.grading.val) (y : block φ sᶜ Q.grading.val),
    x.val + y.val ∈ Q'.l ↔ e x ∈ S)
local notation "i₃" => LieSubalgebra.inclusion D.left

local notation "Θ" => complexificationLieEquiv P.theta

theorem first_compact (L : (L₃) ≃ₗ⁅ℂ⁆ S) (X : Q'.l) (hx : X.val ∈ P.k) :
    (L.symm (((D.product S L).symm X).1)).val ∈ P.k := by
  obtain ⟨⟨x,y⟩,hxy⟩ := (D.product S L).surjective X
  change D.product S L (x,y) = X at hxy
  subst X
  rw [LieEquiv.symm_apply_apply]
  rw [D.product_apply] at hx
  let z := L.symm x
  change z.val ∈ P.k
  have ht : (Θ) (z.val + y.val) = z.val + y.val :=
    (cartan_compact_iff_complexTheta_fixed P _).mp hx
  rw [map_add] at ht
  have hm : (Θ) z.val - z.val = y.val - (Θ) y.val :=
    sub_eq_sub_iff_add_eq_add.mpr (ht.trans (add_comm _ _))
  apply (cartan_compact_iff_complexTheta_fixed P _).mpr
  apply sub_eq_zero.mp
  apply block_disjoint φ s Q'.grading.val
  · exact (L₃).sub_mem (D.cut.cartan_block _ z.property) z.property
  rw [hm]
  exact (L₄).sub_mem y.property (D.cut.complement.cartan_block _ y.property)

end OrthogonalRefinement
end ClassicalFPP.CompactFactor
