import AlgebraicFPP.Symplectic.SplitMatrixExtension
import AlgebraicFPP.Symplectic.SplitRetainedTensor

/-! The symplectic tensor factor with its specified ambient matrix inclusion. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


def IsResidual {n m : ℕ} {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    (ρ : g → SpLie n) (a : Fin m → Fin n)
    (Z : Representations.{0} P) (X : HC.{0} (splitSymplecticPresentation m).pair) : Prop :=
  (ABPTV.inCoordinates (splitSymplecticPresentation m) X).IsIrreducible ∧
    ∃ (j : SpLie m → g) (W : ModuleCat.{0} ℂ) (T : X.obj.V ⊗[ℂ] W →ₗ[ℂ] Z.V),
      (∀ x, ExtendsOn a (ρ (j x)) x) ∧ Function.Bijective T ∧
      ∀ x v w, T (X.obj.lieAction x v ⊗ₜ[ℂ] w) =
        Z.action (j x) (T (v ⊗ₜ[ℂ] w))

variable {n : ℕ} (c : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c
local notation "P" => originalGradedLeviPair n c
variable {Γ : PairConjugation (originalGradedLeviPair n c)} {M : Representations.{0} (originalGradedLeviPair n c)}
  (S : LeviTensorFactors c (zeroContentProductAxes c)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij)) Γ M)
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra

/-- The original zero factor, including the case of rank zero. -/
theorem isResidual : IsResidual (fun x : originalGradedLevi n c ↦ x.val)
    (contentLevelIndex c 0) M (Y₀) := by
  obtain ⟨T,hT,hL⟩ := tensor c S
  exact ⟨zeroGradeObject_irreducible (c₂) (h₂) S.W S.W_harishChandra S.W_irreducible,
    fun x ↦ zeroFactorProductLieEquiv c (x,0), S.Y.V, T, zero_extends c, hT, hL⟩

end Retained

end ClassicalFPP.SectionFour
