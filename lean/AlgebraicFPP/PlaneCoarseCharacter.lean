import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitKilling
import ClassicalFPP.TrivialCompactDifferential
import ClassicalFPP.CartanCompactKillingForm

/-! Extension of a continuous parameter to a coarser parabolic. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u


namespace IsFlag
variable {H : ℂ ⊗[ℝ] g} {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {L : GKCoordinates B W} [pL : L.Presentation] {F : NormalizedData P.pairCoordinates L}
    (D : IsFlag P u H F)
local notation "κ" => killingForm ℂ (G)
local notation "q" => F.parabolicData.parabolic
local notation "π" => F.parabolicData.projection

include D in
theorem central_character (Y : G) (a : ℂ) (hy : Y ∈ P.p)
    (hY : ∀ Z ∈ W, ⁅Y,Z⁆ = 0) (hfix : (O).adjoint.coact Y = Y ⊗ₜ[ℂ] (1:B)) :
    ∃ χ : PairCharacter F.parabolicData.parabolicPair, χ.value.val = 1 ∧
      ∀ x : q, χ.differential x = a * κ Y x.val := by
  let L := a • (κ Y).comp (q).incl.toLinearMap
  have h (x : q) : L x = a * κ Y x.val := rfl
  let d : (q) →ₗ⁅ℂ⁆ ℂ :=
    { toLinearMap := L
      map_lie' := by
        intro x y
        change L ⁅x,y⁆ = ⁅L x,L y⁆
        rw [h,D.zeroBrackets Y hY,mul_zero,Ring.lie_def,mul_comm,sub_self] }
  refine ⟨PairCharacter.ofTrivialCompact _ (fun p : B →ₐ[ℂ] ℂ ↦ p) pL.separates d ?_ ?_,rfl,h⟩
  · exact fun p X ↦ congrArg (a * ·) (D.fixedAt Y hfix p X)
  · intro z
    change L (F.parabolicData.parabolicPair.inclusion z) = 0
    rw [h,D.compact_orthogonal Y hy,mul_zero]

#print axioms central_character
end IsFlag
end ClassicalFPP.OrdinaryGrading
