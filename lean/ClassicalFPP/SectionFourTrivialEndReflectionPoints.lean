import ClassicalFPP.SectionFourTrivialEndReflectionNativeProjection
import ClassicalFPP.SectionFourTrivialEndBlockAxis

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "A" => compactSymplecticCoordinateAlgebra n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (q : Fin b)

local notation "x" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "P" => lemma47SplitLeviPair x

include hd he in
/-- At a point of the original fine compact stabilizer, the end
submatrix preserves the active coordinate and acts on it by a sign. -/
theorem prescribedEndFineCompact_axis (p : B →ₐ[ℂ] ℂ) :
    let a := prescribedEndAxes e q
    let X := (lemma47SignedWallNativePoint x (toConv p)).val.submatrix a a
    let i := Fin.last m
    (∀ j, j ≠ i → X i j = 0) ∧ (∀ j, j ≠ i → X j i = 0) ∧ X i i * X i i = 1 := by
  intro a X i
  let g := lemma47SplitCompactBlockPointsEquiv I e d hd he p
  let Y := (lemma47SignedWallNativePoint x (toConv p)).val
  let L : J := .inr (.inr q)
  let V := g.val.1.val
  exact matrixEndAxis_of_blockDiagonal Y e a (V.toBlocks₁₁ + Complex.I • V.toBlocks₁₂)
    (fun j ↦ (g.val.2 j).val) L 0 (lemma47SplitCompact_nativePhaseMatrix I e d hd he p)
    (prescribedEndFrame_line e q) (prescribedEndFrame_residual e q)
    (orthogonalFinOne_entry_mul_self (g.val.2 L).val (g.property.2 L))

end ClassicalFPP.SectionFour
