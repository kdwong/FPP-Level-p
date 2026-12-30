import ClassicalFPP.SectionEightInducingLine
import ClassicalFPP.SectionEightWallStabilizer
import AlgebraicFPP.OrdinarySplitInduction

/-! The normalized Levi line on the full stabilizer of the split grading. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV OrdinaryGrading Langlands.LinearAlgebraicGroups
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
  [(splitLevi P (C.splitElement hd)).Presentation]
local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u₀" => rationalStabilizerRestriction P.adjoint H
local notation "L₀" => splitLevi P H
local notation "h₁" => C.real_splitElement hd hr
local notation "h₂" => C.splitElement_theta hd
local notation "N" => splitInduction P H K hP h₁ h₂
local notation "Q" => OrdinaryInduction.NormalizedData.parabolicData (N)
local notation "p₀" => (fun a : (B) →ₐ[ℂ] ℂ ↦ a)
variable (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hη : ∀ D, C.determinantTrace t (P.inclusion D) =
    tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))

include T hδ hη in
/-- The parameter varies by a character trivial on the compact
stabilizer. The Levi line is independent of the parameter. -/
theorem split_line :
    ∃ γ : PairCharacter L₀, (γ.value : B) = u₀ (η : ℂ ⊗[ℝ] A) ∧
      ∀ x : I → ℝ, ∀ Y : (Q).parabolic,
        (N).lineExponent γ.line γ.coordinate (C.splitCharacter hd
          (fun i ↦ (x i:ℂ)) (Q) p₀ hA hK (parabolic P H K hP h₁ h₂)
          (stabilizer_separates P H) (point_stabilizes P H K hP h₁ h₂)) Y =
        splitExponent δ x (C.axial hd Y.val) + C.residualTrace hd t Y.val := by
  have hH : H ∈ (Q).parabolic := by
    rw [OrdinaryGrading.parabolic P H K hP h₁ h₂]
    exact adjointCentralizer_le_nonnegative H (lie_self H)
  have hs : Function.Surjective (Q).projection := fun y ↦
    ⟨_,projection_fixed P H K hP h₁ h₂ y⟩
  exact C.exists_star_line hd T hδ t (N) (parabolic P H K hP h₁ h₂)
    hA hK p₀ (stabilizer_separates P H) (point_stabilizes P H K hP h₁ h₂)
    η hη hH (positive_radical P H K hP h₁ h₂) hs

end ClassicalFPP.SectionEight.StarCoordinates
