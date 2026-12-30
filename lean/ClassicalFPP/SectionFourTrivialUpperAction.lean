import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.EvaluationDirection
import ClassicalFPP.SectionFourTrivialDirection
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.SectionFourTrivialSign

/-! Evaluation of the deformation on the enlarged standard module. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ)
  (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => @lemma47SplitAxis n (Fin m) J I e d
local notation "P" => originalSymplecticCartanPair n
local notation "N" => lemma47SplitNormalizedData (n := n) w
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 900000
local notation "χ" t => lemma47SplitDeterminantParameters (n := n) w d t

/-- On the upper symmetric square the moving diagonal functional
has coefficient `v I / 4`. -/
abbrev plateauTrivialLine_upper_action_sub (S : Finset (Fin b)) (t : J → ℂ) (v : ℂ) :=
  (N).parameterEvaluation_direction (P).preservesBracket (χ t)
    (χ (plateauTrivialLineParameters S t v))
    (v • zeroMovingLineEvaluation (S.map (plateauTrivialLineAxis e)))
    (plateauTrivialLine_differential e d hd he S t v)
    (fun D ↦ by
      have hD : (P).inclusion D ∈ (P).k := by
        rw [← show (P).inclusion.range = (P).k from (P).range_eq_fixed]
        exact ⟨D, rfl⟩
      change v * zeroMovingLineEvaluation _ ((P).inclusion D) = 0
      rw [zeroMovingLineEvaluation_compact_zero _ ⟨_, hD⟩, mul_zero])
    (lemma47_original_parabolic_compact_tangent_span n w)
    (fun B : symmetricMatrices (Fin n) ↦
      (originalNativeSymplecticMatrixCoordinates n).lie.symm (symplecticUpper B))
    (fun B ↦ v * (Complex.I / 4) * ∑ i ∈ S.map (plateauTrivialLineAxis e), B.val i i)
    (fun B ↦ by
      change v * zeroMovingLineEvaluation _ ((originalNativeSymplecticMatrixCoordinates n).lie.symm
        (symplecticUpper B)) = _
      rw [zeroMovingLineEvaluation_native_upper, ← mul_assoc])

end ClassicalFPP.SectionFour
