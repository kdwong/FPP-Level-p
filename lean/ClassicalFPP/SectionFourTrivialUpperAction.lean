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
local notation "Std" t => (N).parameterFunctor (χ t) (P).preservesBracket
local notation "Ev" t => (N).parameterEvaluation (P).preservesBracket (χ t)

include e d hd he in
/-- On the actual enlarged standard modules, the evaluations of the
varying actions on matched compact maps differ by the moving diagonal
functional. On the upper symmetric square its scalar is `v I / 4`. -/
theorem plateauTrivialLine_upper_action_sub (S : Finset (Fin b)) (t : J → ℂ) (v : ℂ)
    (Z : PairModule (lemma47SplitLeviPair (n := n) w)) {U : Type} [AddCommGroup U] [Module ℂ U]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) U]
    (j₀ : letI := ((Std t).obj Z).coaction
      Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) U ((Std t).obj Z).V)
    (j₁ : letI := ((Std (plateauTrivialLineParameters S t v)).obj Z).coaction
      Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) U
        ((Std (plateauTrivialLineParameters S t v)).obj Z).V)
    (hmatch : ∀ u, (Ev t) Z (j₀ u) = (Ev (plateauTrivialLineParameters S t v)) Z (j₁ u))
    (B : symmetricMatrices (Fin n)) (u : U) :
    let X := (originalNativeSymplecticMatrixCoordinates n).lie.symm (symplecticUpper B)
    let t' := plateauTrivialLineParameters S t v
    (Ev t') Z (((Std t').obj Z).action X (j₁ u)) - (Ev t) Z (((Std t).obj Z).action X (j₀ u)) =
      (v * (Complex.I / 4) * ∑ i ∈ S.map (plateauTrivialLineAxis e), B.val i i) • (Ev t) Z (j₀ u) := by
  intro X t'
  let ζ : Module.Dual ℂ g := v • zeroMovingLineEvaluation (S.map (plateauTrivialLineAxis e))
  have hζ : ζ X = v * (Complex.I / 4) * ∑ i ∈ S.map (plateauTrivialLineAxis e), B.val i i := by
    change v * zeroMovingLineEvaluation _ ((originalNativeSymplecticMatrixCoordinates n).lie.symm
      (symplecticUpper B)) = _
    rw [zeroMovingLineEvaluation_native_upper, ← mul_assoc]
  rw [← hζ]
  refine (N).parameterEvaluation_action_sub_of_matched_compact_maps (P).preservesBracket Z
    (U := U) (χ₁ := χ t) (χ₂ := χ t') j₀ j₁ hmatch ζ ?_ ?_ ?_ X u
  · exact plateauTrivialLine_differential e d hd he S t v
  · intro D
    have hD : (P).inclusion D ∈ (P).k := by
      rw [← show (P).inclusion.range = (P).k from (P).range_eq_fixed]
      exact ⟨D, rfl⟩
    change v * zeroMovingLineEvaluation _ ((P).inclusion D) = 0
    rw [zeroMovingLineEvaluation_compact_zero _ ⟨_, hD⟩, mul_zero]
  · exact lemma47_original_parabolic_compact_tangent_span n w

end ClassicalFPP.SectionFour
