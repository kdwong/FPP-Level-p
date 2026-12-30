import ClassicalFPP.SectionSixSplitRho
import ClassicalFPP.SectionSixUnitarySplitTorus
import ClassicalFPP.SectionFourPairDeterminantCharacter

/-! Split directions are unchanged by the actual determinant character and normalization. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical BigOperators TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem matrixTheta_trace_zero {J : Type*} [Fintype J] [DecidableEq J]
    (c : J → Bool) (M : Matrix J J ℂ) (hM : matrixTheta c M = -M) : M.trace = 0 := by
  have h := (matrixTheta_eq_neg_iff c M).mp hM
  exact Finset.sum_eq_zero (fun i _ ↦ h i i rfl)

universe u

section Determinant
variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (E : Representations.{u} P) [FiniteDimensional ℂ E.V]
  {J : Type u} [Fintype J] [DecidableEq J] (b : Basis J ℂ E.V)

/-- The differential of the constructed determinant power on an actual split matrix. -/
theorem pair_determinant_split_differential (s : (Matrix J J ℂ)ˣ)
    (r : J → J) (hr : Function.Involutive r) (t : J → ℝ)
    (ht : ∀ i, t (r i) = -t i) (n : ℕ) (x : g)
    (hx : LinearMap.toMatrix b b (E.action x) = splitCartanMatrix s t) :
    (pairDeterminantCharacter E n).differential x = 0 := by
  change (n : ℂ) * LinearMap.trace ℂ E.V (E.action x) = 0
  rw [LinearMap.trace_eq_matrix_trace ℂ b, hx, splitCartanMatrix_trace_zero s r hr t ht, mul_zero]

theorem pair_determinant_noncompact_differential (c : J → Bool) (n : ℕ) (x : g)
    (hx : matrixTheta c (LinearMap.toMatrix b b (E.action x)) =
      -(LinearMap.toMatrix b b (E.action x))) :
    (pairDeterminantCharacter E n).differential x = 0 := by
  change (n : ℂ) * LinearMap.trace ℂ E.V (E.action x) = 0
  rw [LinearMap.trace_eq_matrix_trace ℂ b, matrixTheta_trace_zero c _ hx, mul_zero]

/-- Equality of the actual infinitesimal operators, hence of their split eigenvalues. -/
theorem pair_determinant_split_action_unchanged (s : (Matrix J J ℂ)ˣ)
    (r : J → J) (hr : Function.Involutive r) (t : J → ℝ)
    (ht : ∀ i, t (r i) = -t i) (n : ℕ) (x : g)
    (hx : LinearMap.toMatrix b b (E.action x) = splitCartanMatrix s t)
    (W : Representations.{u} P) (v : W.V) :
    (pairCharacterTwist (pairDeterminantCharacter E n) W).action x v =
      W.action x v := by
  rw [pairCharacterTwist_action,
    pair_determinant_split_differential E b s r hr t ht n x hx, zero_smul, add_zero]

end Determinant

section Original
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (E : Representations.{u} Q.leviPair) [FiniteDimensional ℂ E.V]
  {J : Type u} [Fintype J] [DecidableEq J] (b : Basis J ℂ E.V)

/-- The original nilradical normalization and the actual determinant differential
both vanish on the same split Cartan element. -/
theorem original_split_normalization_twist_unchanged (s : (Matrix J J ℂ)ˣ)
    (r : J → J) (hr : Function.Involutive r) (t : J → ℝ)
    (ht : ∀ i, t (r i) = -t i) (n : ℕ) (lam : Module.Dual ℂ Q.C.h) (Y : Q.C.h)
    (hY : complexificationLieEquiv P.theta (Y : ℂ ⊗[ℝ] g₀) = -(Y : ℂ ⊗[ℝ] g₀))
    (hmat : LinearMap.toMatrix b b
      (E.action (LieSubalgebra.inclusion Q.cartan_le_levi Y)) = splitCartanMatrix s t) :
    ((lam - Q.rhoU) + (pairDeterminantCharacter E n).differential.toLinearMap.comp
      (LieSubalgebra.inclusion Q.cartan_le_levi).toLinearMap) Y = lam Y := by
  change lam Y - Q.rhoU Y + (pairDeterminantCharacter E n).differential
    (LieSubalgebra.inclusion Q.cartan_le_levi Y) = lam Y
  rw [parabolic_rhoU_zero_on_split_cartan Q Y hY,
    pair_determinant_split_differential E b s r hr t ht n _ hmat, sub_zero, add_zero]

end Original
end ClassicalFPP.SectionSix
