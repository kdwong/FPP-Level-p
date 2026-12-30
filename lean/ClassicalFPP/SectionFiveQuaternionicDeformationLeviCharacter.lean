import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCoefficientCoordinates
import ClassicalFPP.SectionFiveQuaternionicMovingBlockTrace

/-! The literal normalized quaternionic Levi character along the prescribed deformation. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionFour
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 75000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable {s m : ℕ} {lam : Fin s → ℕ}
local notation "d" => quaternionicResidualRegularParameters s
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "ψ" x => quaternionicResidualOrdinaryLeviParameters s m lam x

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem twist_action_difference {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : V) (c e : ℂ) (z : V) : (a + c • z) - (a + e • z) = (c - e) • z := by
  rw [sub_smul]
  abel

namespace QuaternionicDeformationParameters

variable (D : QuaternionicDeformationParameters s m lam)

/-- The degree compensation cancels in the difference of the literal
normalized Levi characters. The result is the actual extended moving trace. -/
theorem leviParametersAt_differential (v : ℝ) (Y : L) :
    (ψ (D.exponentsAt v)).differential Y - (ψ D.exponents).differential Y =
      (v : ℂ) * quaternionicMovingBlockTrace m D.moving Y.val := by
  classical
  let t : Fin s → ℂ := fun i ↦ (quaternionicResidualOrdinaryPositiveLineMatrix s m i Y).trace
  have h₁ := quaternionicResidualOrdinaryLeviParameters_differential s m lam (D.exponentsAt v) Y
  have h₀ := quaternionicResidualOrdinaryLeviParameters_differential s m lam D.exponents Y
  calc
    _ = (∑ i, (((D.exponentsAt v i : ℂ) - (lam i : ℂ) / 2) * t i)) -
        ∑ i, (((D.exponents i : ℂ) - (lam i : ℂ) / 2) * t i) := congrArg₂ (fun a b : ℂ ↦ a - b) h₁ h₀
    _ = ∑ i : Fin s, (v : ℂ) * (if i ∈ D.moving then t i else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ D.moving <;>
        simp [exponentsAt, hi, Complex.ofReal_add] <;> ring
    _ = (v : ℂ) * ∑ i ∈ D.moving, t i := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [← Finset.sum_filter]
      congr 1
      ext i
      simp
    _ = _ := by
      apply congrArg (fun z : ℂ ↦ (v : ℂ) * z)
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        (quaternionicMovingBlockTrace_original m D.moving Y).symm
      exact ((quaternionicResidualRegularFibreTrace_matrix s m i Y).trans
        (congrArg Matrix.trace (quaternionicResidualRegularFibreLieHom_canonical s m i Y))).symm

/-- The full original finite inducing coefficient has exactly this
affine variation on every Levi element and every inducing vector. -/
theorem normalizedCoefficient_action_sub (v : ℝ) (Y : L) (z : (Z).V) :
    (show (Z).V from
      (quaternionicResidualOrdinaryNormalizedCoefficient s m lam (D.exponentsAt v)).action Y z) -
      (show (Z).V from
        (quaternionicResidualOrdinaryNormalizedCoefficient s m lam D.exponents).action Y z) =
      ((v : ℂ) * quaternionicMovingBlockTrace m D.moving Y.val) • z := by
  have h₁ := pairCharacterTwist_action (ψ (D.exponentsAt v)) Z Y z
  have h₀ := pairCharacterTwist_action (ψ D.exponents) Z Y z
  calc
    _ = ((Z).action Y z + (ψ (D.exponentsAt v)).differential Y • z) -
        ((Z).action Y z + (ψ D.exponents).differential Y • z) :=
      congrArg₂ (fun a b : (Z).V ↦ a - b) h₁ h₀
    _ = ((ψ (D.exponentsAt v)).differential Y - (ψ D.exponents).differential Y) • z :=
      twist_action_difference ((Z).action Y z) _ _ z
    _ = _ := congrArg (fun c : ℂ ↦ c • z) (D.leviParametersAt_differential v Y)

end QuaternionicDeformationParameters
end ClassicalFPP.SectionFive
