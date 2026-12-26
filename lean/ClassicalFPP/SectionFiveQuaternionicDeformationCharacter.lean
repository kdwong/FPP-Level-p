import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionFiveQuaternionicOrdinaryParameters

/-! The actual inducing character along the ray of Proposition 5.3. -/

noncomputable section
open LieAlgebra ClassicalFPP.SectionFour
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable {s m : ℕ} {lam : Fin s → ℕ}
  (D : QuaternionicDeformationParameters s m lam)
local notation "d" => quaternionicResidualRegularParameters s
local notation "Q" => quaternionicResidualOrdinaryParabolicPair s m d
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "π" => quaternionicResidualOrdinaryLeviProjection s m d

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

namespace QuaternionicDeformationParameters

/-- The moving direction is the original inducing character with exponent
one on precisely the prescribed moving lines. -/
def movingCharacter : PairCharacter Q :=
  quaternionicResidualOrdinaryParameters s m (fun i ↦ if i ∈ D.moving then 1 else 0)

theorem movingCharacter_value :
    D.movingCharacter.value = 1 := rfl

/-- Its differential is the sum of the actual defining traces on the moving
quaternionic lines, pulled back by the original Levi projection. -/
theorem movingCharacter_differential (X : q) :
    D.movingCharacter.differential X =
      ∑ i ∈ D.moving, quaternionicResidualRegularFibreTrace s m i ((π) X) := by
  classical
  change (quaternionicResidualOrdinaryParameters s m (fun i ↦ if i ∈ D.moving then 1 else 0)).differential X = _
  refine (quaternionicResidualOrdinaryParameters_differential s m
    (fun i ↦ if i ∈ D.moving then 1 else 0) X).trans ?_
  simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- The full original inducing differential varies affinely with exactly
the moving character. No condition on the displacement is needed. -/
theorem parametersAt_differential
    (v : ℝ) (X : q) :
    (quaternionicResidualOrdinaryParameters s m (D.exponentsAt v)).differential X =
      (quaternionicResidualOrdinaryParameters s m D.exponents).differential X +
        (v : ℂ) * D.movingCharacter.differential X := by
  classical
  simp only [quaternionicResidualOrdinaryParameters_differential,
    movingCharacter, QuaternionicDeformationParameters.exponentsAt,
    Complex.ofReal_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ D.moving <;> simp [hi] <;> ring

/-- The moving direction vanishes on the entire original compact tangent. -/
theorem movingCharacter_compact_zero
    (T : AlgebraicGroupLieAlgebra ℂ B) :
    D.movingCharacter.differential ((Q).inclusion T) = 0 := by
  have h := D.movingCharacter.tangent T
  rw [D.movingCharacter_value] at h
  change _ = Coalgebra.counit (R := ℂ) (T.val 1) at h
  simpa only [T.val.map_one_eq_zero, map_zero] using h

end QuaternionicDeformationParameters

end ClassicalFPP.SectionFive
