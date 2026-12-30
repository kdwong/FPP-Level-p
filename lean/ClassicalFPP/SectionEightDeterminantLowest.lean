import ClassicalFPP.SectionEightDeterminantCost
import ClassicalFPP.SectionEightDeterminantParity

/-! The determinant line is a lowest compact type. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
open ABPTV RationalComodule Langlands.HarishChandra CategoryTheory
variable [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}
  {μ : CompactType A} {t : ℤ}
local notation "Y" => inCoordinates R X

/-- For a simple Harish-Chandra module of either group, occurrence
of the character with exponent $0$ or $±1/2$ implies minimality for
the compact norm. -/
theorem determinant_lowest [Nonempty (Fin n)] (hD : D.HasKillingNorm)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (ht : -1 ≤ t ∧ t ≤ 1) (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t))) :
    D.IsLowest (Y).coaction μ := by
  refine ⟨ho,_,hw,?_⟩
  intro τ ν hτ hν
  obtain ⟨m,hm,hp,rfl⟩ := C.determinant_parity hD hK hX ho hw hτ hν
  exact C.determinant_cost hD (Classical.arbitrary (Fin n)) ht hm hp

end StarCoordinates

end ClassicalFPP.SectionEight
