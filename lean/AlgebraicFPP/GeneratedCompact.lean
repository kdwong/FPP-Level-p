import AlgebraicFPP.CompactSubgroupRealization
import AlgebraicFPP.GeneratedRealSubgroup
import ClassicalFPP.SectionFiveResidualTransfer

/-! Real compact data of each generated factor. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open ABPTV

variable (K : CompactRealization A)
  (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

/-- The compact group of the complexified real closure. -/
def compact : CompactRealization (coordinate U) :=
  (K.real_closure (generated U)).some

theorem finite_type [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] :
    Algebra.FiniteType ℂ (ℂ ⊗[ℝ] coordinate U) :=
  Algebra.FiniteType.of_surjective (restrict U).toAlgHom (restrict_surjective U)

include K in
theorem real_family {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] (γ : PairConjugation P)
    (h : γ.coordinate = CoordinateConjugation.complexification A) :
    SectionFive.CompactRealization γ := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  refine .mk K.complexPoints K.separating K.regular fun k ↦ ?_
  rw [h]
  exact complexificationConjugation_fixed_realPoint (K.point k).ofConv

end ClassicalFPP.CompactFactor
