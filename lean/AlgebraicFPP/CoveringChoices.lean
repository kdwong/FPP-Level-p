import AlgebraicFPP.FirstLevelChoices
import AlgebraicFPP.Lemma101

/-! Descent with independent choices of positive Cartans. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV.Inflation
open SectionTen RationalComodule
set_option maxHeartbeats 1300000

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))

variable (c : CentralQuotient (p.compact ha hb P))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Compact Cartan data depend on the Lie algebra. The noncompact
subspace is stable downstairs because the coordinate map is injective. -/
def downWeights (E : CompactWeightData (p.upstairs P)) : CompactWeightData P where
  h := E.h
  isCartan := E.isCartan
  positiveElement := E.positiveElement
  regular := E.regular
  coroot := E.coroot
  coroot_normalized := E.coroot_normalized
  coroot_bracket := E.coroot_bracket
  weightForm := E.weightForm
  symmetric := E.symmetric
  positive := E.positive
  reflection_invariant := E.reflection_invariant
  noncompact := by
    let _ := P.adjoint
    let _ := corestrictRationalComodule p.pullℂ.toCoalgHom P.adjoint
    exact (corestrictSubcomoduleOrderIso p.pullℂ.toCoalgHom p.injectiveℂ
      P.adjoint).symm E.noncompact
  noncompact_carrier := E.noncompact_carrier

theorem weights_downWeights (E : CompactWeightData (p.upstairs P)) :
    p.weights (p.downWeights E) = E := by
  rfl

theorem downWeights_weights (D : CompactWeightData P) :
    p.downWeights (p.weights D) = D := by
  rfl

theorem downWeights_killing (E : CompactWeightData (p.upstairs P)) :
    (p.downWeights E).HasKillingNorm ↔ E.HasKillingNorm := Iff.rfl

include c in
/-- The covering group may use its preferred Cartans. Only the adjoint
action of the compact group downstairs is needed for conjugacy. -/
theorem firstLevelAssertion_of_cover {E : CompactWeightData (p.upstairs P)}
    {J : PositiveCartan (ℂ ⊗[ℝ] g)} (hE : E.HasKillingNorm)
    (hu : FirstLevelAssertion hb E J) (hP : P.CompactOrbits)
    (D : CompactWeightData P) (hD : D.HasKillingNorm) (C : PositiveCartan (ℂ ⊗[ℝ] g)) :
    FirstLevelAssertion ha D C := by
  have he : FirstLevelAssertion ha (p.downWeights E) J := by
    apply p.firstLevelAssertion ha hb c
    rw [p.weights_downWeights]
    exact hu
  exact he.changeCartans hP ((p.downWeights_killing E).mpr hE) hD C

end ClassicalFPP.ABPTV.Inflation
