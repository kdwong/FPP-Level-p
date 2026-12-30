import ClassicalFPP.SectionEightComponentDual
import ClassicalFPP.UnitaryRowCost
import ClassicalFPP.BottomLayerGradingScalar
import ClassicalFPP.ConnectedPairCentralCharacter
import ClassicalFPP.OppositeInducedPrimitive

/-! The sum of the compact unitary weights is fixed by the central grading. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a


namespace StarCoordinates

include hg ha in
theorem component_at_grading (w : UnitaryWeight p₀ q₀) :
    C.componentDual S a w V.compactGrading = (w.rowTotal : ℂ) * a := by
  simp only [hg,componentDual,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    C.diagonalElement_apply,contentLevelIndex_level,contentNegativeLevelIndex_level,
    Complex.ofReal_neg,smul_eq_mul,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add,
    ← Finset.sum_mul,UnitaryWeight.rowTotal,Complex.ofReal_add,Complex.ofReal_sum,add_mul]

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

include hg ha in
/-- The grading is central in the Levi. Its eigenvalue determines the
sum of the two rows when the complementary compact type is fixed. -/
theorem component_total_eq (Z : Representations.{0} Q.leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType F) (ξ : Module.Dual ℂ D.h)
    (hτ : V.IsLeviHighestWeight τ ξ) (ho : τ.Occurs Z.coaction)
    (v w : UnitaryWeight p₀ q₀)
    (hσ : V.IsLeviHighestWeight σ (ξ + (C.componentDual S a w - C.componentDual S a v)))
    (ho' : σ.Occurs Z.coaction) : w.rowTotal = v.rowTotal := by
  obtain ⟨ψ,hψ⟩ := V.exists_infinitesimalCharacter_of_leviIrreducible Z hZ
  obtain ⟨s,hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action ψ hψ
  have he := (V.grading_scalar_eq_of_leviHighestWeight Z τ ξ hτ ho s hs).symm.trans
    (V.grading_scalar_eq_of_leviHighestWeight Z σ _ hσ ho' s hs)
  rw [LinearMap.add_apply,LinearMap.sub_apply,C.component_at_grading V S hg a ha,
    C.component_at_grading V S hg a ha] at he
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
  exact sub_eq_zero.mp (add_left_cancel ((add_zero _).trans he)).symm

end StarCoordinates

end ClassicalFPP.SectionEight
