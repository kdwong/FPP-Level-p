import ClassicalFPP.SectionFiveQuaternionicCutoffCentralizer
import ClassicalFPP.ZeroOneCoordinatePartition
import ClassicalFPP.SectionFiveQuaternionicResidualProperParabolic
import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType

/-! Reducedness and connectedness of the actual residual compact centralizer. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)

/-- Every original quaternionic zero-one Cartan grading has an integral
compact centralizer coordinate algebra. -/
theorem quaternionicZeroOneCentralizerCoordinate_isDomain
    (a : Fin p ⊕ Fin q → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    IsDomain (quaternionicLieCentralizerCoordinateAlgebra p q
      (quaternionicFullCartanParameter ε hε a).val) := by
  obtain ⟨p₀, p₁, e, he⟩ := exists_zeroOneCoordinatePartition
    (fun i : Fin p ↦ a (.inl i)) (fun i ↦ ha (.inl i))
  obtain ⟨q₀, q₁, d, hd⟩ := exists_zeroOneCoordinatePartition
    (fun i : Fin q ↦ a (.inr i)) (fun i ↦ ha (.inr i))
  have hc : quaternionicCutoffPartitionCoordinates e d = a := by
    funext i
    cases i with
    | inl i => exact congrFun he i
    | inr i => exact congrFun hd i
  have h := quaternionicCutoffCentralizerCoordinate_isDomain e d
  change IsDomain (quaternionicLieCentralizerCoordinateAlgebra p q
    (quaternionicFullCartanParameter ε hε (quaternionicCutoffPartitionCoordinates e d)).val) at h
  rw [hc] at h
  exact h

/-- Integrality of the actual cutoff centralizer of Proposition 5.2,
with no assumed quotient geometry. -/
theorem quaternionicResidualCompactLeviCoordinate_isDomain (α : Weight p) (β : Weight q) :
    IsDomain (quaternionicResidualCompactLeviCoordinateAlgebra α β) :=
  quaternionicZeroOneCentralizerCoordinate_isDomain
    (quaternionicResidualRealGradingCoordinates α β) (fun i ↦ by
      unfold quaternionicResidualRealGradingCoordinates
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl)

theorem quaternionicResidualCompactLeviCoordinate_connected (α : Weight p) (β : Weight q)
    (x : quaternionicResidualCompactLeviCoordinateAlgebra α β) (hx : x * x = x) :
    x = 0 ∨ x = 1 := by
  letI := quaternionicResidualCompactLeviCoordinate_isDomain α β
  have hz : x * (x - 1) = 0 := by rw [mul_sub, hx, mul_one, sub_self]
  exact (mul_eq_zero.mp hz).imp_right (fun h ↦ sub_eq_zero.mp h)

theorem quaternionicResidualCompactLeviCoordinate_points (α : Weight p) (β : Weight q) :
    AlgebraicPointsSeparate (quaternionicResidualCompactLeviCoordinateAlgebra α β) := by
  letI := quaternionicResidualCompactLeviCoordinate_isDomain α β
  letI : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) :=
    quaternionicCompactProductCoordinate_finiteType
  let r := quaternionicLieCentralizerRestriction p q
    (quaternionicFullCartanParameter ε hε (quaternionicResidualRealGradingCoordinates α β)).val
  letI : Algebra.FiniteType ℂ (quaternionicResidualCompactLeviCoordinateAlgebra α β) :=
    Algebra.FiniteType.of_surjective r.hom.toAlgHom
      (quaternionicLieCentralizerRestriction_surjective p q _)
  exact algebraicPointsSeparate_of_reduced_finiteType _

end ClassicalFPP.SectionFive
