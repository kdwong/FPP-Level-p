import SharedGK.Modules.Basic
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.ScalarCircleIsotypic
import ClassicalFPP.SectionNineProjection

/-! Lowest compact types at a fixed scalar character. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
namespace ABPTV.ScalarCircle

variable {A g J l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (R : P.pairCoordinates.Presentation)
  [Group J] [LieRing l] [LieAlgebra ℂ l] {Q : HarishChandraPair J l}
  (D : CompactWeightData P) (q : R.K × ℂˣ →* J) (a : ℕ)
  (X : HC.{0} R.pair) (Y : HC.{0} Q)

/-- In a fixed scalar degree the squared norm in the scalar direction
contributes the same real number c to every compact highest weight. -/
def Lowest (c : ℝ) (δ : CompactType A) (π : Representation ℂ J (Fin δ.dim → ℂ)) : Prop :=
  Above q a (R.action δ.action) π ∧ Y.obj.toJointRepresentation.ContainsType π ∧
  ∃ μ, D.IsHighestWeight δ μ ∧
    ∀ (τ : CompactType A) (σ : Representation ℂ J (Fin τ.dim → ℂ)) ν,
      Above q a (R.action τ.action) σ → Y.obj.toJointRepresentation.ContainsType σ →
      D.IsHighestWeight τ ν → D.cost μ + c ≤ D.cost ν + c

variable {R D q a X Y} {e : X.obj.V ≃ₗ[ℂ] Y.obj.V}

/-- Every occurring compact type extends to the quotient at the same
scalar degree as the ambient representation. -/
theorem above_of_occurs (h : Extends q a X.obj.compactAction Y.obj.compactAction e)
    (hq : Function.Surjective q) {δ : CompactType A}
    (hδ : X.obj.toJointRepresentation.ContainsType (R.action δ.action)) :
    ∃ π : Representation ℂ J (Fin δ.dim → ℂ), Above q a (R.action δ.action) π := by
  haveI := SectionNine.compact_irreducible R δ
  obtain ⟨f,hf⟩ := hδ
  exact h.exists_type hq f hf

theorem lowest_iff (h : Extends q a X.obj.compactAction Y.obj.compactAction e)
    (hq : Function.Surjective q) {δ : CompactType A}
    {π : Representation ℂ J (Fin δ.dim → ℂ)} (hπ : Above q a (R.action δ.action) π)
    (c : ℝ) :
    Lowest R D q a Y c δ π ↔ D.IsLowestJoint R X.obj.toJointRepresentation δ := by
  constructor
  · rintro ⟨_,ho,μ,hμ,hmin⟩
    refine ⟨(h.occurs hq hπ).mp ho,μ,hμ,?_⟩
    intro τ ν hτ hν
    obtain ⟨σ,hσ⟩ := above_of_occurs (R := R) (X := X) (Y := Y) h hq hτ
    exact le_of_add_le_add_right (hmin τ σ ν hσ ((h.occurs hq hσ).mpr hτ) hν)
  · rintro ⟨ho,μ,hμ,hmin⟩
    refine ⟨hπ,(h.occurs hq hπ).mpr ho,μ,hμ,?_⟩
    intro τ σ ν hσ hτ hν
    exact add_le_add_left (hmin τ ν ((h.occurs hq hσ).mp hτ) hν) c

end ABPTV.ScalarCircle
end ClassicalFPP
