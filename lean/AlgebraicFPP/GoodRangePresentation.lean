import SharedGK.Modules.Basic
import SharedGK.Subquotients.SubquotientCriterion
import AlgebraicFPP.InductionPresentation
import ClassicalFPP.SectionThreeGoodRangeRealization

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Langlands.HarishChandra
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B)

/-- Irreducibility in the good range is independent of the identification
of the coordinate algebra of the compact Levi. The ambient module and
the infinitesimal character of the inducing module remain fixed. -/
theorem goodRange_of_presentation (S : Q.ambientPair.Presentation)
    (h : letI := S
         SectionThree.GoodRangeInductionIrreducibilityStatement Q)
    [T : Q.ambientPair.Presentation] :
    SectionThree.GoodRangeInductionIrreducibilityStatement Q := by
  intro Z ξ hz hi hc hp
  let X := Q.rightCohomologicalInduction Q.degree Z
  have ha : Q.IsCohomologicallyInduced Q.degree Z X :=
    (Q.isCohomologicallyInduced_iff_nonempty_iso_right _ _ _).mpr ⟨Iso.refl _⟩
  have hx := Q.change_inducing_presentation S (T := T) hz hi hc ha
  letI := S
  obtain ⟨Y,hy,hyi,hyc,hxy⟩ := hx
  obtain ⟨e⟩ := (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Y X).mp hxy
  have hs := h Y ξ hy hyi hyc hp
  exact (Representations.simple_iff X).mpr ((GK.simple_iff X).mp
    ((Simple.iff_of_iso e).mpr ((GK.simple_iff _).mpr ((Representations.simple_iff _).mp hs))))

end ClassicalFPP.ABPTV
