import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectedDeformation
import AlgebraicFPP.PrincipalDescent

/-! Passage from the two ordinary correspondences to the orthogonal assertion
of the main theorem, including the compact central quotient. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2200
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix


open ABPTV ABPTV.InvariantDifferentials SectionSeven ClassicalLinearRealGroup

open CompactFactor SectionFour

open WithConv


theorem IntegralInductionTheorems.projection (h : IntegralInductionTheorems) :
    IntegralProjectionTheorem := by
  intro a b ε δ _ _ ord hd _ _ _ A _ _ _ P K _ hr hc hp hθ D hD hpos hn R
  letI := ambientPresentation P K.linearlyReductive
  intro _ hz B _ _ Q _ C X μ H Λ hX _ hlow hχ _ _ s α β hα hβ hμ hdom
  exact integral_projection_from_ordinary P hθ D Q C hD (ord.trans hd) hd hpos hX hlow s
    K hp R hn hz Λ hχ hα hβ hμ hdom h

theorem orthogonal_descent_of_correspondences (h : IntegralInductionTheorems)
    (p : PlaneInductionTheorems) (laws : SplitOrdinaryCorrespondence)
    (ints : FinePrincipalIntegrals) : OrthogonalImagesByDescent :=
  orthogonal_descent_of_integral p laws ints h.projection

#print axioms IntegralInductionTheorems.projection
#print axioms orthogonal_descent_of_correspondences
end ClassicalFPP.SectionSix
