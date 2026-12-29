import SharedGK.Modules.Basic
import SharedGK.CompactFunctors.BernsteinEvaluation

/-! # The balanced tensor product on the given coordinate algebras -/

noncomputable section
open CategoryTheory Langlands.HarishChandra ClassicalFPP ClassicalFPP.ABPTV

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)

local notation "D" => GK.blocks H
local notation "S" => GK.blocks J
attribute [local instance] ambientIndices subgroupIndices

private theorem restriction_eq {A B : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] {P : GKCoordinates A g} {Q : GKCoordinates B g}
    (s t : GKCoordinates.CompactRestriction P Q)
    (hc : s.coordinate = t.coordinate) (ht : s.tangent = t.tangent) : s = t := by
  cases s
  cases t
  cases hc
  cases ht
  rfl

/-- The chosen adjoint coactions are uniquely determined by the given actions.
Consequently their Bernstein functors agree with the balanced tensor product. -/
def bernsteinPresentation
    {P : GKCoordinates H.group.Coord g} {Q : GKCoordinates J.group.Coord g}
    (hi : P.inclusion = H.embedding) (ha : action H.group P.adjoint = H.adjoint)
    (hj : Q.inclusion = J.embedding) (hb : action J.group Q.adjoint = J.adjoint)
    (s : GKCoordinates.CompactRestriction P Q)
    (hc : s.coordinate = r.restriction.coordinate) (ht : s.tangent = r.restriction.tangent) :
    letI := present H P hi ha
    letI := present J Q hj hb
    PairHecke.bernsteinFunctor (D).summand (D).internal (D).finite
      (S).summand (S).internal (S).finite s (present H P hi ha).preservesBracket
        (present J Q hj hb).preservesBracket ≅ r.bernstein := by
  have hp := same_standard H P hi ha
  have hq := same_standard J Q hj hb
  subst P Q
  have h := restriction_eq s r.restriction hc ht
  subst s
  exact r.bernsteinEvaluation

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
