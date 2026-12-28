import ClassicalFPP.HermitianFormRestriction
import ClassicalFPP.PairRestrictedDualRestriction

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (γP : PairConjugation P) (γQ : PairConjugation Q)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
  {X : Representations.{u} P}

include hCoord in
/-- The original Hermitian form remains invariant under compact restriction
when the two prescribed coordinate conjugations agree. -/
theorem compactInvariant_restrictCompact (H : X.InvariantHermitianForm γP)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : X.V) :
    H.toForm
      (atPoint (γQ.coordinate.point p).ofConv (restrictCompact r X).coaction v)
      (atPoint p.ofConv (restrictCompact r X).coaction w) = H.toForm v w := by
  have hp : (γP.coordinate.point (toConv (p.ofConv.comp r.coordinate.toAlgHom))).ofConv =
      (γQ.coordinate.point p).ofConv.comp r.coordinate.toAlgHom := by
    ext c
    change conj (p.ofConv (r.coordinate (γP.coordinate.equiv c))) =
      conj (p.ofConv (γQ.coordinate.equiv (r.coordinate c)))
    rw [hCoord]
  rw [restrictCompact_atPoint, restrictCompact_atPoint, ← hp]
  exact H.compactInvariant (toConv (p.ofConv.comp r.coordinate.toAlgHom)) v w

end ClassicalFPP.Representations.InvariantHermitianForm
