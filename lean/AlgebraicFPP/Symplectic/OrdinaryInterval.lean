import AlgebraicFPP.Symplectic.InducedVariation
import AlgebraicFPP.Symplectic.IntervalEvaluation
import AlgebraicFPP.HCObject

/-! The interval test in normalized ordinary induction, with a fixed
Harish–Chandra module on the inducing Levi. -/

noncomputable section
open Langlands.HarishChandra ClassicalFPP.OrdinaryInduction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The compact restriction and long intertwiner in the interval
series. Evaluation and its dependence on the parameter are furnished
by algebraic compact reciprocity. -/
structure OrdinaryInterval (a b : Fin d.length) (r : Bool)
    (S : Finset (d.Pairs a)) (i : d.Pairs a) (Q : LocalForm) where
  A : Type
  [ringA : CommRing A]
  [hopfA : HopfAlgebra ℂ A]
  B : Type
  [ringB : CommRing B]
  [hopfB : HopfAlgebra ℂ B]
  g : Type
  [ringG : LieRing g]
  [lieG : LieAlgebra ℂ g]
  l : Type
  [ringL : LieRing l]
  [lieL : LieAlgebra ℂ l]
  ambient : GKCoordinates A g
  [presG : ambient.Presentation]
  levi : GKCoordinates B l
  [presL : levi.Presentation]
  normalized : NormalizedData ambient levi
  bracket : EnvelopingCoaction.PreservesBracket ambient.adjoint
  inducing : HC.{0} presL.pair
  characters : ParallelCharacters normalized
  series : d.IntervalRepresentation a b r S i Q
    (characters.variation bracket (ABPTV.inCoordinates presL inducing))

namespace OrdinaryInterval
attribute [local instance] ringA hopfA ringB hopfB ringG lieG ringL lieL presG presL

theorem picture {d : UnitaryBlockDatum p q} {a b : Fin d.length} {r : Bool}
    {S : Finset (d.Pairs a)} {i : d.Pairs a} {Q : LocalForm}
    (J : d.OrdinaryInterval a b r S i Q) :
    Nonempty (d.IntervalPicture a b r S i Q) :=
  J.series.picture

end OrdinaryInterval
end ClassicalFPP.UnitaryBlockDatum
