import SharedGK.Modules.Basic
import SharedGK.DerivedFunctors.RightDerived
import SharedGK.CompactFunctors.Compact

/-! Normalized cohomological induction for algebraic Harish–Chandra pairs. -/

noncomputable section

open Langlands.HarishChandra
open CategoryTheory

namespace Langlands.RealCoveringGroups.HarishChandraPair

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {U V W : LieSubalgebra ℂ g} {h : J.Stable U} {l : J.Stable V} {w : J.Stable W}

namespace CompactMap

variable (r : J.CompactMap H)

/-- Lie induction from the opposite algebra followed by the left derived
Bernstein functor. -/
def leftCohomologicalInduction {p : h.Projection l} {q : w.Projection l}
    (o : Opposed p q) (n : ℕ) : GK.{0} l.pair ⥤ GK.{0} H :=
  o.normalizedInduction ⋙ r.leftBernstein n

end CompactMap
end Langlands.RealCoveringGroups.HarishChandraPair
