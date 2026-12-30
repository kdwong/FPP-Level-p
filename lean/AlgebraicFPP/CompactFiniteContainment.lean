import AlgebraicFPP.CompactSpanHC

/-! Finite families of vectors in a rational compact representation. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

/-- A finite set is contained in a finite-dimensional compact subrepresentation. -/
theorem finite_compact_containment (X : GK.{0} P) (s : Set X.V) (hs : s.Finite) :
    ∃ W : Subrepresentation X.compactAction, W.toSubmodule.FG ∧ s ⊆ W.toSubmodule := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥,Submodule.fg_bot,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨U,hu,hu'⟩ := X.isGK.1.1 a
    obtain ⟨V,hv,hs⟩ := ih
    refine ⟨U ⊔ V,(Module.Finite.iff_fg.mp hu').sup hv,?_⟩
    rintro x (rfl|hx)
    · exact (show U.toSubmodule ≤ U.toSubmodule ⊔ V.toSubmodule from le_sup_left) hu
    · exact (show V.toSubmodule ≤ U.toSubmodule ⊔ V.toSubmodule from le_sup_right) (hs hx)

end ClassicalFPP.ABPTV
