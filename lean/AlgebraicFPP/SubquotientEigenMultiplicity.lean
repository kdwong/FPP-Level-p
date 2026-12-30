import AlgebraicFPP.CompactEigenLift
import SharedGK.Subquotients.Subobjects

/-! Multiplicity of a compact eigencharacter in a subquotient. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}

/-- Multiplicity at most one for a compact character is inherited
by every subquotient, even for modules of infinite length. -/
theorem IsSubquotient.eigen_proportional {Y : Representations.{0} P}
    (hs : Representations.IsSubquotient Y Z) (hred : IsLinearlyReductive.{0} A)
    (χ : g → ℂ) (h : ∀ v w, v ≠ 0 → Z.CompactEigen χ v →
      Z.CompactEigen χ w → ∃ a : ℂ, w = a • v)
    (v w : Y.V) (hv : v ≠ 0) (h₁ : Y.CompactEigen χ v) (h₂ : Y.CompactEigen χ w) :
    ∃ a : ℂ, w = a • v := by
  obtain ⟨U,i,q,hi,hq⟩ := hs
  obtain ⟨v',hv',he⟩ := h₁.lift hred q hq
  obtain ⟨w',hw',hf⟩ := h₂.lift hred q hq
  have hn : linearMap i v' ≠ 0 := by
    intro e
    apply hv
    rw [← hv',hi (e.trans (map_zero _).symm),map_zero]
  obtain ⟨a,ha⟩ := h _ _ hn (he.map i) (hf.map i)
  have e : w' = a • v' := hi (ha.trans (map_smul _ _ _).symm)
  exact ⟨a,by rw [← hw',e,map_smul,hv']⟩

end Representations

end ClassicalFPP
