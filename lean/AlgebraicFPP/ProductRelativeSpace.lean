import SharedGK.Modules.Structure
import SharedGK.Modules.Basic
import ClassicalFPP.ProductRelativeQuotient
import ClassicalFPP.RelativePairCochainDescent

/-! The relative cochain space with external tensor coefficients. -/

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxRecDepth 3600
set_option maxHeartbeats 510000
set_option Elab.async false
attribute [local instance 2000] quotientPointBialgebra

/-- Compatibility of the infinitesimal compact action with the bracket. -/
def AdjointDifferential {E l : Type u} [CommRing E] [HopfAlgebra ℂ E]
    [LieRing l] [LieAlgebra ℂ l] (T : GKCoordinates E l) : Prop :=
  letI := T.adjoint
  ∀ (D : AlgebraicGroupLieAlgebra ℂ E) (x : l),
    coactComponent (tangentFunctional E D) x = ⁅T.inclusion D, x⁆

abbrev relativeWithDifferential
    {E W : Type u} [CommRing E] [HopfAlgebra ℂ E] [LieRing W] [LieAlgebra ℂ W]
    [FiniteDimensional ℂ W]
    (J : LieSubalgebra ℂ W) (R : GKCoordinates E W) [R.Presentation]
    (T : GKCoordinates E J) [T.Presentation]
    (hb : EnvelopingCoaction.PreservesBracket R.adjoint)
    (hi : (J.incl.toLinearMap.rTensor E).comp T.adjoint.coact =
      R.adjoint.coact.comp J.incl.toLinearMap)
    (hE : AlgebraicPointsSeparate E) (hc : J.incl.comp T.inclusion = R.inclusion)
    (hd : AdjointDifferential R) (Y : Representations.{u} R) (n : ℕ) :=
  relativePairCochains J R T hb hi hE hc hd Y n

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [FiniteDimensional ℂ g] [FiniteDimensional ℂ h]

  (J : LieSubalgebra ℂ (g × h))
  (P₁ : GKCoordinates (ℂ ⊗[ℝ] A) g) [P₁.Presentation]
  (P₂ : GKCoordinates (ℂ ⊗[ℝ] B) h) [P₂.Presentation]
  (Q : GKCoordinates (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) J) [Q.Presentation]

local notation "C" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "P" => productPairCoordinates P₁ P₂

set_option allowUnsafeReducibility true in
attribute [local irreducible] AdjointDifferential productPairCoordinates

/-- Realization of the relative cochain space on the ordinary tensor product. -/
abbrev relativeProductSpace
    (hb : EnvelopingCoaction.PreservesBracket (P).adjoint)
    (hi : (J.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (P).adjoint.coact.comp J.incl.toLinearMap)
    (hC : AlgebraicPointsSeparate C) (hc : J.incl.comp Q.inclusion = (P).inclusion)
    (hd : AdjointDifferential (E := C) (l := g × h) (P))
    (X : Representations.{u} P₁) (Y : Representations.{u} P₂) (n : ℕ) :=
  relativeWithDifferential (E := C) (W := g × h) J (P) Q hb hi hC hc (hd := @hd)
    (productPairTensor P₁ P₂ hC X Y) n

end ClassicalFPP.LieCochain
