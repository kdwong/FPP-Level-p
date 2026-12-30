import AlgebraicFPP.AngularOperatorGraph
import AlgebraicFPP.AngularCoefficient

/-! Transport of a parabolic action under an identification of the compact spaces. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐ[ℂ] B) (d : TauCeti.Comodule ℂ B W)

open Module

variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
    {W' : Type} [AddCommGroup W'] [Module ℂ W']
    (r' : A →ₐ[ℂ] B') (d' : TauCeti.Comodule ℂ B' W')
    (e : W ≃ₗ[ℂ] W')

/-- Pull an action graph back by conjugating its operator coordinate. -/
def pullGraph (S : Set (g × End ℂ W')) : Set (g × End ℂ W) :=
  (fun y : g × End ℂ W' ↦
    (y.1, e.symm.toLinearMap.comp (y.2.comp e.toLinearMap))) '' S

theorem operators_pullGraph (S : Set (g × End ℂ W')) (X : Representations.{0} P)
    (f : X.V →ₗ[ℂ] W) :
    Operators P W (pullGraph e S) X f ↔ Operators P W' S X (e.toLinearMap.comp f) := by
  constructor
  · intro h y hy v
    have h' : f (X.action y.1 v) = e.symm (y.2 (e (f v))) := h _ ⟨y,hy,rfl⟩ v
    exact (congrArg e h').trans (e.apply_symm_apply _)
  · rintro h _ ⟨y,hy,rfl⟩ v
    exact (e.symm_apply_apply (f (X.action y.1 v))).symm.trans (congrArg e.symm (h y hy v))

theorem graph_equiv (hr : SameImage r r') (he : Identifies r d r' d' e)
    (S : Set (g × End ℂ W')) (X : Representations.{0} P) (f : X.V →ₗ[ℂ] W) :
    GraphEquations P r d (pullGraph e S) X f ↔ GraphEquations P r' d' S X (e.toLinearMap.comp f) :=
  and_congr (compact_equiv r d r' d' e hr he X f) (operators_pullGraph e S X f)

theorem graph_iso_of_change (hr : SameImage r r') (he : Identifies r d r' d' e)
    {S : Set (g × End ℂ W)} {T : Set (g × End ℂ W')}
    {X Y : Representations.{0} P} {f : X.V →ₗ[ℂ] W} {f' : Y.V →ₗ[ℂ] W'}
    (hf : Represents (GraphEquations P r d S) X f)
    (hf' : Represents (GraphEquations P r' d' T) Y f')
    (hc : Changes (GraphEquations P r d S) (GraphEquations P r d (pullGraph e T))) :
    Nonempty (X ≅ Y) :=
  hc.iso hf (Represents.change_target e hf' (graph_equiv r d r' d' e hr he T))

end ClassicalFPP.OrdinaryInduction.Angular
