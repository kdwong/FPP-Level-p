import SharedGK.Modules.Basic
import ClassicalFPP.CommutingRestrictions

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

open TauCeti.Comodule

variable {C B g : Type u} [CommRing C] [Bialgebra ℂ C] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "R" => restrictCompactFunctor r
local notation "R₀" => restrictCompactFunctor s

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem same_coefficients (W : ModuleCat.{u} ℂ)
    (σ : H →ₗ⁅ℂ⁆ Module.End ℂ W) {c d : TauCeti.Comodule ℂ B W}
    {hc : Q₀.Compatible c σ} {hd : Q₀.Compatible d σ}
    (he : (ofCoefficients (P := Q₀) W σ c hc).coact =
          (ofCoefficients (P := Q₀) W σ d hd).coact) :
    ofCoefficients (P := Q₀) W σ c hc = ofCoefficients (P := Q₀) W σ d hd := by
  have hf : c.coact = d.coact := by
    unfold Representations.coact at he
    rwa [coaction_ofCoefficients,coaction_ofCoefficients] at he
  have hcd : c = d := by
    cases c
    cases d
    congr
  subst d
  rfl

open private ClassicalFPP.RationalInduction.restrictCompactLie_coact from ClassicalFPP.CommutingRestrictions

include hrs in
/-- Compact and Lie restriction on the same vector space commute as
objects of the ABPTV category. -/
theorem restriction_square (T : Representations.{u} P) :
    ((L₀).obj (restrictCompact r T)) =
      (restrictCompactFunctor s).obj ((L).obj T) := by
  change inflate H.incl iq hq (restrictCompact r T) = restrictCompact s (inflate H.incl ip hp T)
  unfold inflate restrictCompact
  apply same_coefficients H (Q₀ := Q₀) T.V (T.action.comp H.incl)
  exact (ClassicalFPP.RationalInduction.restrictCompactLie_coact H r s hrs hp hq ip iq T).symm

end ClassicalFPP.RationalInduction
