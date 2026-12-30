import ClassicalFPP.PairTrivialCoefficients
import SharedGK.Modules.Structure

noncomputable section
open Langlands.RealCoveringGroups
set_option autoImplicit false
namespace ClassicalFPP.Representations

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing l] [LieAlgebra ℂ l] (L : GKCoordinates B l) [T : L.Presentation]

theorem trivial_line_compact (k : T.K)
    (v : (trivialCoefficients L (ModuleCat.of ℂ ℂ)).V) :
    (trivialCoefficients L (ModuleCat.of ℂ ℂ)).compactAction k v = v := by
  rw [← action_coaction,T.action_apply]
  exact trivialCoefficients_atPoint L (T.point k) (ModuleCat.of ℂ ℂ) v

end ClassicalFPP.Representations
