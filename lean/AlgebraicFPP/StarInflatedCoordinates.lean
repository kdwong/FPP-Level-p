import SharedGK.Modules.Basic
import AlgebraicFPP.StarGraphAxes
import ClassicalFPP.SectionEightRealMatrixCoordinates
import AlgebraicFPP.HCInflation

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven SectionSix LieAlgebra Matrix
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)

local notation "I" => Fin n ⊕ Fin n
local notation "γ" => CoordinateConjugation.complexification A

variable {B : Type} [CommRing B] [HopfAlgebra ℝ B] (p : Inflation A B)

/-- Inflation preserves the compact Cartan, the ordered basis and
the isotropic matrix coordinates. -/
def onCover : StarCoordinates (p.weights D) n :=
  ⟨C.phi, C.theta, C.coords, C.diag, C.order⟩

theorem onCover_norm (hD : D.HasKillingNorm) : (p.weights D).HasKillingNorm := hD

end ClassicalFPP.SectionEight.StarCoordinates

namespace ClassicalFPP.SectionEight.RealMatrixCoordinates
open ABPTV LieAlgebra
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {n : ℕ}

def onCover (M : RealMatrixCoordinates P n) (p : Inflation A B) :
    RealMatrixCoordinates (p.upstairs P) n := ⟨M.phi,M.theta,M.real⟩

end ClassicalFPP.SectionEight.RealMatrixCoordinates
