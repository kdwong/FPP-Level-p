import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularIntegrals

noncomputable section
open CategoryTheory Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

open SectionFour SectionSeven
variable [P.pairCoordinates.Presentation] {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {N : GKCoordinates B m} [N.Presentation] {Z : Representations.{0} N}
  {D : PlaneFlags P N (Fin r → ℂ) r}
  {F} (L : F.ClosedIntegrals (D.seriesEvaluation Z))
  {ν ξ : Dual ℂ (Fin r → ℂ)} {e : Ray → Fin r → ℝ} {k : ℝ}

open PlaneFlags
theorem ClosedIntegrals.lines (x : Fin r → ℝ) (I : Finset (Fin r)) :
    F.OnCoroots 1 (SignedOrder.line x I)
      (D.onLine Z (parameter 1 x) (parameter 1 (slope I)) L.family)
      (D.eval Z (parameter 1 x) (parameter 1 (slope I))) := by
  apply L.on_coroots
  intro t
  rw [affineParameter,parameter_motion,Complex.ofReal_one]

#print axioms ClosedIntegrals.lines
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
