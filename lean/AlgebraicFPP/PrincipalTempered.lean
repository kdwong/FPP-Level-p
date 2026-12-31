import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalGroupedAt

/-! The zero parameter inner module and its normalized induction all along a face. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  {D : PlaneFlags P M U r} {ν ξ : Dual ℂ U}

variable {I : Finset (Fin r)} {k : ℂ}
local notation "par" => SignedOrder.line x I
local notation "z₀" => interiorParameter x I


namespace Grouped
open Representations SectionSeven.Orientation
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {F} (T : Grouped F v k D ν ξ Q a x I)
    (Z : Representations.{0} M)
local notation "Y" => (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z

abbrev innerModule : Representations.{0} Q := Y

def stage (h : MixedFrame.ZeroCommutant (T.innerModule Z)) :
    TemperedStage (P := P) (fun t ↦ D.member Z ν ξ t a) (fun t ↦ D.eval Z ν ξ t a) :=
  FlagRefinement.tempered Z ν ξ T.R pQ.preservesBracket T.χ T.trivial T.agree h.finite h.split

end Grouped
#print axioms Grouped.stage
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
