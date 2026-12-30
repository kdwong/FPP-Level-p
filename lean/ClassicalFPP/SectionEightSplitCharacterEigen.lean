import ClassicalFPP.SectionEightDeterminantAction
import AlgebraicFPP.CompactEigenvector
import AlgebraicFPP.CharacterCoefficient

/-! The determinant differential on the character vector of the normalized family. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV
variable [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}
  (F : CharacterCoefficient R X)
  (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hη : ∀ D, C.determinantTrace t (P.inclusion D) =
    tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))
  (hF : ∀ k, F.character k = R.point k (η : ℂ ⊗[ℝ] A))

include hη hF in
theorem split_character_eigen (Y : P.k) :
    X.obj.lieAction Y.val F.vector = C.determinantTrace t Y.val • F.vector := by
  have hv (k : R.K) : X.obj.compactAction k F.vector = R.point k (η : ℂ ⊗[ℝ] A) • F.vector := by
    rw [F.eigen,hF]
  have he := compact_eigenvector_differential (inCoordinates R X) F.vector η hv
    (P.compactTangentEquiv Y)
  change X.obj.lieAction (P.inclusion (P.compactTangentEquiv Y)) F.vector = _ at he
  rw [← hη,P.compactTangentEquiv_inclusion] at he
  exact he

end ClassicalFPP.SectionEight.StarCoordinates
