import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTangentCircles
import AlgebraicFPP.PlaneRotationEigen
import AlgebraicFPP.PlaneOrientedMatrices
import AlgebraicFPP.PlaneSmallShifts
import ClassicalFPP.CartanEigenspaces

/-! The joint shifts of the rotation spectrum on the actual Levi algebra. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" H:arg => SRV.elementCentralizer H
local notation "M" H:arg => splitLevi P H
local notation "B" H:arg => rationalStabilizerCoordinate P.adjoint H
local notation "u" H:arg => rationalStabilizerRestriction P.adjoint H

open SectionSeven.SignedOrder PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}

namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q)


variable (a : Grade r)
    (H₀ : PositiveCartan (ℂ ⊗[ℝ] g)) (hH : F.H a.val ∈ H₀.h)
    (k : Fin r → SRV.elementCentralizer (F.H a.val))

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
include W hH in
theorem small_shifts (hk : ∀ i, (k i).val ∈ H₀.h) {θ : ℂ} (hq : θ * θ = -1)
    (hc : ∀ i, F.L (k i).val = (2:ℂ) • θ • R.circle i) :
    SmallShifts k := by
  refine small_shifts_of_cartan (F.H a.val) k H₀.h hH hk ?_
  intro i X hn hx w hw
  refine R.grade_eigen i a (X := F.L X) (θ := θ) ?_ ?_ hq ?_
  · exact fun e ↦ hn (F.faithful (e.trans (map_zero F.L).symm))
  · rw [←W.grade,←LieHom.map_lie,hx,map_zero]
  rw [←hc,←LieHom.map_lie,hw,map_smul]

#print axioms small_shifts
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
