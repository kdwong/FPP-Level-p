import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCentre
import AlgebraicFPP.PrincipalGroupedAt

/-! Induction in stages through the fixed face of the deformation. -/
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
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

open SplitMatrices
namespace BlockAxes
variable {R : IntegralDatum} (M : BlockAxes P R J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

variable (a : Grade R.blockNumber) [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
    (hr : P.AdjointDefinedOverReal) [pr : (splitLevi P (M.F.H a.val)).Presentation]
    {I : Finset (Fin R.f)}
local notation "H₀" => M.F.H a.val
local notation "u" => rationalStabilizerRestriction P.adjoint H₀
local notation "xx" => R.exponents
local notation "J₀" => R.movingBlocks I
local notation "par" => SignedOrder.line (xx) (J₀)
local notation "z₀" => interiorParameter (xx) (J₀)
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I

include K hr in
theorem grouped_at [pQ : (splitLevi P (M.F.H (z₀))).Presentation]
    (h : Refines a (xx) (J₀))
    (D : PlaneFlags P (splitLevi P (H₀)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (hF : IsFlag P (u) (H₀) (D.flag a))
    (hD : ∀ X, (D.split a).projection X = (M.dual a).coordinates X.val) :
    Nonempty (Grouped M.F (rationalStabilizerRestriction P.adjoint (M.F.H (z₀)))
        M.n⁻¹ D (ν) (ξ) (splitLevi P (M.F.H (z₀))) a (xx) (J₀)) := by
  obtain ⟨N,S⟩ := M.F.outer (z₀) K hr (z₀) (fun _ _ ↦ Iff.rfl)
  obtain ⟨f,hf⟩ := M.F.restriction a (z₀)
  refine M.F.group_at_interior D _ _ hF N S (M.F.levi_coact (z₀)) hf ?_ ?_ h
  · intro t X
    unfold PlaneFlags.character splitLine
    rw [(D.split a).differential,← R.determinant_ray I t,hD]
    exact M.character a _ _
  · exact fun t ↦ M.F.outer_character (z₀) S _ (par t) (h.fixed t)

#print axioms grouped_at
end BlockAxes
end ClassicalFPP.OrdinaryGrading
