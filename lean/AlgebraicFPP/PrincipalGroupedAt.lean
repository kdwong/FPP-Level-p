import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalStages
import AlgebraicFPP.PrincipalBasedFlags

/-! Grouping an actual split flag and its character at all parameters. -/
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
namespace SplitMatrices
variable (F : SplitMatrices P r J) (a : Grade r)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "W" => SRV.elementCentralizer (F.H a.val)


variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
    (hr : P.AdjointDefinedOverReal) [pr : (splitLevi P (F.H a.val)).Presentation]
    (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)

    {x : Fin r → ℝ} {I : Finset (Fin r)}
    [pQ : (splitLevi P (F.H (interiorParameter x I))).Presentation]
local notation "par" => SignedOrder.line x I
local notation "z₀" => interiorParameter x I

include K hr hs ho hn in
theorem grouped_at (k : ℂ) (h : Refines a x I)
    (D : PlaneFlags P (splitLevi P (F.H a.val)) (Fin r → ℂ) r)
    (hF : IsFlag P (u) (F.H a.val) (D.flag a))
    (hD : ∀ X, (D.split a).projection X = (F.dualAxes a hs ho).coordinates X.val) :
    Nonempty (Grouped F (rationalStabilizerRestriction P.adjoint (F.H (z₀)))
        (k * n⁻¹) D (parameter k x) (parameter k (slope I))
        (splitLevi P (F.H (z₀))) a x I) := by
  obtain ⟨N,S⟩ := F.outer (z₀) K hr (z₀) (fun _ _ ↦ Iff.rfl)
  obtain ⟨f,hf⟩ := F.restriction a (z₀)
  refine F.group_at_interior D _ _ hF N S (F.levi_coact (z₀)) hf ?_ ?_ h
  · intro t X
    unfold PlaneFlags.character splitLine
    rw [(D.split a).differential,parameter_motion,hD]
    exact F.parameter_apply a hs ho hn k _ _
  · exact fun t ↦ F.outer_character (z₀) S _ (par t) (h.fixed t)

#print axioms grouped_at
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
