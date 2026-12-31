import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAtCommonWall
import AlgebraicFPP.PlaneWallOrientations
import AlgebraicFPP.PlaneLeadingActions

/-! The compact coordinates of both relative parabolics at a given signed wall. -/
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
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace SplitMatrices
variable {F : SplitMatrices P r J}
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

local notation "u" => rationalStabilizerRestriction P.adjoint
local notation "M" => splitLevi P
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal) {c : Grade r} {a b : Grade r}
  [pr : (splitLevi P (F.H c.val)).Presentation]
  {p q : Fin r ⊕ Fin r} {z d : Fin r → ℝ}
  [pt : (splitLevi P (F.H z)).Presentation]
  {N N' : NormalizedData P.pairCoordinates (splitLevi P (F.H c.val))}
  {O : NormalizedData P.pairCoordinates (splitLevi P (F.H z))}
  {Z : Representations.{0} (splitLevi P (F.H c.val))}
  {ν : PairCharacter N.parabolicData.parabolicPair}
  {χ : PairCharacter O.parabolicData.parabolicPair}
  {Θ : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
  {θ u₀ : ℂ}
  (W : OrthogonalPlanes F R Θ)
  (hθ : CartanEquivariant P)
  (T : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H c.val)))
  (hc : ∀ n, F.L ((splitLevi P (F.H c.val)).inclusion (T n)).val = θ • R.circle n)
local notation "G₀" => SRV.elementCentralizer (F.H c.val)
local notation "G₁" => SRV.elementCentralizer (F.H z)
local notation "M₀" => splitLevi P (F.H c.val)
local notation "M₁" => splitLevi P (F.H z)
local notation "L₀" => F.L.comp (G₀).incl
local notation "L₁" => F.L.comp (G₁).incl
local notation "T₁" => fun n ↦ (M₀).inclusion (T n)
local notation "B₁" => rationalStabilizerCoordinate P.adjoint (F.H z)
namespace RelativeSide
open PlaneRotation PairedLines PlaneInduction Representations

variable (U : RelativeSide F d u₀ Z pt.preservesBracket ν χ)
local notation "T₀" => fun n ↦ U.inner.parabolicData.ambientPair.inclusion (T n)

include W hθ hc in
theorem rotations :
    PlaneCoordinates (M₁) (L₁) (T₀) R Θ θ z ∧
      PlaneCoordinates (M₀) (L₀) (T₁) R Θ θ c.val := by
  exact ⟨W.coordinates z hθ (fun n ↦ (congrArg F.L (U.compatible (T n))).trans (hc n)),
    W.coordinates c.val hθ hc⟩

theorem lifts (Y : G₀) : ∃ A : U.inner.parabolicData.parabolic,
    (L₁) A.val = (L₀) Y ∧ U.inner.parabolicData.projection A = Y := by
  obtain ⟨A,h,h'⟩ := U.lift Y
  exact ⟨A,congrArg F.L h,h'⟩

theorem matrix : (L₁) U.H.val = F.L (F.H d) :=
  congrArg F.L U.value

#print axioms rotations
#print axioms lifts
end RelativeSide
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
