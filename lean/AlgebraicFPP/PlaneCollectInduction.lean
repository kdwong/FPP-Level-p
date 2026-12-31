import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCollectParameter
import AlgebraicFPP.PlaneStationaryStage

/-! Grouping the equal positive exponents for a selected summand of the zero Levi. -/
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
variable (F : SplitMatrices P r J) (z : Fin r → ℝ)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H z)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H z)
local notation "W" => SRV.elementCentralizer (F.H z)


open SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
    (hr : P.AdjointDefinedOverReal)
    {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
    {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B'}
    {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {M : GKCoordinates B' V} [pM : M.Presentation]
    {d : Grade r} {N : NormalizedData P.pairCoordinates M}
    (R : IsFlag P v (F.H (face z d)) N)
    (hd : Dominant z d)
    [pr : (splitLevi P (F.H z)).Presentation]

include R K hr hd in
/-- Induction on the equal positive blocks preserves evaluation on each
summand of the zero-parameter induction. -/
theorem collect_induction (hv : Function.Surjective v)
    (h₀ : (compactPair P v).adjoint.coact (F.H (face z d)) =
      F.H (face z d) ⊗ₜ[ℂ] (1:B'))
    (k : ℂ) (ν : PairCharacter N.parabolicData.parabolicPair)
    (hν₀ : ν.value.val = 1)
    (X : Representations.{0} M)
    (hν : ∀ X, ν.differential X = k * κ (F.H z) X.val) :
    ∃ (D : NormalizedData P.pairCoordinates (splitLevi P (F.H z)))
      (I : NormalizedData (splitLevi P (F.H z)) M)
      (L : FlagRefinement N D I)
      (χ : PairCharacter D.parabolicData.parabolicPair),
      IsFlag P (u) (F.H z) D ∧
      χ.value.val = 1 ∧
      (∀ X, χ.differential X = k * κ (F.H z) X.val) ∧
      (∀ X, χ.differential (L.inc X) = ν.differential X) ∧
      I.parabolicData.parabolic = N.parabolicData.parabolic.comap (W).incl ∧
      Function.Surjective I.parabolicData.compact.coordinate ∧
      D.StagedEvaluation I P.preservesBracket pr.preservesBracket χ (zeroTwist I) X N ν := by
  obtain ⟨D,I,L,χ,hD,hχ,hx,ha,hi,hs⟩ := F.collect_parameter z K hr R hd hv h₀ k ν hν
  exact ⟨D,I,L,χ,hD,hχ,hx,ha,hi,hs,
    L.induction P.preservesBracket pr.preservesBracket X ν χ hν₀ hχ ha⟩

#print axioms collect_induction
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
