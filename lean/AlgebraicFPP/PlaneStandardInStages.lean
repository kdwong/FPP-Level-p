import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLastMinimum

/-! Restriction in stages and the Langlands image on an opposite pair. -/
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
local notation "G₀" Y:arg => SRV.elementCentralizer Y
local notation "L₁" Y:arg => F.L.comp (G₀ Y).incl
local notation "B₁" Y:arg => rationalStabilizerCoordinate P.adjoint Y
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal) {c : Grade r} {a b : Grade r}
  [pr : (splitLevi P (F.H c.val)).Presentation]
  {p q : Fin r ⊕ Fin r} {z d : Fin r → ℝ}
  [pt : (splitLevi P (F.H z)).Presentation]
  {N N' : NormalizedData P.pairCoordinates (splitLevi P (F.H c.val))}
  {O : NormalizedData P.pairCoordinates (splitLevi P (F.H z))}
  {Z : Representations.{0} (splitLevi P (F.H c.val))}
  {ν : PairCharacter N.parabolicData.parabolicPair} {ν' : PairCharacter N'.parabolicData.parabolicPair}
  {χ : PairCharacter O.parabolicData.parabolicPair}
  {Θ : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
  {θ u₀ : ℂ}
  (W : OrthogonalPlanes F R Θ)
  (hθ : CartanEquivariant P)
  (T : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H c.val)))

open PlaneRotation PairedLines PlaneInduction Representations CompactPlane Wall
open PlaneEnd SpinClifford Axes

local notation "Src" => (N.parameterFunctor ν P.preservesBracket).obj Z
local notation "Tgt" => (N'.parameterFunctor ν' P.preservesBracket).obj Z

/-- The conclusion of restriction of a normalized integral to the two
opposite relative parabolics, followed by the unitary or Langlands
image assertion on that pair. -/
def StandardInStages {t : ℝ}
    (U : RelativeSide F d (t:ℂ) Z pt.preservesBracket ν χ)
    (U' : RelativeSide F (-d) (-(t:ℂ)) Z pt.preservesBracket ν' χ)
    (g₀ : Src ⟶ Tgt) (S : (((U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z)).V → Prop) : Prop :=
  ∃ f : ((U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z) ⟶ ((U'.inner.parameterFunctor U'.parameter pt.preservesBracket).obj Z), InStages O P.preservesBracket χ g₀ f ∧ StandardComparison f t S

/-- The normalized standard integral at a single parameter. Both clauses
are restricted to actual refinements with equal compact restriction,
opposite radicals and positive or zero continuous parameter. -/
structure TwoRelativeIntegrals (F : SplitMatrices P r J) (c : Grade r)
    [pr : (splitLevi P (F.H c.val)).Presentation]
    (R : PairedLines (Fin r × Bool) J) (θ : ℂ)
    (T : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H c.val)))
    (a b : Grade r) (n : ℂ) (x : Fin r → ℝ)
    {N N' : NormalizedData P.pairCoordinates (M (F.H c.val))}
    (Z : Representations.{0} (M (F.H c.val)))
    (ν : PairCharacter N.parabolicData.parabolicPair) (ν' : PairCharacter N'.parabolicData.parabolicPair)
    (g₀ : (N.parameterFunctor ν P.preservesBracket).obj Z ⟶
      (N'.parameterFunctor ν' P.preservesBracket).obj Z) : Prop where
  exchange : ∀ (p q : Ix) (i k : Fin r), i ≠ k → (ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) →
    ∀ t : ℝ, t = w x q - w x p → 0 ≤ t →
    ∀ (z : Fin r → ℝ) [pt : (M (F.H z)).Presentation], Point a b p q z →
    ∀ (O : NormalizedData P.pairCoordinates (M (F.H z))), IsFlag P (u (F.H z)) (F.H z) O →
    ∀ χ : PairCharacter O.parabolicData.parabolicPair, χ.value.val = 1 →
    (∀ X, χ.differential X = (2 * n⁻¹) * κ (F.H (Wall.center x (normal p q) (t/2))) X.val) →
    ∀ (U : RelativeSide F (normal p q) (t:ℂ) Z pt.preservesBracket ν χ)
      (U' : RelativeSide F (-(normal p q)) (-(t:ℂ)) Z pt.preservesBracket ν' χ),
      Opposite (2 * n⁻¹) (t/2) U U' →
      StandardInStages U U' g₀
        (PlaneExchange.MinimumWeight (U.inner.parabolicData.compact.tangent ∘ T)
          ((U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z)
          U.H.val i k (supported (F.L.comp (G₀ (F.H z)).incl) R (others i k)))
  last : ∀ (i : Fin r), 0 < x i → ∀ (z : Fin r → ℝ) [pt : (M (F.H z)).Presentation],
    Point a b (.inr i) (.inl i) z →
    ∀ (O : NormalizedData P.pairCoordinates (M (F.H z))), IsFlag P (u (F.H z)) (F.H z) O →
    ∀ χ : PairCharacter O.parabolicData.parabolicPair, χ.value.val = 1 →
    (∀ X, χ.differential X = (2 * n⁻¹) * κ (F.H (Wall.center x (Pi.single i 1) (x i))) X.val) →
    ∀ (U : RelativeSide F (Pi.single i 1) (x i:ℂ) Z pt.preservesBracket ν χ)
      (U' : RelativeSide F (-(Pi.single i 1)) (-(x i:ℂ)) Z pt.preservesBracket ν' χ),
      Opposite (2 * n⁻¹) (x i) U U' →
      StandardInStages U U' g₀
        (EndMinimum (F := F) i R θ ((U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z)
          (U.inner.parabolicData.compact.tangent ∘ T))

#print axioms TwoRelativeIntegrals
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
