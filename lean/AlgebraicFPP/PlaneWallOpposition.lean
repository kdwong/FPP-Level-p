import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallDifferential

/-! The relative inductions have opposite radicals and the same continuous parameter. -/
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

variable {t : ℝ}

/-- Opposite normalized inductions of the same discrete coefficient.
The continuous parameter has signed height $2t$ in the first grading. -/
structure Opposite (k : ℂ) (s : ℝ)
    (U : RelativeSide F d (t:ℂ) Z pt.preservesBracket ν χ)
    (U' : RelativeSide F (-d) (-(t:ℂ)) Z pt.preservesBracket ν' χ) : Prop where
  negative : U'.H.val = -U.H.val
  compact : U.inner.parabolicData.compact.coordinate = U'.inner.parabolicData.compact.coordinate
  source : ∀ X, U.parameter.differential X = (s:ℂ) * k * κ (F.H d) X.val.val
  target : ∀ X, U'.parameter.differential X = (s:ℂ) * k * κ (F.H d) X.val.val

variable (D : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H c.val)) (F.H a.val) N)
  (E : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H c.val)) (F.H b.val) N')
  (Z : Representations.{0} (splitLevi P (F.H c.val)))
  (ν : PairCharacter N.parabolicData.parabolicPair)
  (ν' : PairCharacter N'.parabolicData.parabolicPair)

include K hr D E in
theorem opposite_wall (hs : Wall.Point a b p q z) (hd : w d p < w d q)
    (k : ℂ) (s : ℝ) (x : Fin r → ℝ)
    (he : w (Wall.center x d s) p = w (Wall.center x d s) q)
    (hν : ν.value.val = 1) (hν' : ν'.value.val = 1)
    (hx : ∀ X, ν.differential X = k * κ (F.H x) X.val)
    (hx' : ∀ X, ν'.differential X = k * κ (F.H x) X.val)
    (hk : k * κ (F.H x) (F.H d) - k * κ (F.H (Wall.center x d s)) (F.H d) = 2*(t:ℂ)) :
    ∃ O : NormalizedData P.pairCoordinates (M (F.H z)),
      IsFlag P (u (F.H z)) (F.H z) O ∧
      ∃ χ : PairCharacter O.parabolicData.parabolicPair, χ.value.val = 1 ∧
        (∀ X, χ.differential X = k * κ (F.H (Wall.center x d s)) X.val) ∧
        ∃ (U : RelativeSide F d (t:ℂ) Z pt.preservesBracket ν χ)
          (U' : RelativeSide F (-d) (-(t:ℂ)) Z pt.preservesBracket ν' χ),
          Opposite k s U U' := by
  obtain ⟨O,S,χ,hχ,hy,⟨U⟩,⟨U'⟩⟩ := F.common_wall K hr c D E Z ν ν' pt.preservesBracket
    hs hd k t x _ he hν hν' hx hx' hk
  refine ⟨O,S,χ,hχ,hy,U,U',U.opposite_value U',U.same_compact U' D E S,U.along S hx hy s rfl,?_⟩
  intro X
  have he' : Wall.center x d s = Wall.center x (-d) (-s) := by
    simp [Wall.center]
  have hn : F.H (-d) = -F.H d := by
    simp only [F.expand,Pi.neg_apply,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
  rw [U'.along S hx' hy (-s) he',hn,Complex.ofReal_neg,map_neg,LinearMap.neg_apply]
  ring

#print axioms opposite_wall
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
