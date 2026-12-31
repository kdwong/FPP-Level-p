import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOppositeWall

/-! The restriction of the continuous parameter to either side of the relative wall. -/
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

variable {a₀ : ℂ} (U : RelativeSide F d a₀ Z pt.preservesBracket ν χ)
    (S : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H z)) (F.H z) O)
    {k : ℂ} {x y : Fin r → ℝ}
    (hx : ∀ X, ν.differential X = k * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H x) X.val)
    (hy : ∀ X, χ.differential X = k * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H y) X.val)

include S hx hy
theorem RelativeSide.continuous (X : U.inner.parabolicData.parabolic) :
    U.parameter.differential X = k * κ (F.H x) X.val.val - k * κ (F.H y) X.val.val := by
  have hh : X.val.val ∈ O.parabolicData.parabolic := by
    rw [S.parabolic]
    exact adjointCentralizer_le_nonnegative _ X.val.property
  let Y : O.parabolicData.parabolic := ⟨_,hh⟩
  have he : O.parabolicData.projection Y = X.val := Subtype.ext (S.fixed Y X.val.property)
  let v : N.parabolicData.parabolic := ⟨_,(U.nest.fibre Y).mp (by rw [he]; exact X.property)⟩
  have hdown : U.nest.down v = X := Subtype.ext he
  have h := U.parameter_sum v
  rw [hdown,hy,hx] at h
  exact eq_sub_iff_add_eq.mpr h

theorem RelativeSide.along (t : ℝ) (h : y = Wall.center x d t)
    (X : U.inner.parabolicData.parabolic) :
    U.parameter.differential X = (t:ℂ) * k * κ (F.H d) X.val.val := by
  rw [U.continuous S hx hy X,h]
  have hF : F.H (Wall.center x d t) = F.H x - (t:ℂ) • F.H d := by
    simp only [F.expand,Wall.center,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_mul,sub_smul,Finset.sum_sub_distrib,
      Finset.smul_sum,smul_smul]
  rw [hF,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms RelativeSide.along
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
