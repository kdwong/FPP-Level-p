import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAtCommonWall

/-! Opposite relative radicals and equality of the compact restriction. -/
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

  {u₀ : ℂ}
  (U : RelativeSide F d u₀ Z pt.preservesBracket ν χ)
  (U' : RelativeSide F (-d) (-u₀) Z pt.preservesBracket ν' χ)

theorem RelativeSide.opposite_value : U'.H.val = -U.H.val := by
  apply Subtype.ext
  have hn : F.H (-d) = -F.H d := by
    simp only [F.expand,Pi.neg_apply,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
  exact U'.value.trans (hn.trans (congrArg Neg.neg U.value.symm))

theorem RelativeSide.opposite :
    U'.inner.parabolicData.parabolic = nonnegativeAdjointSubalgebra (-U.H.val) ∧
      LinearMap.range U'.inner.parabolicData.radicalEmbedding =
        positiveAdjointSpace (-U.H.val) := by
  exact ⟨U'.flag.trans (congrArg _ (U.opposite_value U')),
    U'.positive.trans (congrArg _ (U.opposite_value U'))⟩

theorem RelativeSide.same_compact
    (D : IsFlag P (u (F.H c.val)) (F.H a.val) N)
    (E : IsFlag P (u (F.H c.val)) (F.H b.val) N')
    (S : IsFlag P (u (F.H z)) (F.H z) O) :
    U.inner.parabolicData.compact.coordinate = U'.inner.parabolicData.compact.coordinate := by
  have hv : Function.Surjective O.parabolicData.compact.coordinate := by
    rw [S.compact]
    exact rationalStabilizerRestriction_surjective P.adjoint (F.H z)
  have he := U.nest.restrict.trans (D.compact.trans (E.compact.symm.trans U'.nest.restrict.symm))
  ext x
  obtain ⟨y,rfl⟩ := hv x
  exact DFunLike.congr_fun he y

#print axioms RelativeSide.opposite
#print axioms RelativeSide.same_compact
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
