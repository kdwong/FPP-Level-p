import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallSide
import AlgebraicFPP.PlaneStationaryInduction

/-! Opposite relative gradings over one common outer character. -/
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
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

local notation "u" => rationalStabilizerRestriction P.adjoint
local notation "M" => splitLevi P
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal) (c : Grade r) {a b : Grade r}
  [pr : (splitLevi P (F.H c.val)).Presentation]
  {p q : Fin r ⊕ Fin r} {z d : Fin r → ℝ}
  [pt : (splitLevi P (F.H z)).Presentation]
  {N N' : NormalizedData P.pairCoordinates (splitLevi P (F.H c.val))}
  (D : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H c.val)) (F.H a.val) N)
  (E : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H c.val)) (F.H b.val) N')
  (Z : Representations.{0} (splitLevi P (F.H c.val)))
  (ν : PairCharacter N.parabolicData.parabolicPair)
  (ν' : PairCharacter N'.parabolicData.parabolicPair)
  (ht : EnvelopingCoaction.PreservesBracket (splitLevi P (F.H z)).adjoint)

include K hr D E in
theorem common_wall (hs : Wall.Point a b p q z) (hd : w d p < w d q)
    (k u₀ : ℂ) (x y : Fin r → ℝ) (he : w y p = w y q)
    (hν : ν.value.val = 1) (hν' : ν'.value.val = 1)
    (hx : ∀ X, ν.differential X = k * κ (F.H x) X.val)
    (hx' : ∀ X, ν'.differential X = k * κ (F.H x) X.val)
    (hk : k * κ (F.H x) (F.H d) - k * κ (F.H y) (F.H d) = 2*u₀) :
    ∃ O : NormalizedData P.pairCoordinates (M (F.H z)),
      IsFlag P (u (F.H z)) (F.H z) O ∧
      ∃ χ : PairCharacter O.parabolicData.parabolicPair, χ.value.val = 1 ∧
        (∀ X, χ.differential X = k * κ (F.H y) X.val) ∧
        Nonempty (RelativeSide F d u₀ Z ht ν χ) ∧
        Nonempty (RelativeSide F (-d) (-u₀) Z ht ν' χ) := by
  obtain ⟨O,S⟩ := F.outer z K hr z (fun _ _ ↦ Iff.rfl)
  obtain ⟨f,hf⟩ := F.restriction c z
  obtain ⟨χ,hχ,hy⟩ := F.outer_character z S k y (hs.central he)
  refine ⟨O,S,χ,hχ,hy,F.relative_side D S Z ht ν χ hs hd (F.levi_coact z) hf k u₀ x y
    (F.fixes c y) hν hχ hx hy hk,F.relative_side E S Z ht ν' χ hs.swap ?_
      (F.levi_coact z) hf k (-u₀) x y (F.fixes c y) hν' hχ hx' hy ?_⟩
  · simpa only [Wall.entry,Pi.neg_apply,mul_neg,neg_lt_neg_iff] using hd
  have hn : F.H (-d) = -F.H d := by
    simp only [F.expand,Pi.neg_apply,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
  rw [hn,map_neg,map_neg,mul_neg,mul_neg,mul_neg,←hk]
  abel

#print axioms common_wall
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
