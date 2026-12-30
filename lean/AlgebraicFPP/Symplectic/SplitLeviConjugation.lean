import AlgebraicFPP.Symplectic.RealQuotientPoint
import ClassicalFPP.SectionFourOriginalPairConjugation
import ClassicalFPP.SectionFourLemma47LeviPair

/-! The real structure on the split Levi and its compact coordinate algebra. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open private compact_restriction_conjugation tangent_conjugation_natural
  from ClassicalFPP.SectionFourOriginalPairConjugation
open private mem_originalSplitLevi_iff_lie_eq_zero from ClassicalFPP.SectionFourLemma47LeviPair

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (d : Fin n → ℝ)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "κ" => realLieConjugation spR
local notation "γA" => CoordinateConjugation.complexification (compactSymplecticCoordinateAlgebra n)
local notation "γB" => CoordinateConjugation.complexification (lemma47SplitCompactCoordinate d)
local notation "r" => lemma47SplitCompactComplexRestriction d

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The conjugation of the original symplectic Lie algebra and the
conjugation of the split compact stabilizer are compatible. -/
def splitAmbientPairConjugation : PairConjugation (lemma47SplitAmbientPair d) :=
  compact_restriction_conjugation (lemma47SplitCompactPairRestriction d)
    (originalSymplecticPairConjugation n) (γB)
    (fun x ↦ (CompactMultiplicity.conjugate_quotient (lemma47SplitCompactRestriction d).hom x).symm)
    (tangent_conjugation_natural (r) (γA) (γB)
      (fun x ↦ (CompactMultiplicity.conjugate_quotient (lemma47SplitCompactRestriction d).hom x).symm))

/-- The split element is defined over the reals. Its centralizer
therefore admits the restricted conjugation. -/
theorem splitLevi_conjugation_mem (X : g) (hX : X ∈ L) : (κ) X ∈ L := by
  rw [mem_originalSplitLevi_iff_lie_eq_zero] at hX ⊢
  have hH : (κ) H = H := by
    change complexificationConjugation spR H = H
    rw [complexificationConjugation_tmul, map_one]
  have he : (κ) ⁅H, X⁆ = ⁅(κ) H, (κ) X⁆ :=
    (originalSymplecticPairConjugation n).bracket H X
  rw [hH, hX, map_zero] at he
  exact he.symm

/-- The restriction to the centralizer of the split element. -/
def splitLeviConjugation : (L) ≃ₛₗ[starRingEnd ℂ] (L) where
  toFun X := ⟨(κ) X.val, splitLevi_conjugation_mem d X.val X.property⟩
  invFun X := ⟨(κ) X.val, splitLevi_conjugation_mem d X.val X.property⟩
  left_inv X := Subtype.ext (complexificationConjugation_involutive spR X.val)
  right_inv X := Subtype.ext (complexificationConjugation_involutive spR X.val)
  map_add' X Y := Subtype.ext (map_add (κ) X.val Y.val)
  map_smul' z X := Subtype.ext (complexificationConjugation_smul spR z X.val)

/-- The real structure of the split Levi with the full compact stabilizer. -/
def splitLeviPairConjugation : PairConjugation (lemma47SplitLeviPair d) :=
  (splitAmbientPairConjugation d).restrictLie
    (L).incl Subtype.val_injective (lemma47SplitLeviPair_inclusion d)
    (lemma47SplitLeviPair_adjoint d) (splitLeviConjugation d) (fun _ ↦ rfl)

theorem splitLeviPairConjugation_coordinate :
    (splitLeviPairConjugation d).coordinate = γB := rfl

theorem splitLeviPairConjugation_lie (X : L) :
    ((splitLeviPairConjugation d).lie X).val = (κ) X.val := rfl

end ClassicalFPP.SectionFour
