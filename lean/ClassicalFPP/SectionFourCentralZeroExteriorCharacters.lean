import ClassicalFPP.SectionFourCentralZeroCompactSigns
import ClassicalFPP.SectionFourCentralRationalCharacters
import ClassicalFPP.ExteriorCharacterBasis

/-! The actual line-subset characters on the prescribed exterior
factor of the lowest compact Levi type. -/

noncomputable section
open Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (mu : Fin n → ℤ)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
  (hs : 2 * s ≤ n)
local notation "r" => (contentLevelIndexSet (signedContent mu) 0).card
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "rho" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "phi" => centralZeroCompactRestriction s hs mu
local notation "chi" => centralZeroLineCharacter mu hlen hform hs

include hlen hform

/-- The subset of actual ordinary real lines corresponding to the
specified subset of zero-content axes. -/
def centralZeroLineSubset (S : Finset (Fin r)) :
    Finset (centralOrdinaryLineIndices (n := n) s) :=
  S.map (centralZeroLineEquiv mu hlen hform).toEmbedding

theorem centralZeroLineSubset_card (S : Finset (Fin r)) :
    (centralZeroLineSubset mu hlen hform S).card = S.card := Finset.card_map _

def centralZeroSubsetCharacter (S : Finset (Fin r)) : GroupLike ℂ T :=
  ∏ i ∈ S, (chi) i

/-- The exterior subset character is exactly the restriction of the
actual ordinary-Levi sign character on the same set of lines. -/
theorem centralZeroSubsetCharacter_eq_ordinary (S : Finset (Fin r)) :
    (centralZeroSubsetCharacter mu hlen hform hs S : T) =
      (rho) (centralOrdinarySubsetSign s hs (centralZeroLineSubset mu hlen hform S) : O) := by
  change (GroupLike.valMonoidHom ℂ T) (∏ i ∈ S, (chi) i) =
    (rho) ((GroupLike.valMonoidHom ℂ O)
      (∏ q ∈ S.map (centralZeroLineEquiv mu hlen hform).toEmbedding,
        centralOrdinaryLineCharacter s hs q))
  rw [map_prod, map_prod, map_prod, Finset.prod_map]
  rfl

/-- The full rational compact coaction on the exterior basis is
diagonal, with a product of precisely the signs in its indexing subset. -/
theorem centralZeroExterior_coact_basis (k : ℕ) (S : Set.powersetCard (Fin r) k) :
    (corestrictRationalComodule (phi).toCoalgHom (centralNativeCompactExterior r k)).coact
        ((Pi.basisFun ℂ (Fin r)).exteriorPower k S) =
      ((Pi.basisFun ℂ (Fin r)).exteriorPower k S) ⊗ₜ[ℂ]
        (centralZeroSubsetCharacter mu hlen hform hs S.val : T) := by
  change TensorProduct.map LinearMap.id (phi).toLinearMap
    ((centralNativeCompactExterior r k).coact
      ((Pi.basisFun ℂ (Fin r)).exteriorPower k S)) = _
  rw [centralNativeCompactExterior, exteriorPowerComodule_corestrict]
  change (exteriorPowerComodule
      (corestrictRationalComodule (phi).toCoalgHom (centralNativeCompactDefining r)) k).coact
        ((Pi.basisFun ℂ (Fin r)).exteriorPower k S) =
      _ ⊗ₜ[ℂ] (GroupLike.valMonoidHom ℂ T) (∏ i ∈ S.val, (chi) i)
  rw [map_prod]
  exact exteriorPowerComodule_basis_of_characters _ (Pi.basisFun ℂ (Fin r))
    (fun i ↦ ((chi) i : T))
    (fun i ↦ centralNativeCompactDefining_restrict_basis r (phi)
      (fun i ↦ ((chi) i : T))
      (centralZeroCompactRestriction_native_diagonal mu hlen hform hs) i) k S

end ClassicalFPP.SectionFour
