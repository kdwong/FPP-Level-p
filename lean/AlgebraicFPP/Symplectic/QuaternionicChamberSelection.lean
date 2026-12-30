import AlgebraicFPP.Symplectic.QuaternionicLowestMember
import AlgebraicFPP.Symplectic.QuaternionicChamberLowest

/-! Multiplicity one identifies the member of a prescribed chamber. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicResidualOrdinaryStandardModule

private local instance (s m : ℕ) :
    IsKilling ℝ (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (s m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (s + m)) (Fin s))) := isKilling_complexification
private local instance (s m : ℕ) :
    IsKilling ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k :=
  originalQuaternionicCompact_isKilling (s + m) s


open CategoryTheory
variable (s m : ℕ) (k : Weight s) (x : Fin s → ℝ)
local notation "P" => originalQuaternionicSymplecticCartanPair (s+m) s
local notation "D" => originalQuaternionicCompactWeightData (s+m) s
local notation "S" => quaternionicResidualOrdinaryStandardModule s m k x



/-- In a fixed chamber, the compact type of weight $(0^{s+m}\mid k)$
characterizes at most one simple subquotient of the normalized induction. -/
theorem chamber_selection_unique (hKS : QuaternionicStandardIntertwinersStatement.{0})
    (hk : Antitone k) (hm : ∀ i, k i ≤ 2 * m + 1)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s 0 k))
    (a : QuaternionicOrdinaryChamber s)
    (J : Representations.{0} (P).pairCoordinates)
    (hi : J.IsIrreducible) (hs : Representations.IsSubquotient J (quaternionicChamberStandardModule s m k x a))
    (ho : δ.Occurs J.coaction) :
    LowestOnce s m δ (quaternionicChamberStandardModule s m k x a) ∧
    ∀ Y : Representations.{0} (P).pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (quaternionicChamberStandardModule s m k x a) →
      δ.Occurs Y.coaction → Nonempty (J ≅ Y) := by
  have h := chamber_lowest_once s m k x hKS δ
    (quaternionic_standard_lowest_once s m δ k x hδ hk hm) a
  refine ⟨h,fun Y hY hy hyδ ↦ ?_⟩
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    (quaternionicCompactProductAlgebraicPointsSeparate (s+m) s)
    (quaternionicCompact_isLinearlyReductive (s+m) s) hi hY hs hy
    δ.action δ.simple.2 ho hyδ h.2

end ClassicalFPP.SectionFive
