import AlgebraicFPP.Symplectic.QuaternionicLowestMember
import AlgebraicFPP.Symplectic.CompactSubquotient
import ClassicalFPP.SectionFiveQuaternionicRetainedLowest
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import AlgebraicFPP.Symplectic.QuaternionicLevis

/-! The irreducible constituent of (12) selected by its lowest compact type. -/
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

theorem identity_chamber_standard :
    quaternionicChamberStandardModule s m k x (quaternionicIdentityChamber s) = (S) := by
  have hx : quaternionicChamberExponents (quaternionicIdentityChamber s) x = x := by
    funext i
    simp [quaternionicIdentityChamber, quaternionicChamberExponents]
  exact congrArg (quaternionicResidualOrdinaryStandardModule s m k) hx

theorem identity_constituent (hk : Antitone k) (hm : ∀ i, k i ≤ 2 * m + 1)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s 0 k)) :
    ∃ J : Representations.{0} (P).pairCoordinates, J.IsIrreducible ∧
      Representations.IsSubquotient J (S) ∧ δ.Occurs J.coaction ∧
      ∀ Y : Representations.{0} (P).pairCoordinates, Y.IsIrreducible →
        Representations.IsSubquotient Y (S) → δ.Occurs Y.coaction → Nonempty (J ≅ Y) := by
  obtain ⟨hl,hmul⟩ := quaternionic_standard_lowest_once
    s m δ k x hδ hk hm
  have hA := quaternionicCompactProductAlgebraicPointsSeparate (s+m) s
  obtain ⟨J,hJ,hsub,hocc⟩ := (S).simple_subquotient_of_occurs hA δ hl.1
  refine ⟨J,hJ,hsub,hocc,fun Y hY hy ho ↦ ?_⟩
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    hA (quaternionicCompact_isLinearlyReductive (s+m) s) hJ hY hsub hy
    δ.action δ.simple.2 hocc ho hmul

end ClassicalFPP.SectionFive
