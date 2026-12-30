import AlgebraicFPP.Symplectic.QuaternionicLowestMember
import AlgebraicFPP.Symplectic.QuaternionicCommonConstituent
import AlgebraicFPP.Symplectic.QuaternionicChamberSelection

/-! Chamber independence of the selected subquotient in (12). -/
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

/-- A simple subquotient containing the prescribed lowest type in
one chamber occurs in every chamber and in the original induction. -/
theorem canonical_chamber_member (hKS : QuaternionicStandardIntertwinersStatement.{0})
    (hx : ∀ i, 0 ≤ x i) (hk : Antitone k) (hm : ∀ i, k i ≤ 2 * m + 1)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s 0 k))
    (a : QuaternionicOrdinaryChamber s)
    (J : Representations.{0} (P).pairCoordinates)
    (hi : J.IsIrreducible) (hs : Representations.IsSubquotient J (quaternionicChamberStandardModule s m k x a))
    (ho : δ.Occurs J.coaction) :
    J.IsSubquotient (S) ∧ (∀ b, J.IsSubquotient (quaternionicChamberStandardModule s m k x b)) ∧
    ∀ Y : Representations.{0} (P).pairCoordinates, Y.IsIrreducible →
      Y.IsSubquotient (S) → δ.Occurs Y.coaction → Nonempty (J ≅ Y) := by
  have hall : ∀ b, J.IsSubquotient (quaternionicChamberStandardModule s m k x b) := by
    cases s with
    | zero =>
      intro b
      have hab : a = b := by
        apply Prod.ext
        · apply Equiv.ext
          intro i
          exact Fin.elim0 i
        funext i
        exact Fin.elim0 i
      exact hab ▸ hs
    | succ n =>
      obtain ⟨I,hI,hδI,hsub⟩ := common_chamber_constituent n m hKS k x hx δ
        (fun b ↦ (chamber_lowest_once (n+1) m k x hKS δ
          (quaternionic_standard_lowest_once
            (n+1) m δ k x hδ hk hm) b).1)
      obtain ⟨e⟩ := (chamber_selection_unique (n+1) m k x hKS hk hm δ hδ a I hI
        (hsub a) hδI).2 J hi hs ho
      exact fun b ↦ (hsub b).transport_target e
  have hS : J.IsSubquotient (S) := by
    rw [← identity_chamber_standard s m k x]
    exact hall _
  refine ⟨hS,hall,fun Y hY hy hyδ ↦ ?_⟩
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    (quaternionicCompactProductAlgebraicPointsSeparate (s+m) s)
    (quaternionicCompact_isLinearlyReductive (s+m) s) hi hY hS hy
    δ.action δ.simple.2 ho hyδ
    (quaternionic_standard_lowest_once s m δ k x hδ hk hm).2

end ClassicalFPP.SectionFive
