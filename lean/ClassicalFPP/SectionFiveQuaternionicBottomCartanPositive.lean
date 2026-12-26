import ClassicalFPP.SectionFiveQuaternionicContentCartanProjection
import ClassicalFPP.SectionFiveQuaternionicContentCartanTangent
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData

/-! The Cartan and positive-root assertions for the quaternionic content parabolic. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "E" => originalQuaternionicCartanEquiv p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀

/-- The compatible positive element, viewed in the original compact Cartan. -/
def quaternionicContentPositiveCompactElement : T :=
  (E).symm (Q).C.positiveElement

theorem quaternionicContentPositiveCompactElement_include :
    (E) (quaternionicContentPositiveCompactElement α β hα hβ i₀) =
      (Q).C.positiveElement :=
  (E).apply_symm_apply _

theorem quaternionicContentBottomCartan_grading_eq :
    (E) (originalQuaternionicCompactContentParameter p q α β) = (Q).grading := by
  change (E) ((E).symm _) = _
  exact (E).apply_symm_apply _

theorem quaternionicContentBottomCartan_regular
    (γ : (Q).C.h.root) :
    (γ.1 ((E) (quaternionicContentPositiveCompactElement α β hα hβ i₀))).re ≠ 0 := by
  rw [quaternionicContentPositiveCompactElement_include]
  exact (Q).C.regular γ

theorem quaternionicContentBottomCartan_positive_full
    (γ : (Q).C.h.root) :
    (Q).C.rootBase.IsPos γ ↔
      0 < (γ.1 ((E) (quaternionicContentPositiveCompactElement α β hα hβ i₀))).re := by
  rw [quaternionicContentPositiveCompactElement_include]
  exact (Q).C.rootBase_isPos_iff γ

theorem quaternionicContentBottomCartan_positive_compact
    (γ : (originalQuaternionicCompactWeightData p q).h.root) :
    0 < (γ.1 (quaternionicContentPositiveCompactElement α β hα hβ i₀)).re ↔
      0 < (γ.1 (originalQuaternionicCompactWeightData p q).positiveElement).re :=
  quaternionicContentCompatiblePositiveCartan_compact_positive_iff α β hα hβ γ

end ClassicalFPP.SectionFive
