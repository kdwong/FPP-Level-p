import ClassicalFPP.SectionFiveQuaternionicBottomCartanAssembly
import ClassicalFPP.SectionFiveQuaternionicInvariantForm

/-! The normalized full-Cartan form in the quaternionic bottom-layer Cartan. -/

noncomputable section

set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q
variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "B" => quaternionicContentCompactLeviCoordinateAlgebra α β
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀

/-- The original quaternionic bottom-layer Cartan, conditional only on
the reducedness and connectedness of the compact content-centralizer quotient. -/
def quaternionicContentBottomLayerCartan_of_quotient
    [IsReduced B]
    (hConnected : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    BottomLayerCartan D Q :=
  quaternionicContentBottomLayerCartan_of_remaining α β hα hβ i₀
    hConnected (originalQuaternionicFullInvariantForm p q i₀)
    (by
      intro μ ν hμ _hν
      change originalQuaternionicCompactCoordinateForm p q μ ν = _
      exact originalQuaternionicFullInvariantForm_agrees p q i₀ μ ν hμ)

end ClassicalFPP.SectionFive
