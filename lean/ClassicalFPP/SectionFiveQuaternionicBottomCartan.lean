import ClassicalFPP.SectionFiveQuaternionicContentSectionFourEmbedding
import ClassicalFPP.SectionFiveQuaternionicBottomCartanForm

/-! The bottom-layer Cartan for the original quaternionic content parabolic. -/

noncomputable section

set_option maxHeartbeats 600000
set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private local instance (p q : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square (Fin p) (Fin q))

private local instance (p q : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification

private local instance (p q : ℕ) : IsKilling ℂ (originalQuaternionicSymplecticCartanPair p q).k :=
  originalQuaternionicCompact_isKilling p q

/-- The actual quaternionic content centralizer supplies the bottom-layer Cartan. -/
def quaternionicContentBottomLayerCartan
    {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q) :
    BottomLayerCartan (originalQuaternionicCompactWeightData p q)
      (quaternionicContentProperParabolic α β hα hβ i₀) := by
  let := quaternionicContentCompactLeviCoordinate_isDomain α β hα hβ
  exact quaternionicContentBottomLayerCartan_of_quotient α β hα hβ i₀
    (quaternionicContentCompactLeviCoordinate_connected α β hα hβ)

end ClassicalFPP.SectionFive
