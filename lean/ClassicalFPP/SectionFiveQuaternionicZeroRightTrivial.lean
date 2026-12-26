import ClassicalFPP.SectionFiveQuaternionicOrdinarySourceHighestAllRanks

/-! The original zero-highest compact type when the right factor has rank zero. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (a : ℕ)
local notation "ε" => signaturePlaneSign (Fin a) (Fin 0)
local notation "P" => originalQuaternionicSymplecticCartanPair a 0
local notation "D" => originalQuaternionicCompactWeightData a 0
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling a 0
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

/-- The original zero-highest compact type is rationally trivial,
including rank zero on both factors. -/
theorem originalQuaternionic_zero_right_trivial
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a 0))
    (hδ : (D).IsHighestWeight δ 0) :
    ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] ℂ,
      ∀ (p : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a 0) →ₐ[ℂ] ℂ)
        (v : Fin δ.dim → ℂ), E (atPoint p δ.action v) = E v :=
  (P).compactType_zero_highest_trivial
    (quaternionicCompactProductAlgebraicPointsSeparate a 0)
    (quaternionicCompactProductCoordinate_connected a 0) D δ hδ

end ClassicalFPP.SectionFive
