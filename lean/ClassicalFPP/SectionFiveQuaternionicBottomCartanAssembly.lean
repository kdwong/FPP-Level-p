import ClassicalFPP.SectionFiveQuaternionicBottomCartanPositive
import ClassicalFPP.SectionFiveQuaternionicProductConnected
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType

/-! The proved fields of the original quaternionic content bottom-layer Cartan. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "E" => originalQuaternionicCartanEquiv p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "B" => quaternionicContentCompactLeviCoordinateAlgebra α β

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The original bottom-layer Cartan, conditional precisely on the remaining
quotient geometry and invariant-form agreement. -/
def quaternionicContentBottomLayerCartan_of_remaining
    [IsReduced B]
    (hConnected : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (form : (Q).C.rootSystem.InvariantForm)
    (hForm : ∀ μ ν : Module.Dual ℂ (D).h,
      (∀ T : (D).h, ∀ Y : (P).kReal,
        ((T : (P).k) : G) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ T).im = 0) →
      (∀ T : (D).h, ∀ Y : (P).kReal,
        ((T : (P).k) : G) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (ν T).im = 0) →
      (D).weightForm μ ν =
        (form.form (μ.comp (E).symm.toLinearMap)
          (ν.comp (E).symm.toLinearMap)).re) :
    BottomLayerCartan (D) (Q) where
  ambientPoints := quaternionicCompactProductAlgebraicPointsSeparate p q
  leviPoints := quaternionicContentCompactLevi_points_of_reduced α β
  ambientConnected := quaternionicCompactProductCoordinate_connected p q
  leviConnected := hConnected
  realAdjoint := originalQuaternionicSymplecticCartanPair_real p q
  includeCompact := (E).toLinearMap
  include_eq := originalQuaternionicCartanEquiv_include p q
  projectCompact := (E).symm.toLinearMap
  project_eq := originalQuaternionicCartanEquiv_project_eq p q
  tangent := quaternionicContentCartanTangent α β hα hβ i₀
  tangent_eq := quaternionicContentCartanTangent_eq α β hα hβ i₀
  compactGrading := originalQuaternionicCompactContentParameter p q α β
  grading_eq := quaternionicContentBottomCartan_grading_eq α β hα hβ i₀
  positiveElement := quaternionicContentPositiveCompactElement α β hα hβ i₀
  regular := fun γ _ ↦ quaternionicContentBottomCartan_regular α β hα hβ i₀ γ
  positive_full := fun γ _ ↦ quaternionicContentBottomCartan_positive_full α β hα hβ i₀ γ
  positive_compact := quaternionicContentBottomCartan_positive_compact α β hα hβ i₀
  form := form
  form_agrees := hForm

end ClassicalFPP.SectionFive
