import ClassicalFPP.SectionFiveQuaternionicFullRootCoordinates

/-! The normalized invariant form on the actual original quaternionic full Cartan. -/

noncomputable section

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The full type-C invariant form normalized by the coordinate basis. -/
def originalQuaternionicFullInvariantForm (i₀ : Idx) :
    (IsKilling.rootSystem H).InvariantForm :=
  SectionFour.normalizedSymplecticInvariantForm
    (IsKilling.rootSystem H) (IsKilling.rootSystem H).toInvariantForm
    (originalQuaternionicFullWeightBasis p q)
    (originalQuaternionicFull_rootSystem_range p q) i₀

/-- On real compact weights, the normalized full form agrees with the
explicit coordinate Hermitian form. -/
theorem originalQuaternionicFullInvariantForm_agrees (i₀ : Idx)
    (μ ν : Module.Dual ℂ T)
    (hμ : ∀ T₀ : T, ∀ Y : (P).kReal,
      (((T₀ : T).val : (P).k) : G) =
        Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ T₀).im = 0) :
    originalQuaternionicCompactCoordinateForm p q μ ν =
      ((originalQuaternionicFullInvariantForm p q i₀).form
        (μ.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap)
        (ν.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap)).re :=
  originalQuaternionicCompactCoordinateForm_agrees_real p q
    (originalQuaternionicFull_rootSystem_range p q) i₀ μ ν hμ

end ClassicalFPP.SectionFive
