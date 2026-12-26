import ClassicalFPP.SectionFiveQuaternionicCompactCartanComparison

/-! The compact projection of the full quaternionic Cartan. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "h" => quaternionicFullCartan ε hε

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

theorem originalQuaternionicFullCartan_theta_fixed (T : h) :
    (P).theta.toLinearMap.baseChange ℂ T.val = T.val := by
  change complexificationLieEquiv (P).theta T.val = T.val
  exact (cartan_compact_iff_theta_fixed (P) T.val).mp
    (quaternionicFullCartan_le_compact p q T.property)

theorem originalQuaternionicCartanEquiv_project_eq (T : h) :
    ((((originalQuaternionicCartanEquiv p q).symm T).val : (P).k) : G) =
      (1 / 2 : ℂ) • (T.val + (P).theta.toLinearMap.baseChange ℂ T.val) := by
  rw [originalQuaternionicCartanEquiv_project, originalQuaternionicFullCartan_theta_fixed]
  module

end ClassicalFPP.SectionFive
