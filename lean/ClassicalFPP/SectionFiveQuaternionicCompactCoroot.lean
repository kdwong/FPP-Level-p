import ClassicalFPP.SectionFiveQuaternionicCompactPositive
import ClassicalFPP.CompactCorootBracket

/-! Canonical coroots in the original quaternionic compact Cartan. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k :=
  originalQuaternionicCompact_isKilling p q

/-- The canonical coroot associated with a root of the original
quaternionic compact Cartan. -/
def originalQuaternionicCompactCoroot (γ : (T).root) : T :=
  IsKilling.coroot γ.1

theorem originalQuaternionicCompactCoroot_normalized (γ : (T).root) :
    γ.1 (originalQuaternionicCompactCoroot p q γ) = 2 := by
  exact IsKilling.root_apply_coroot ((T).isNonZero_coe_root γ)

/-- Each canonical coroot is the bracket of vectors in its positive
and negative root spaces. -/
theorem originalQuaternionicCompactCoroot_bracket (γ : (T).root) :
    ∃ (x : rootSpace T (γ.1 : T → ℂ))
      (y : rootSpace T (fun z ↦ -γ.1 z)),
      ⁅(x : (P).k), (y : (P).k)⁆ =
        (originalQuaternionicCompactCoroot p q γ : (P).k) := by
  exact canonicalCoroot_bracket T γ

end ClassicalFPP.SectionFive
