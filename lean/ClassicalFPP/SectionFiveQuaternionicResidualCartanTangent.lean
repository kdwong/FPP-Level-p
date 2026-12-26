import ClassicalFPP.SectionFiveQuaternionicResidualProperParabolic
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.CompactCartanTangentLift

/-! The original compact Cartan lifts to the actual cutoff centralizer. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i : Fin p ⊕ Fin q) (hi : 2 * zeroLength α + 1 < Sum.elim (site α) (site β) i)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "B" => quaternionicResidualCompactLeviCoordinateAlgebra α β
local notation "Q" => quaternionicResidualProperParabolic α β hα hβ i hi

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The original compact Cartan has a linear lift to the tangent algebra
of the actual cutoff centralizer. No reducedness hypothesis is needed. -/
theorem exists_quaternionicResidualCartanTangent :
    ∃ j : T →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B,
      ∀ t : T, ((Q).leviPair.inclusion (j t) : G) = ((t.val : (P).k) : G) := by
  exact (Q).exists_linear_compactLeviTangent
    (quaternionicCompactProductAlgebraicPointsSeparate p q) T
    (fun t ↦ (Q).cartan_le_levi (originalQuaternionicCartanEquiv p q t).property)

def quaternionicResidualCartanTangent : T →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B :=
  (exists_quaternionicResidualCartanTangent α β hα hβ i hi).choose

theorem quaternionicResidualCartanTangent_eq (t : T) :
    ((Q).leviPair.inclusion (quaternionicResidualCartanTangent α β hα hβ i hi t) : G) =
      ((t.val : (P).k) : G) :=
  (exists_quaternionicResidualCartanTangent α β hα hβ i hi).choose_spec t

end ClassicalFPP.SectionFive
