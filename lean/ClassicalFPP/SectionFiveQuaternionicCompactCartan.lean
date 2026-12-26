import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.SectionFiveMinusculeWeights
import ClassicalFPP.ProductCompactCartan
import ClassicalFPP.ProductComplexKilling

/-! The original quaternionic compact Cartan as a product of symplectic Cartans. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "spP" => LieAlgebra.Symplectic.sp (Fin p) ℂ
local notation "spQ" => LieAlgebra.Symplectic.sp (Fin q) ℂ

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The compact Lie algebra of the original quaternionic Cartan pair is
the product of the complex symplectic Lie algebras of its two factors. -/
def originalQuaternionicCompactLieEquiv : (P).k ≃ₗ⁅ℂ⁆ (spP × spQ) :=
  (compactTangentEquiv P).symm.trans (quaternionicCompactProductDefiningLieEquiv p q)

/-- The original quaternionic compact Lie algebra has nondegenerate
Killing form. -/
theorem originalQuaternionicCompact_isKilling : IsKilling ℂ (P).k := by
  letI : IsKilling ℂ (spP × spQ) := isKilling_complexProd
  exact (originalQuaternionicCompactLieEquiv p q).symm.isKilling

/-- The Cartan subalgebra of the original quaternionic compact Lie algebra
whose coordinates are the two standard symplectic diagonal Cartans. -/
def originalQuaternionicCompactCartan : LieSubalgebra ℂ (P).k :=
  (productSubalgebra (minusculeCartan (I := Fin p))
    (minusculeCartan (I := Fin q))).comap
      (originalQuaternionicCompactLieEquiv p q).toLieHom

instance originalQuaternionicCompactCartan_isCartan :
    (originalQuaternionicCompactCartan p q).IsCartanSubalgebra := by
  letI : (productSubalgebra (minusculeCartan (I := Fin p))
      (minusculeCartan (I := Fin q))).IsCartanSubalgebra :=
    productSubalgebra_isCartan _ _
  exact cartan_comap_isCartan (originalQuaternionicCompactLieEquiv p q) _

/-- The chosen compact Cartan is equivalent to the product of the two
standard symplectic diagonal Cartans. -/
def originalQuaternionicCompactCartanEquiv :
    originalQuaternionicCompactCartan p q ≃ₗ⁅ℂ⁆
      (minusculeCartan (I := Fin p) × minusculeCartan (I := Fin q)) :=
  (cartanComapEquiv (originalQuaternionicCompactLieEquiv p q) _).trans
    (productSubalgebraEquiv (minusculeCartan (I := Fin p))
      (minusculeCartan (I := Fin q)))

/-- The standard diagonal coordinates on the chosen compact Cartan. -/
def originalQuaternionicCompactCartanCoordinates :
    originalQuaternionicCompactCartan p q ≃ₗ[ℂ]
      ((Fin p → ℂ) × (Fin q → ℂ)) :=
  (originalQuaternionicCompactCartanEquiv p q).toLinearEquiv.trans
    ((minusculeCartanEquiv (I := Fin p)).prodCongr
      (minusculeCartanEquiv (I := Fin q)))

end ClassicalFPP.SectionFive
