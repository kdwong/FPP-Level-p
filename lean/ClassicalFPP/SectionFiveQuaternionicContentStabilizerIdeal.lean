import ClassicalFPP.RationalStabilizerIdeal
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! The original compact adjoint stabilizer equations for the content grading. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "K" => quaternionicCompactProductCoordinateAlgebra p q
local notation "A" => ℂ ⊗[ℝ] K
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ g₀ :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) :=
  isKilling_complexification

/-- The coefficient ideal expressing invariance of the actual content
grading under the original compact adjoint action. -/
def originalQuaternionicContentStabilizerIdeal
    (α : Weight p) (β : Weight q) : Ideal A :=
  rationalStabilizerIdeal (P).adjoint.coact (quaternionicContentGrading α β)

theorem originalQuaternionicContentStabilizerIdeal_le_ker_iff
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (α : Weight p) (β : Weight q) (r : A →ₐ[ℂ] S) :
    originalQuaternionicContentStabilizerIdeal α β ≤ RingHom.ker r.toRingHom ↔
      TensorProduct.map LinearMap.id r.toLinearMap
        ((P).adjoint.coact (quaternionicContentGrading α β)) =
          quaternionicContentGrading α β ⊗ₜ[ℂ] (1 : S) :=
  rationalStabilizerIdeal_le_ker_iff (P).adjoint.coact
    (quaternionicContentGrading α β) r

end ClassicalFPP.SectionFive
