import ClassicalFPP.SectionFiveTotalWeightParity
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import ClassicalFPP.SectionFiveQuaternionicRowWeight
import ClassicalFPP.SectionFiveQuaternionicProductConnected
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.LieIrreduciblePullbackEquiv
import ClassicalFPP.ProductRationalTensorDifferential
import ClassicalFPP.RationalCompactGKModule

/-! Total-weight parity in the original quaternionic compact type. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

/-- The original compact Cartan element with every coordinate equal to one
in each of its two prescribed symplectic factors. -/
def originalQuaternionicTotalCartan : originalQuaternionicCompactCartan p q :=
  (originalQuaternionicCompactCartanEquiv p q).symm
    (minusculeDiagonal (fun _ : Fin p ↦ (1 : ℂ)),
      minusculeDiagonal (fun _ : Fin q ↦ (1 : ℂ)))

theorem originalQuaternionicRowWeight_total (α : Weight p) (β : Weight q) :
    originalQuaternionicRowWeight p q α β (originalQuaternionicTotalCartan p q) =
      ((∑ i, α i) + (∑ j, β j) : ℕ) := by
  let w₁ : Module.Dual ℂ (minusculeCartan (I := Fin p)) :=
    minusculeRowWeight (fun i ↦ (α i : ℂ))
  let w₂ : Module.Dual ℂ (minusculeCartan (I := Fin q)) :=
    minusculeRowWeight (fun i ↦ (β i : ℂ))
  let e := originalQuaternionicCompactCartanEquiv p q
  let H₁ := minusculeDiagonal (fun _ : Fin p ↦ (1 : ℂ))
  let H₂ := minusculeDiagonal (fun _ : Fin q ↦ (1 : ℂ))
  have he : e (originalQuaternionicTotalCartan p q) = (H₁, H₂) :=
    e.apply_symm_apply (H₁, H₂)
  exact (originalQuaternionicCompactWeightEquiv_apply p q w₁ w₂
    (originalQuaternionicTotalCartan p q)).trans
    ((congrArg (fun z : minusculeCartan (I := Fin p) × minusculeCartan (I := Fin q) ↦
      w₁ z.1 + w₂ z.2) he).trans (by
        simp only [w₁, w₂, H₁, H₂, minusculeRowWeight_diagonal,
          mul_one, Nat.cast_add, Nat.cast_sum]))


end ClassicalFPP.SectionFive
