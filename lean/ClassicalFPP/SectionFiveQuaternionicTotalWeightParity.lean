import AlgebraicFPP.Symplectic.QuaternionicPair
import ClassicalFPP.SectionFiveQuaternionicTotalCartan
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

/-- An actual integral total Cartan weight in an original compact type
has the parity of the sum of its two prescribed highest rows. No rational
product identification or parity assumption is supplied. -/
theorem originalQuaternionicCompactType_total_weight_parity
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
    (α : Weight p) (β : Weight q)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight p q α β))
    (a : ℕ) (w : Fin δ.dim → ℂ) (hw : w ≠ 0)
    (hweight : compactRationalLieAction P δ.action
      (originalQuaternionicTotalCartan p q).val w = (a : ℂ) • w) :
    a % 2 = ((∑ i, α i) + (∑ j, β j)) % 2 := by
  let := δ.action
  let C := (P).compactTypeGKModule (quaternionicCompactProductAlgebraicPointsSeparate p q) δ
  let U : Type := C.V
  let b : (P).k →ₗ⁅ℂ⁆ Module.End ℂ U := C.action
  let : Nontrivial U := δ.simple.1
  let : LieRingModule (P).k U := LieRingModule.compLieHom U b
  let : LieModule ℂ (P).k U := LieModule.compLieHom U b
  let : LieModule.IsIrreducible ℂ (P).k U :=
    (P).compactType_lieIrreducible_of_connected
      (quaternionicCompactProductAlgebraicPointsSeparate p q) C
      (quaternionicCompactProductCoordinate_connected p q)
      ((P).compactTypeGKModule_irreducible
        (quaternionicCompactProductAlgebraicPointsSeparate p q) δ)
  obtain ⟨v, hv, hH, hN⟩ :=
    ((P).compactTypeGKModule_highest_iff
      (quaternionicCompactProductAlgebraicPointsSeparate p q) (D) δ
      (originalQuaternionicRowWeight p q α β)).mp hδ
  have hvH : b (originalQuaternionicTotalCartan p q).val v =
      (((∑ i, α i) + (∑ j, β j) : ℕ) : ℂ) • v := by
    exact (hH (originalQuaternionicTotalCartan p q)).trans
      (congrArg (fun c : ℂ ↦ c • v) (originalQuaternionicRowWeight_total p q α β))
  have hwH : b (originalQuaternionicTotalCartan p q).val w = (a : ℂ) • w := hweight
  let e : (P).k ≃ₗ⁅ℂ⁆ (LieAlgebra.Symplectic.sp (Fin p) ℂ ×
      LieAlgebra.Symplectic.sp (Fin q) ℂ) := originalQuaternionicCompactLieEquiv p q
  let H₁ := minusculeDiagonal (fun _ : Fin p ↦ (1 : ℂ))
  let H₂ := minusculeDiagonal (fun _ : Fin q ↦ (1 : ℂ))
  have he : e (originalQuaternionicTotalCartan p q).val = (H₁.val, H₂.val) :=
    congrArg (fun t : minusculeCartan (I := Fin p) × minusculeCartan (I := Fin q) ↦
      (t.1.val, t.2.val))
      ((originalQuaternionicCompactCartanEquiv p q).apply_symm_apply (H₁, H₂))
  have he' : e.symm (H₁.val, H₂.val) = (originalQuaternionicTotalCartan p q).val := by
    exact (congrArg e.symm he).symm.trans
      (e.symm_apply_apply (originalQuaternionicTotalCartan p q).val)
  have hi := lieIrreducible_pullback_equiv (M := U) e.symm
  let f := b.comp e.symm.toLieHom
  let : LieRingModule
      (LieAlgebra.Symplectic.sp (Fin p) ℂ × LieAlgebra.Symplectic.sp (Fin q) ℂ) U :=
    LieRingModule.compLieHom U f
  let : LieModule ℂ
      (LieAlgebra.Symplectic.sp (Fin p) ℂ × LieAlgebra.Symplectic.sp (Fin q) ℂ) U :=
    LieModule.compLieHom U f
  let : LieModule.IsIrreducible ℂ
      (LieAlgebra.Symplectic.sp (Fin p) ℂ × LieAlgebra.Symplectic.sp (Fin q) ℂ) U := hi
  have hbf : f (H₁.val, H₂.val) = b (originalQuaternionicTotalCartan p q).val :=
    congrArg b he'
  have hv' : f (H₁.val, H₂.val) (v : U) =
      (((∑ i, α i) + (∑ j, β j) : ℕ) : ℂ) • (v : U) :=
    (LinearMap.congr_fun hbf (v : U)).trans hvH
  have hw' : f (H₁.val, H₂.val) (w : U) = (a : ℂ) • (w : U) :=
    (LinearMap.congr_fun hbf (w : U)).trans hwH
  exact minuscule_product_integral_weight_parity (V := U) p q
    ((∑ i, α i) + (∑ j, β j)) a (v : U) (w : U) hv hw hv' hw'

end ClassicalFPP.SectionFive
