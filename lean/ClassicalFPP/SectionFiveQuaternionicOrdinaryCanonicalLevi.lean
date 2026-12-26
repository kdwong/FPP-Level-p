import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLie
import ClassicalFPP.SectionFiveQuaternionicOrdinaryLevi
import ClassicalFPP.ElementCentralizerLieEquiv

/-! The entire actual ordinary Levi as the centralizer of its standard split diagonal. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates s m
local notation "E" => quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)
local notation "Q" => quaternionicOrdinaryCanonicalLieEquiv s m
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d

/-- The standard symplectic split element, with its prescribed residual
zero block and signed two-dimensional line blocks. -/
def quaternionicOrdinaryCanonicalSplitLieElement : Symplectic.sp A ℂ :=
  (Q) (quaternionicResidualSplitElement s m d).val

private theorem original_split_image :
    (E).trans (Q) H = quaternionicOrdinaryCanonicalSplitLieElement s m d := by
  change (Q) ((E) H) = (Q) (quaternionicResidualSplitElement s m d).val
  apply congrArg (fun X : Symplectic.sp O ℂ ↦ (Q) X)
  change quaternionicSymplecticComplexificationMap ε H = _
  rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]

/-- The entire original ordinary Levi is identified with the centralizer
of the standard split diagonal. This is the restriction of the original
complexification followed by the prescribed symplectic coordinate equivalence. -/
def quaternionicResidualOrdinaryLeviCanonicalEquiv :
    quaternionicResidualOrdinaryLevi s m d ≃ₗ⁅ℂ⁆
      OrdinaryInduction.SRV.elementCentralizer
        (quaternionicOrdinaryCanonicalSplitLieElement s m d) :=
  (OrdinaryInduction.SRV.elementCentralizerEquiv ((E).trans (Q)) H).trans
    (LieEquiv.ofEq _ _ (by rw [original_split_image s m d]))

/-- The Levi equivalence uses precisely the canonical defining coordinates,
on every element of the actual Levi and every original defining vector. -/
theorem quaternionicResidualOrdinaryLeviCanonicalEquiv_action
    (X : quaternionicResidualOrdinaryLevi s m d) (v : O ⊕ O → ℂ) :
    (F) (((E) X.val).val.mulVec v) =
      (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X).val.val.mulVec ((F) v) := by
  exact quaternionicOrdinaryCanonicalLieEquiv_action s m ((E) X.val) v

/-- In these coordinates the full original Levi centralizes the exact
signed diagonal, without any additional commutation hypothesis. -/
theorem quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes
    (X : quaternionicResidualOrdinaryLevi s m d) :
    Commute (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X).val.val
      (Matrix.diagonal (fun i ↦
        (quaternionicOrdinaryCanonicalSplitEigenvalues s m d i : ℂ))) := by
  let Y := quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X
  have h := congrArg Subtype.val
    (show ⁅quaternionicOrdinaryCanonicalSplitLieElement s m d, Y.val⁆ = 0 from Y.property)
  change (quaternionicOrdinaryCanonicalSplitLieElement s m d).val * Y.val.val -
    Y.val.val * (quaternionicOrdinaryCanonicalSplitLieElement s m d).val = 0 at h
  have hd := quaternionicOrdinaryCanonicalLieEquiv_split s m d
  change (quaternionicOrdinaryCanonicalSplitLieElement s m d).val = _ at hd
  rw [hd] at h
  exact (sub_eq_zero.mp h).symm

end ClassicalFPP.SectionFive
