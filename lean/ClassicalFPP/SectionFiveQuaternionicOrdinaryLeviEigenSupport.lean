import ClassicalFPP.SectionFiveQuaternionicOrdinaryEigenMatrix
import ClassicalFPP.SectionFiveQuaternionicOrdinaryLevi

/-! The full original ordinary Levi in the common split matrix coordinates. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix Matrix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "J" => ((Fin s ⊕ Fin s) ⊕ (Fin m ⊕ Fin m)) ⊕ (Fin s ⊕ Fin s)
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "E" => quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "Q" => quaternionicOrdinaryEigenMatrixCoordinates s m

/-- The whole original ordinary Levi acts by its defining matrices in
the common split eigenframe. -/
def quaternionicResidualOrdinaryLeviEigenMatrix : L →ₗ⁅ℂ⁆ Matrix J J ℂ :=
  (Q).toLieEquiv.toLieHom.comp
    ((LieAlgebra.Symplectic.sp (Fin (s + m) ⊕ Fin s) ℂ).incl.comp
      ((E).toLieHom.comp (L).incl))

/-- Every original Levi element has zero coefficients between unequal
split eigenspaces; no matrix commutation hypothesis is supplied. -/
theorem quaternionicResidualOrdinaryLevi_eigen_support (X : L) (i j : J)
    (hij : quaternionicOrdinarySplitEigenvalues s m d i ≠
      quaternionicOrdinarySplitEigenvalues s m d j) :
    quaternionicResidualOrdinaryLeviEigenMatrix s m d X i j = 0 := by
  have hH : ((E) H).val = (quaternionicResidualSplitElement s m d).val.val := by
    change (quaternionicSymplecticComplexificationMap ε H).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  have hx : ⁅H, (X : G)⁆ = 0 := X.property
  have he : ⁅(E) H, (E) (X : G)⁆ = 0 := by
    rw [← (E).map_lie, hx, map_zero]
  have hm := congrArg Subtype.val he
  change ((E) H).val * ((E) (X : G)).val - ((E) (X : G)).val * ((E) H).val = 0 at hm
  rw [hH] at hm
  have hc : Commute ((E) (X : G)).val (quaternionicResidualSplitElement s m d).val.val :=
    (sub_eq_zero.mp hm).symm
  exact quaternionicOrdinarySplitCentralizer_support s m d ((E) (X : G)).val hc i j hij

end ClassicalFPP.SectionFive
