import ClassicalFPP.SectionFourCoarseParameterShift
import ClassicalFPP.SectionFourCoarseBottomLayer
import ClassicalFPP.SectionFourOriginalNativeParameterCoordinates
import ClassicalFPP.SectionFourPairCharacterInfinitesimalShift

/-! The common central translation on the actual full Levi infinitesimal parameter. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- Full native weight coefficients are the compact restriction coefficients. -/
theorem originalNativeFullWeightBasis_repr_compact (n : ℕ)
    (ψ : Module.Dual ℂ (originalNativeFullCartan n)) (i : Fin n) :
    (originalNativeFullWeightBasis n).repr ψ i =
      originalNativeCompactWeightCoordinates n (ψ.comp (originalNativeCartanEquiv n).toLinearMap) i := by
  simp only [originalNativeFullWeightBasis, Basis.dualBasis_repr, Basis.map_apply]
  rfl

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "C" => coarseContentBottomLayerCartan n μ hμ hc
local notation "s" => signContentGrading (signedContent μ)
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "χ" => coarseDeterminantCharacter n (signedContent μ)
local notation "K" => pairCharacterCartanShift (Q) (χ)
local notation "δ" => coarseUnitaryDelta s
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "σ" => contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ
local notation "E" => contentLocalNativeOrderedProductLieEquiv s 1 zero_lt_one μ hμ
local notation "r" => contentLocalNativeOrderedCartan s 1 zero_lt_one μ hμ

/-- The actual determinant twist and nilradical shift differ by the
common central translation on every original full Cartan coordinate. -/
theorem coarseFullParameter_affine_coordinates (lam : Module.Dual ℂ (Q).C.h) (i : Fin n) :
    (originalNativeFullWeightBasis n).repr (lam + K) i =
      (originalNativeFullWeightBasis n).repr (lam + (Q).rhoU) i + (δ : ℂ) * (s i : ℂ) := by
  let e := (originalNativeCartanEquiv n).toLinearMap
  have hK : (K).comp e = coarseDeterminantCartanWeight n μ hμ hc C := by
    have he := pairCharacterCartanShift_compact C (χ)
    rw [coarseCartan_includeCompact_eq n μ hμ hc C] at he
    exact he
  have hR : coarseRhoUCartanRestriction n μ hμ hc C = (Q).rhoU.comp e := by
    change (Q).rhoU.comp (C).includeCompact = _
    rw [coarseCartan_includeCompact_eq n μ hμ hc C]
    rfl
  let Λ : Module.Dual ℂ (originalNativeCompactCartan n) := (lam + (Q).rhoU).comp e
  have hp : (lam + K).comp e =
      (Λ - coarseRhoUCartanRestriction n μ hμ hc C) + coarseDeterminantCartanWeight n μ hμ hc C := by
    rw [← hK, hR]
    ext H
    change lam (e H) + K (e H) = (lam (e H) + (Q).rhoU (e H) - (Q).rhoU (e H)) + K (e H)
    ring
  calc
    _ = originalNativeCompactWeightCoordinates n ((lam + K).comp e) i :=
      originalNativeFullWeightBasis_repr_compact n (lam + K) i
    _ = originalNativeCompactWeightCoordinates n
        ((Λ - coarseRhoUCartanRestriction n μ hμ hc C) + coarseDeterminantCartanWeight n μ hμ hc C) i :=
      congrArg (fun η ↦ originalNativeCompactWeightCoordinates n η i) hp
    _ = originalNativeCompactWeightCoordinates n Λ i + (δ : ℂ) * (s i : ℂ) :=
      coarseParameter_affine_coordinates n μ hμ hc C Λ i
    _ = _ := congrArg (fun z : ℂ ↦ z + (δ : ℂ) * (s i : ℂ))
      (originalNativeFullWeightBasis_repr_compact n (lam + (Q).rhoU) i).symm

/-- The contragredient sign gives the same translation on both rows
of the actual merged unitary factor, in its genuine height order. -/
theorem coarseFullParameter_matrix_row (lam : Module.Dual ℂ (Q).C.h) (i : Fin m) :
    productMatrixParameterRow (Q) m (E) (r) rfl (lam + K) i =
      (((compactFactorSigns p q ((σ) i) : ℝ) : ℂ)) *
        (originalNativeFullWeightBasis n).repr (lam + (Q).rhoU)
          ((axes).symm (.inl ((σ) i))) + (δ : ℂ) := by
  have hrow := originalNativeOrdered_parameter_row_coordinates s 1 zero_lt_one μ hμ
    (signContentGrading_ne_zero _ hc) (originalCoarseContentGrading_adapted n μ hμ) (lam + K) i
  apply hrow.trans
  rw [coarseFullParameter_affine_coordinates n μ hμ hc]
  have haxis : s ((axes).symm (.inl ((σ) i))) = compactFactorSigns p q ((σ) i) :=
    congrFun (contentLocalProductAxes_factor_grading s 1 zero_lt_one) ((σ) i)
  rw [haxis]
  have hsquare : ((compactFactorSigns p q ((σ) i) : ℂ)) *
      ((compactFactorSigns p q ((σ) i) : ℂ)) = 1 := by
    exact_mod_cast compactFactorSigns_square p q ((σ) i)
  calc
    _ = ((compactFactorSigns p q ((σ) i) : ℂ)) *
        (originalNativeFullWeightBasis n).repr (lam + (Q).rhoU) ((axes).symm (.inl ((σ) i))) +
          (δ : ℂ) * (((compactFactorSigns p q ((σ) i) : ℂ)) *
            ((compactFactorSigns p q ((σ) i) : ℂ))) := by ring
    _ = _ := by rw [hsquare, mul_one]

end ClassicalFPP.SectionFour
