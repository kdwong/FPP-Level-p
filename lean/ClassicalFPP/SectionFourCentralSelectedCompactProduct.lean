import ClassicalFPP.SectionFourZeroFactorTypes
import ClassicalFPP.SectionFourZeroGradeCoordinates
import ClassicalFPP.SectionFourZeroPrescribedWeight
import ClassicalFPP.SectionFourCentralZeroFibreLineWeight

/-! The zero-content factor of the prescribed compact Levi type.
Only finite-dimensional compact representations are decomposed here. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n s j b : ℕ} (mu : Fin n → ℤ) (hmu : Antitone mu)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
  (hc : signedContent mu ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n mu hmu hc))

local notation "c" => signedContent mu
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "p" => (nonzeroContentIndexSet c).card
local notation "c₁" => c ∘ (e).symm ∘ Sum.inl
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A₁" => compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Phi" => zeroContentProductComplexHopfEquiv c

include hlen hform

/-- The specified compact Levi type has an actual rational tensor
decomposition. Its zero-content factor has highest weight (1^j,0^b).
No decomposition or Hermitian form on an infinite-dimensional Levi
representation is required. -/
theorem centralSelectedCompact_zeroFactor
    (theta : LeviCompactType (ℂ ⊗[ℝ] A₀)) (xi : C.Weight)
    (htheta : C.IsLeviHighestWeight theta xi)
    (hshift : originalNativeCompactWeight n (fun i ↦ (mu i : ℂ)) =
      xi + C.noncompactShift) :
    ∃ (tau : CompactType A₁) (sigma : CompactType A₂)
      (F : ((Fin tau.dim → ℂ) ⊗[ℂ] (Fin sigma.dim → ℂ)) →ₗ[ℂ]
        (Fin theta.dim → ℂ)),
      Function.Bijective F ∧
      (TensorProduct.map F LinearMap.id).comp
        (transportedProductRationalTensor tau.action sigma.action
          (Phi).symm.toBialgHom).coact = theta.action.coact.comp F ∧
      (originalNativeCompactWeightData r).IsHighestWeight
        (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) sigma)
        (originalNativeCompactWeight r
          (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))) := by
  let thetac : CompactType A₀ := ⟨theta.dim, theta.action, theta.simple⟩
  obtain ⟨tau, sigma, _, F, hF, hco⟩ :=
    originalCompactType_product_decomposition (Phi)
      (compactLeviRealPointHom p (c₁)) (compactLeviRealPointHom r (c₂))
      (compactLeviRealPointHom_separating p (c₁))
      (compactLeviRealPointHom_separating r (c₂)) thetac
  obtain ⟨v, hv⟩ :=
    originalContentCartan_native_matrix_of_highest n mu hmu hc C theta xi htheta
  obtain ⟨w, hw⟩ := originalCompactProduct_spectator_highest c (e) (Phi)
    (zeroContentProductComplexHopfEquiv_matrix c)
    (fun i k hik ↦ zeroContentProductAxes_abs_disjoint c i k (congrArg abs hik))
    (zeroContentProductAxes_zero_mono c) tau sigma thetac
    (originalNativeCompactWeightCoordinates n xi) F hF hco v hv
  have hhighest := zeroGradeCompact_highest_of_native (c₂)
    (zeroContentProductAxes_zero_grading c) sigma
    (originalNativeCompactWeightCoordinates n xi ∘ (e).symm ∘ Sum.inr) w hw
  have hrow : originalNativeCompactWeightCoordinates n xi ∘ (e).symm ∘ Sum.inr =
      (fun i : Fin r ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ)) := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, zeroContentProductAxes_zero,
      originalContent_zero_prescribed_coordinates n mu hmu hc C xi hshift i,
      (central_normal_zero_fibre_line_weight mu hlen hform).2 i |>.2]
  exact ⟨tau, sigma, F, hF, hco,
    Eq.mp (congrArg (fun alpha ↦ (originalNativeCompactWeightData r).IsHighestWeight
      (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) sigma)
      (originalNativeCompactWeight r alpha)) hrow) hhighest⟩

end ClassicalFPP.SectionFour
