import ClassicalFPP.SectionFourZeroFactorTypes
import ClassicalFPP.SectionFourZeroGradeCoordinates
import ClassicalFPP.SectionFourZeroInverseHighestType
import ClassicalFPP.SectionFourGradedProductHighest
import ClassicalFPP.SectionFourGradedCompactRho
import ClassicalFPP.SectionFourOrderedProductHighest
import ClassicalFPP.SectionFourProductTypeOccurrence
import ClassicalFPP.SectionFourProductWeightCost
import ClassicalFPP.SectionFourOriginalLeviCompactRho

/-! Lowest compact types of the actual residual zero-content factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private theorem nativeCompact_lowest_of_norm_comparisons
    (m : ℕ) {T : Type} [AddCommGroup T] [Module ℂ T]
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra m) T)
    (τ : CompactType (compactSymplecticCoordinateAlgebra m))
    (ζ : Module.Dual ℂ (originalNativeCompactWeightData m).h)
    (ho : τ.Occurs d) (hh : (originalNativeCompactWeightData m).IsHighestWeight τ ζ)
    (hb : ∀ (σ : CompactType (compactSymplecticCoordinateAlgebra m)) η,
      σ.Occurs d → (originalNativeCompactWeightData m).IsHighestWeight σ η →
      (originalNativeCompactWeightData m).weightForm (ζ + 2 • (originalNativeCompactWeightData m).rho)
        (ζ + 2 • (originalNativeCompactWeightData m).rho) ≤
      (originalNativeCompactWeightData m).weightForm (η + 2 • (originalNativeCompactWeightData m).rho)
        (η + 2 • (originalNativeCompactWeightData m).rho)) :
    (originalNativeCompactWeightData m).IsLowest d τ := ⟨ho, ζ, hh, hb⟩

section AdaptedGrading

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ c hc hadapt))
local notation "e" => zeroContentProductAxes c
local notation "p" => (nonzeroContentIndexSet c).card
local notation "r" => (contentLevelIndexSet c 0).card
local notation "c₁" => c ∘ (e).symm ∘ Sum.inl
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A₁" => compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Φ" => zeroContentProductComplexHopfEquiv c
local notation "f₀" => zeroGradeCoordinateEquiv (c₂) (zeroContentProductAxes_zero_grading c)
local notation "D₀" => originalNativeCompactWeightData r

/-- The specified factor of an actual lowest Levi type is lowest, using
the other factor as a fixed compact type in the norm comparison. -/
theorem originalAdapted_zeroFactor_lowest_of_factors
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (M : Representations.{0} (originalAdaptedGradingParabolic n μ hμ c hc hadapt).leviPair)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule («C» := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (Φ).toBialgHom.toCoalgHom M.coaction
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) M.V)
    (hE : Function.Bijective E)
    (θ : LeviCompactType (ℂ ⊗[ℝ] A₀)) (ξ : C.Weight)
    (hlow : C.IsLeviLowest M θ ξ)
    (τ : CompactType A₁) (σ : CompactType A₂) (hτ : τ.Occurs d₁) (hσ : σ.Occurs d₂)
    (u : Fin τ.dim → ℂ) (w : Fin σ.dim → ℂ)
    (hu : OriginalNativeMatrixHighestVector (c₁) τ.action
      (originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inl) u)
    (hw : OriginalNativeMatrixHighestVector (c₂) σ.action
      (originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inr) w) :
    (D₀).IsLowest (corestrictRationalComodule (f₀).toBialgHom.toCoalgHom d₂)
      (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) σ) ∧
    (D₀).IsHighestWeight (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) σ)
      (originalNativeCompactWeight r
        (originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inr)) := by
  let α : Fin p → ℂ := originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inl
  let β : Fin r → ℂ := originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inr
  let ζ : Module.Dual ℂ (D₀).h := originalNativeCompactWeight r β
  have hσhighest := zeroGradeCompact_highest_of_native (c₂)
    (zeroContentProductAxes_zero_grading c) σ β w hw
  refine ⟨?_, hσhighest⟩
  refine nativeCompact_lowest_of_norm_comparisons r
    (corestrictRationalComodule («C» := ℂ ⊗[ℝ] A₂)
      (D := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) (f₀).toBialgHom.toCoalgHom d₂)
    (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) σ) ζ
    ((zeroGradeCompactType_occurs (c₂) (zeroContentProductAxes_zero_grading c) d₂ σ).mpr hσ)
    hσhighest ?_
  intro δ η hδ hη
  let η₀ : Module.Dual ℂ (originalNativeCompactCartan r) := η
  have hinverse := zeroGrade_inverse_highest_type (W := W) r (c₂)
    (zeroContentProductAxes_zero_grading c) d₂ δ η₀ hδ hη
  obtain ⟨δs, hδs, v, hv⟩ := hinverse
  let γ : Fin n → ℂ := Sum.elim α (originalNativeCompactWeightCoordinates r η₀) ∘ (e)
  let ηn : C.Weight := originalNativeCompactWeight n γ
  have hleft (i : Fin p) : originalNativeCompactWeightCoordinates n ηn ((e).symm (.inl i)) = α i :=
    (congrFun (originalNativeCompactWeight_coordinates n γ) ((e).symm (.inl i))).trans
      (by simp only [γ, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl])
  have hright (j : Fin r) : originalNativeCompactWeightCoordinates n ηn ((e).symm (.inr j)) =
      originalNativeCompactWeightCoordinates r η₀ j :=
    (congrFun (originalNativeCompactWeight_coordinates n γ) ((e).symm (.inr j))).trans
      (by simp only [γ, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr])
  have hproduct := originalCompactType_product_occurrence
    (U := U) (W := W) (V := M.V) (Φ)
    (compactLeviRealPointHom p (c₁)) (compactLeviRealPointHom r (c₂))
    (compactLeviRealPointHom_separating p (c₁)) (compactLeviRealPointHom_separating r (c₂))
    d₁ d₂ M.coaction E hE τ δs hτ hδs
  obtain ⟨θ', ho, F, hF, hco⟩ := hproduct
  let θL : LeviCompactType (ℂ ⊗[ℝ] A₀) := ⟨θ'.dim, θ'.action, θ'.simple⟩
  have hh : C.IsLeviHighestWeight θL ηn := by
    apply originalAdaptedCartan_product_highest n μ hμ c hc hadapt C («p» := p) (q := 0) («r» := r)
      (e) (Φ).symm.toBialgHom ?_ ?_ (zeroContentProductAxes_zero_mono c).monotone
      ?_ ?_ τ δs θL ηn α (originalNativeCompactWeightCoordinates r η₀) hleft hright u v ?_ hv F hF.1 hco
    · intro i j hij
      change (e).symm (.inl i) ≤ (e).symm (.inl j)
      exact (zeroContentProductAxes_nonzero_mono c).monotone hij
    · intro i
      exact Fin.elim0 i
    · intro Y
      exact originalCompactProductLeftCoordinate_nativeTangent n c (e) (Φ)
        (zeroContentProductComplexHopfEquiv_matrix c) Y
    · intro Y
      exact originalCompactProductRightCoordinate_nativeTangent n c (e) (Φ)
        (zeroContentProductComplexHopfEquiv_matrix c) Y
    · refine ⟨hu.1, hu.2.1, ?_⟩
      intro Y htop _
      apply hu.2.2 Y
      intro i j hij
      have hz := htop i j hij
      change originalLeviNativeTangentMatrix p (c₁) Y i j = 0 at hz
      exact hz
  have hoL : θL.Occurs M.coaction := ho
  have hmin : (originalNativeCompactWeightData n).weightForm
      (ξ + 2 • C.leviRhoCompact) (ξ + 2 • C.leviRhoCompact) ≤
      (originalNativeCompactWeightData n).weightForm
        (ηn + 2 • C.leviRhoCompact) (ηn + 2 • C.leviRhoCompact) :=
    hlow.2.2 θL ηn hoL hh
  let ζ₀ : Module.Dual ℂ (originalNativeCompactCartan r) := ζ
  let ρ₀ : Module.Dual ℂ (originalNativeCompactCartan r) := (D₀).rho
  have hζ (j : Fin r) : originalNativeCompactWeightCoordinates r ζ₀ j = β j :=
    congrFun (originalNativeCompactWeight_coordinates r β) j
  have hrho (j : Fin r) :
      originalNativeCompactWeightCoordinates n ((2 : ℕ) • C.leviRhoCompact) ((e).symm (.inr j)) =
        originalNativeCompactWeightCoordinates r ((2 : ℕ) • ρ₀) j := by
    have h₀ : originalNativeCompactWeightCoordinates r ρ₀ j =
        ((r : ℂ) - 1 - 2 * j.val) / 2 := originalNativeCompact_rho_coordinates r j
    have hl : originalNativeCompactWeightCoordinates n ((2 : ℕ) • C.leviRhoCompact)
        (contentLevelIndex c 0 j) = (r : ℂ) - 1 - 2 * j.val :=
      originalAdaptedCartan_leviRhoCompact_level_coordinates n μ hμ c hc hadapt C 0 j
    have hr : originalNativeCompactWeightCoordinates r ((2 : ℕ) • ρ₀) j =
        (r : ℂ) - 1 - 2 * j.val := by
      simp only [two_smul, map_add, Pi.add_apply]
      rw [h₀]
      ring
    exact (congrArg (fun i : Fin n ↦
      originalNativeCompactWeightCoordinates n ((2 : ℕ) • C.leviRhoCompact) i)
        (zeroContentProductAxes_zero c j)).trans (hl.trans hr.symm)
  let sρ : Module.Dual ℂ (originalNativeCompactCartan r) := (2 : ℕ) • ρ₀
  exact originalNativeCompact_weightNorm_factor_le (e)
    (ξ + 2 • C.leviRhoCompact) (ηn + 2 • C.leviRhoCompact)
    (ζ₀ + sρ) (η₀ + sρ)
    (fun i ↦ by
      simp only [map_add, Pi.add_apply]
      exact congrArg₂ (fun a b : ℂ ↦ a + b) (hleft i).symm rfl)
    (fun j ↦ by
      simp only [map_add, Pi.add_apply]
      exact congrArg₂ (fun a b : ℂ ↦ a + b) (hζ j).symm (hrho j))
    (fun j ↦ by
      simp only [map_add, Pi.add_apply]
      exact congrArg₂ (fun a b : ℂ ↦ a + b) (hright j) (hrho j)) hmin

/-- A prescribed full-Levi minimum yields an actual residual minimum.
The other compact factor is kept fixed throughout the comparison. -/
theorem originalAdapted_zeroFactor_lowest
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (M : Representations.{0} (originalAdaptedGradingParabolic n μ hμ c hc hadapt).leviPair)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule («C» := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (Φ).toBialgHom.toCoalgHom M.coaction
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) M.V)
    (hE : Function.Bijective E)
    (θ : LeviCompactType (ℂ ⊗[ℝ] A₀)) (ξ : C.Weight)
    (hlow : C.IsLeviLowest M θ ξ) :
    ∃ σ : CompactType A₂, σ.Occurs d₂ ∧
      (D₀).IsLowest (corestrictRationalComodule (f₀).toBialgHom.toCoalgHom d₂)
        (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) σ) ∧
      (D₀).IsHighestWeight (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) σ)
        (originalNativeCompactWeight r
          (originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inr)) := by
  obtain ⟨τ, σ, hτ, hσ, ⟨u, hu⟩, w, hw⟩ :=
    originalAdapted_zeroFactor_prescribed_types n μ hμ c hc hadapt C d₁ d₂ M.coaction E hE θ ξ
      hlow.2.1 hlow.1
  exact ⟨σ, hσ, originalAdapted_zeroFactor_lowest_of_factors n μ hμ c hc hadapt C
    d₁ d₂ M E hE θ ξ hlow τ σ hτ hσ u w hu hw⟩

end AdaptedGrading

/-- A full-Levi minimum restricts to a lowest compact type of the
zero factor in the original signed-content grading. -/
abbrev originalContent_zeroFactor_lowest
    (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (C : BottomLayerCartan (originalNativeCompactWeightData n) (originalContentParabolic n μ hμ hc)) :=
  @originalAdapted_zeroFactor_lowest n μ hμ (signedContent μ) hc
    (originalContentGrading_adapted n μ hμ) C

end ClassicalFPP.SectionFour
