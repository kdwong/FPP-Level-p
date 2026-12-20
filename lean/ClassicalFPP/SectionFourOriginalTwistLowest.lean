import ClassicalFPP.SectionFourOriginalCentralSign
import ClassicalFPP.SectionFourCentralWeights
import ClassicalFPP.SectionFourOriginalTwistHighestWeight

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem norm_shift_le_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hB : B.IsSymm) (a b r κ : W)
    (he : B κ a = B κ b) :
    B (a + κ + r) (a + κ + r) ≤ B (b + κ + r) (b + κ + r) ↔
      B (a + r) (a + r) ≤ B (b + r) (b + r) := by
  simp only [map_add, LinearMap.add_apply]
  rw [hB.eq a κ, hB.eq b κ, he]
  constructor <;> intro h <;> linarith

variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)
local notation "W" => Module.Dual ℂ (originalNativeCompactCartan n)
local notation "Hsign" => originalNativeCompactCartanParameter n (originalGradingSignVector (signedContent μ))
local notation "χ" => originalCommonDeterminantCharacter n μ
variable (C₀ : BottomLayerCartan (originalNativeCompactWeightData n)
  (originalContentParabolic n μ hμ hc))
local notation "κ" => originalCommonDeterminantWeight n μ hμ hc C₀

include C₀

private theorem sign_tangent_eq :
    (Q).leviPair.inclusion (C₀.tangent Hsign) =
      originalGradingSignCentral n (signedContent μ) :=
  Subtype.ext (C₀.tangent_eq Hsign)

/-- Every occurring compact Levi highest weight has the same value on the sign-central element. -/
theorem originalLevi_highestWeights_sign_eq (Z : PairModule.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType B) (ξ η : C₀.Weight)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction)
    (hξ : C₀.IsLeviHighestWeight τ ξ) (hη : C₀.IsLeviHighestWeight σ η) :
    ξ Hsign = η Hsign := by
  obtain ⟨u, hu, huT, _⟩ := hξ
  obtain ⟨v, hv, hvT, _⟩ := hη
  have ht := sign_tangent_eq n μ hμ hc C₀
  apply occurring_central_tangent_weights_eq Z hZ
    (compactLeviComplexAlgebraicPointsSeparate n (signedContent μ))
    (C₀.tangent Hsign) _ _ τ σ hτ hσ (ξ Hsign) (η Hsign) u v hu hv (huT Hsign) (hvT Hsign)
  · intro Y
    exact (congrArg (fun z : (Q).l ↦ ⁅z, Y⁆) ht).trans
      (originalGradingSignCentral_central n (signedContent μ) Y)
  · intro p
    exact (congrArg (atPoint p (Q).leviPair.adjoint) ht).trans
      ((originalGradingSignCentral_fixed n μ hμ hc p).trans ht.symm)

private theorem commonTwistWeight_eq_sign :
    κ = (n + 1 : ℕ) • originalNativeCompactWeight n
      (fun i ↦ (originalGradingSignVector (signedContent μ) i : ℂ)) := by
  apply originalNativeCompactWeightCoordinates_injective n
  ext i
  simpa only [map_nsmul, originalNativeCompactWeight_coordinates, Pi.smul_apply,
    nsmul_eq_mul, originalGradingSignVector, Complex.ofReal_intCast] using
      originalCommonDeterminantWeight_coordinates n μ hμ hc C₀ i

theorem originalCommonTwistWeight_form (η : W) :
    originalNativeCompactWeightForm n κ η = ((n + 1 : ℕ) : ℝ) * (η Hsign).re := by
  have he := originalNativeCompactWeightForm_real_evaluation n
    (originalGradingSignVector (signedContent μ)) η
  calc
    _ = originalNativeCompactWeightForm n
        ((n + 1 : ℕ) • originalNativeCompactWeight n
          (fun i ↦ (originalGradingSignVector (signedContent μ) i : ℂ))) η :=
      congrArg (fun ν : W ↦ originalNativeCompactWeightForm n ν η)
        (commonTwistWeight_eq_sign n μ hμ hc C₀)
    _ = ((n + 1 : ℕ) : ℝ) * originalNativeCompactWeightForm n
        (originalNativeCompactWeight n
          (fun i ↦ (originalGradingSignVector (signedContent μ) i : ℂ))) η := by
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    _ = _ := congrArg (fun r : ℝ ↦ ((n + 1 : ℕ) : ℝ) * r) he

/-- A lowest type of the common determinant twist untwists to a lowest type
of the same original irreducible Levi module. -/
theorem original_commonTwist_lowest_untwist
    (Z : PairModule.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (ξ : C₀.Weight)
    (hlow : C₀.IsLeviLowest (pairCharacterTwist χ Z)
      (characterTwistLeviType (χ).value τ) (ξ + κ)) :
    C₀.IsLeviLowest Z τ ξ := by
  have hτ := (characterTwistLeviType_occurs_iff (χ).value τ Z.coaction).mp hlow.1
  have hξ := (originalCommonTwist_highestWeight_iff n μ hμ hc C₀ τ ξ).mp hlow.2.1
  refine ⟨hτ, hξ, ?_⟩
  intro σ η hσ hη
  have he := originalLevi_highestWeights_sign_eq n μ hμ hc C₀ Z hZ τ σ ξ η hτ hσ hξ hη
  have hcross : originalNativeCompactWeightForm n κ ξ = originalNativeCompactWeightForm n κ η :=
    (originalCommonTwistWeight_form n μ hμ hc C₀ ξ).trans
      ((congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℝ) * z.re) he).trans
        (originalCommonTwistWeight_form n μ hμ hc C₀ η).symm)
  have hcompare := hlow.2.2 (characterTwistLeviType (χ).value σ) (η + κ)
    ((characterTwistLeviType_occurs_iff (χ).value σ Z.coaction).mpr hσ)
    ((originalCommonTwist_highestWeight_iff n μ hμ hc C₀ σ η).mpr hη)
  exact (norm_shift_le_iff (originalNativeCompactWeightForm n)
    (originalNativeCompactWeightForm_symmetric n) ξ η (2 • C₀.leviRhoCompact) κ hcross).mp hcompare

/-- The common determinant twist identifies the lowest compact types in
both directions, including equal values of the lowest-type norm. -/
theorem original_commonTwist_lowest_iff
    (Z : PairModule.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (ξ : C₀.Weight) :
    C₀.IsLeviLowest (pairCharacterTwist χ Z)
      (characterTwistLeviType (χ).value τ) (ξ + κ) ↔ C₀.IsLeviLowest Z τ ξ := by
  refine ⟨original_commonTwist_lowest_untwist n μ hμ hc C₀ Z hZ τ ξ, ?_⟩
  intro hlow
  refine ⟨(characterTwistLeviType_occurs_iff (χ).value τ Z.coaction).mpr hlow.1,
    (originalCommonTwist_highestWeight_iff n μ hμ hc C₀ τ ξ).mpr hlow.2.1, ?_⟩
  intro ρ ζ hρ hζ
  let σ := characterTwistLeviType (χ).value⁻¹ ρ
  let η := ζ - κ
  have he : characterTwistLeviType (χ).value σ = ρ :=
    characterTwistLeviType_cancel (χ).value ρ
  have hηκ : η + κ = ζ := sub_add_cancel ζ κ
  have hσ : σ.Occurs Z.coaction :=
    (characterTwistLeviType_occurs_iff (χ).value σ Z.coaction).mp (he.symm ▸ hρ)
  have hη : C₀.IsLeviHighestWeight σ η :=
    (originalCommonTwist_highestWeight_iff n μ hμ hc C₀ σ η).mp
      ((he.symm ▸ hηκ.symm ▸ hζ))
  have hsign := originalLevi_highestWeights_sign_eq n μ hμ hc C₀ Z hZ τ σ ξ η
    hlow.1 hσ hlow.2.1 hη
  have hcross : originalNativeCompactWeightForm n κ ξ = originalNativeCompactWeightForm n κ η :=
    (originalCommonTwistWeight_form n μ hμ hc C₀ ξ).trans
      ((congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℝ) * z.re) hsign).trans
        (originalCommonTwistWeight_form n μ hμ hc C₀ η).symm)
  exact hηκ ▸ (norm_shift_le_iff (originalNativeCompactWeightForm n)
    (originalNativeCompactWeightForm_symmetric n) ξ η (2 • C₀.leviRhoCompact) κ hcross).mpr
      (hlow.2.2 σ η hσ hη)

end ClassicalFPP.SectionFour
