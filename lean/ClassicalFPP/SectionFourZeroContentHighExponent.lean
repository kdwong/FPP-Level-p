import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourZeroPrincipalData
import ClassicalFPP.SectionFourContents

/-! The second assertion of Proposition 4.3 when all compact contents vanish. -/
noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- If every original compact content is zero, an occurring absolute
spectral value is an actual split inducing exponent of the same original
representation. No proper cohomological parabolic is required. -/
theorem zeroContent_original_high_split_exponent
    (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ = 0)
    (h41 : (originalZeroFinePrincipalData n).Proposition41cStatement)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    (h : ℝ) (hh : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ) :
    ∃ (γ : Representations.{0} (zeroSignCartanPair n)) (ν : Module.Dual ℂ (Fin n → ℂ)) (i : Fin n),
      OrdinaryInduction.IsFineAt γ 0 ∧ Module.finrank ℂ γ.V = 1 ∧
      (originalZeroFinePrincipalData n).FineOccurs γ δ ∧
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation n) X) ((originalZeroFinePrincipalData n).principal γ ν) ∧
      (∀ j, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).im = 0) ∧
      h ≤ |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re| := by
  have hz : IsCompactParameter μ 0 := (compactParameter_iff_signedContent μ hμ 0).mpr hc.symm
  obtain ⟨γ, ν, hγ, hdim, hocc, hsel, hν, hspectrum⟩ :=
    originalZero_exists_actual_principal_parameter n h41 X μ hμ δ hX hlow hδ hz Λ hΛ hreal
  rw [hspectrum] at hh
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hh
  exact ⟨γ, ν, i, hγ, hdim, hocc, hsel, hν, hi.symm.le⟩

end ClassicalFPP.SectionFour
