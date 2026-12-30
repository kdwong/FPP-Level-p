import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourZeroSplitCharacters
import ClassicalFPP.SectionFourZeroSplitCartan
import ClassicalFPP.SectionFourZeroFineOccurrence

/-! Canonical ordinary fine principal-series data for the actual original zero factor. -/

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "C" => originalNativeSymplecticMatrixCoordinates r

private theorem native_matrix_to_original (X : g) :
    ((zeroSplitCayley r)⁻¹).val * ((C).lie X).val * (zeroSplitCayley r).val =
      (symplecticComplexification X).val := by
  rw [zeroSplit_native_matrix]
  have hi : ((zeroSplitCayley r)⁻¹).val * (zeroSplitCayley r).val = 1 :=
    congrArg Subtype.val (inv_mul_cancel (zeroSplitCayley r))
  calc
    _ = (((zeroSplitCayley r)⁻¹).val * (zeroSplitCayley r).val) *
        (symplecticComplexification X).val *
          (((zeroSplitCayley r)⁻¹).val * (zeroSplitCayley r).val) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi, Matrix.one_mul, Matrix.mul_one]

/-- The actual minimal real parabolic, finite compact inducing Cartan,
ordinary half-density, split character family, and original native Cartan
comparison. Every structural assertion in these data is proved. -/
def originalZeroFinePrincipalData :
    OrdinaryInduction.ZeroFinePrincipalData r (zeroSignCartanPair r) where
  induction := zeroOrdinaryNormalizedData r
  split := zeroOrdinarySplitData r
  finite_compact := inferInstance
  compact_lie_zero := fun x ↦ funext fun i ↦ Fin.elim0 i
  cayley := zeroSplitCayley r
  cartanLift := zeroSplitCartanLift r
  cartan_split := zeroSplitCartanLift_projection r
  cartan_conjugation := zeroSplitCartanLift_conjugation r
  cartan_real := fun x ↦ ⟨zeroRealSplitCartan r x, zeroSplitCartanLift_real r x⟩
  parabolic_support := by
    intro X
    change X ∈ zeroSplitParabolic r ↔ _
    rw [zeroSplitParabolic_mem, native_matrix_to_original]
    rfl

/-- The supplied SRV existence assertion is applied to the GIVEN residual
module. The actual occurring fine character is constructed, and the
resulting split inducing coordinates have precisely its original absolute
infinitesimal spectrum. No remaining-coordinate assignment is assumed. -/
theorem originalZero_exists_actual_principal_parameter
    (h41 : (originalZeroFinePrincipalData r).Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hlow : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    (hzero : IsCompactParameter μ 0)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r μ hμ).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0) :
    ∃ (γ : Representations.{0} (zeroSignCartanPair r)) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.IsFineAt γ 0 ∧ Module.finrank ℂ γ.V = 1 ∧
      (originalZeroFinePrincipalData r).FineOccurs γ δ ∧
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) ((originalZeroFinePrincipalData r).principal γ ν) ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) ψ =
        Finset.univ.val.map (fun i ↦ |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re|) := by
  obtain ⟨γ, hγ, hdim, hocc⟩ := zeroPrincipal_fine_occurs r (zeroSignCartanPair r)
    (originalZeroFinePrincipalData r) δ
  obtain ⟨ν, hselected, hνreal, hspectrum⟩ :=
    (originalZeroFinePrincipalData r).exists_actual_split_parameter_absoluteSpectrum h41
      Y μ hμ δ hY hlow hδ hzero γ hγ hdim hocc ψ hψ hreal
  exact ⟨γ, ν, hγ, hdim, hocc, hselected, hνreal, hspectrum⟩

/-- Every original absolute spectral value is the absolute value of an
actual split inducing coordinate in a principal series containing the
same given residual module. This includes the all-zero compact grading. -/
theorem originalZero_principal_high_coordinate
    (h41 : (originalZeroFinePrincipalData r).Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hlow : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    (hzero : IsCompactParameter μ 0)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r μ hμ).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0)
    (h : ℝ) (hh : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) ψ) :
    ∃ (γ : Representations.{0} (zeroSignCartanPair r)) (ν : Module.Dual ℂ (Fin r → ℂ)) (i : Fin r),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) ((originalZeroFinePrincipalData r).principal γ ν) ∧
      h = |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re| := by
  obtain ⟨γ, ν, _, _, _, hselected, _, hspectrum⟩ :=
    originalZero_exists_actual_principal_parameter r h41 Y μ hμ δ hY hlow hδ hzero ψ hψ hreal
  rw [hspectrum] at hh
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hh
  exact ⟨γ, ν, i, hselected, hi.symm⟩

end ClassicalFPP.SectionFour
