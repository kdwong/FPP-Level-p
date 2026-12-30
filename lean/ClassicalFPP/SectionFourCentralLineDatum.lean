import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourCentralPrincipalSeries
import ClassicalFPP.SectionFourZeroPrincipalData

/-! The actual ordinary line datum for the central normal form without planes. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.OrdinaryInduction
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

variable {n k : ℕ} (hk : k ≤ n + 1)
local notation "N" => originalZeroFinePrincipalData (n + 1)
local notation "T" => zeroSignCartanPair (n + 1)
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "mu" => centralLineWeight (n + 1) k

/-- For the central weight (1^k,0^(r-k)), the actual minimal real parabolic
and its compact restriction are constructed. The canonical product of k
signs occurs, and the same prescribed irreducible representation is an
actual principal-series subquotient. Only the supplied SR--V 4.1(c) remains
an external premise. No structural minimal-parabolic datum is assumed. -/
theorem central_lines_actual_principal_series
    (h41 : (N).Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).coaction δ)
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (mu i : ℂ)))) :
    ∃ ν : Module.Dual ℂ (Fin (n + 1) → ℂ),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y) ((N).principal (centralFineCharacter (T) hk) ν) ∧
        HasInfinitesimalCharacter Y.obj.lieAction
          ((originalLowestPositiveCartan (n + 1) mu (centralLineWeight_antitone (n + 1) k)).centralCharacter
            (ZeroFinePrincipalData.parameterWeight ν)) :=
  central_fine_principal_series (T) (N) rfl hk h41 Y δ hY hlow hδ

/-- The genuine real split coordinates of the actual line datum have
exactly the original absolute infinitesimal spectrum. The represented
subquotient remains the prescribed module, including at zero coordinates. -/
theorem central_lines_actual_real_spectrum
    (h41 : (N).Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).coaction δ)
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (mu i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan (n + 1)))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction
      ((originalLowestPositiveCartan (n + 1) mu (centralLineWeight_antitone (n + 1) k)).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis (n + 1)).repr ψ i).im = 0) :
    ∃ ν : Module.Dual ℂ (Fin (n + 1) → ℂ),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y) ((N).principal (centralFineCharacter (T) hk) ν) ∧
      (∀ i, (ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis (n + 1)) ψ =
        Finset.univ.val.map (fun i ↦ |(ZeroFinePrincipalData.splitCoordinate ν i).re|) :=
  central_fine_principal_series_real_spectrum (T) (N) rfl hk h41 Y δ hY hlow hδ ψ hψ hreal

end ClassicalFPP.SectionFour
