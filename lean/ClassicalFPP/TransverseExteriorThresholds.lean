import ClassicalFPP.CompactNilradicalExteriorFiltration
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section

open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "V" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r V
local notation "A" => Q.transverseExteriorDualGrading

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ V).exteriorPower r)

/-- The set of real parts of the transverse exterior grading eigenvalues
is finite. -/
def transverseExteriorDualRealDegrees (r : ℕ) : Finset ℝ := by
  classical
  exact ((A r).finite_hasEigenvalue.toFinset).image Complex.re

local notation "L" => Q.transverseExteriorDualRealDegrees

theorem transverseExteriorDualRealDegrees_mem (r : ℕ) {z : ℂ}
    (hz : (A r).HasEigenvalue z) : z.re ∈ L r := by
  classical
  refine Finset.mem_image.mpr ⟨z, ?_, rfl⟩
  simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hz

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "F" => Q.transverseExteriorDualSpectralSubcomodule hB hC
local notation "Fge" => fun r s ↦ F r {z : ℂ | s ≤ z.re}
local notation "Fgt" => fun r s ↦ F r {z : ℂ | s < z.re}
local notation "H" => Q.transverseExteriorDualHigherSubmodule hB hC

/-- Keeping only the finite set of actual real degrees does not change
the spectral subspace selected by a real threshold. -/
theorem transverseExteriorDualSpectral_filter (r : ℕ) (p : ℝ → Prop) [DecidablePred p] :
    let _ := cD r
    (F r {z : ℂ | z.re ∈ (L r).filter p}).toSubmodule =
      (F r {z : ℂ | p z.re}).toSubmodule := by
  let _ := cD r
  rw [Q.transverseExteriorDualSpectralSubcomodule_toSubmodule hB hC,
    Q.transverseExteriorDualSpectralSubcomodule_toSubmodule hB hC]
  apply le_antisymm
  · refine iSup₂_le fun z hz ↦ le_iSup_of_le z (le_iSup_of_le ?_ le_rfl)
    exact (Finset.mem_filter.mp hz).2
  · refine iSup₂_le fun z hz ↦ ?_
    by_cases h : (A r).HasEigenvalue z
    · exact le_iSup_of_le z (le_iSup_of_le
        (Finset.mem_filter.mpr ⟨Q.transverseExteriorDualRealDegrees_mem r h, hz⟩) le_rfl)
    · have hz₀ : (A r).eigenspace z = ⊥ := not_ne_iff.mp h
      exact hz₀.le.trans bot_le

/-- The higher part inside the weak threshold has image equal to the
strict spectral threshold in the unfiltered dual exterior power. -/
theorem transverseExteriorDualHigher_image (r : ℕ) (s : ℝ) :
    let _ := cD r
    let _ := (Fge r s).instComodule
    ((H r s).toSubmodule.map (Fge r s).toSubmodule.subtype) =
      (Fgt r s).toSubmodule := by
  let _ := cD r
  let _ := (Fge r s).instComodule
  let W := (Fge r s).toSubmodule
  let W' := (Fgt r s).toSubmodule
  have h : (H r s).toSubmodule = W'.comap W.subtype := by
    ext x
    change W'.mkQ x.val = 0 ↔ x.val ∈ W'
    exact Submodule.Quotient.mk_eq_zero _
  have hle : W' ≤ W := by
    change (Fgt r s).toSubmodule ≤ (Fge r s).toSubmodule
    rw [Q.transverseExteriorDualSpectralSubcomodule_toSubmodule hB hC,
      Q.transverseExteriorDualSpectralSubcomodule_toSubmodule hB hC]
    exact iSup₂_le fun z hz ↦ le_iSup_of_le z (le_iSup_of_le (show s ≤ z.re from hz.le) le_rfl)
  change ((H r s).toSubmodule.map W.subtype) = W'
  rw [h, Submodule.map_comap_subtype, inf_eq_right.mpr hle]

end ClassicalFPP.ProperThetaStableParabolic
