import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes
import ClassicalFPP.SectionFourCompactMatrixCovariance

noncomputable section

open Matrix LieAlgebra LieModule Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 3) ℝ) := isKilling_sp

/-- An orthogonal point which negates the Cartan element by conjugation
anticommutes with its differential on every invariant Lie submodule. -/
theorem planeNativeOrthogonalType_antiCartan
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra 3) M)
    (D : compactLie →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hD : D cartanH = originalCompactMatrixAction 3 c cartanH.val) :
    letI : LieRingModule compactLie M := LieRingModule.compLieHom M D
    letI : LieModule ℂ compactLie M := LieModule.compLieHom M D
    ∀ (P : LieSubmodule ℂ compactLie M)
      (hP : ∀ g : planeOrthogonalMatrixGroup, ∀ u ∈ P,
        atPoint (lemma47NativePointOfMatrixHom 3 g.val).ofConv c u ∈ P)
      (g : planeOrthogonalMatrixGroup)
      (hCartan : g.val.val * cartanH.val * (g.val⁻¹).val = -cartanH.val) (u : P),
      let refl : Module.End ℂ P := planeNativeOrthogonalType c P.toSubmodule hP g
      refl ⁅cartanH,u⁆ = -⁅cartanH,refl u⁆ := by
  letI : LieRingModule compactLie M := LieRingModule.compLieHom M D
  letI : LieModule ℂ compactLie M := LieModule.compLieHom M D
  intro P hP g hCartan u refl
  apply Subtype.ext
  let point := (lemma47NativePointOfMatrixHom 3 g.val).ofConv
  change atPoint point c (D cartanH (u : M)) = -(D cartanH (refl u : M))
  have h := originalCompactMatrixAction_conjugate_atPoint 3 c g.val cartanH.val (u : M)
  change originalCompactMatrixAction 3 c (g.val.val * cartanH.val * (g.val⁻¹).val) (refl u : M) =
    atPoint point c (originalCompactMatrixAction 3 c cartanH.val (u : M)) at h
  rw [hCartan, map_neg, LinearMap.neg_apply] at h
  exact (congrArg (fun L : Module.End ℂ M ↦ atPoint point c (L (u : M))) hD).trans
    (h.symm.trans (congrArg (fun L : Module.End ℂ M ↦ -(L (refl u : M))) hD.symm))

end ClassicalFPP.SectionFour.RealPlane
