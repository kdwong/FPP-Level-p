import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCentralRadicalEigenbasis
import ClassicalFPP.SectionFourPlanePositiveRootBracket

/-! The infinitesimal determinant of the actual compact-Cartan
nilradical in the prescribed positive plane coordinates. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

theorem relativeDeterminant_differential_trace
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} {Q : GKCoordinates B l}
    [P.Presentation] [Q.Presentation]
    (N : RelativeNormalizedInductionData P Q) (x : N.parabolic) :
    N.determinant.differential x = LinearMap.trace ℂ N.radical.V (N.radical.action x) := by
  exact pairDeterminantCharacter_one_apply N.radical x

private theorem eq_smul_of_coordinates
    {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] (I → ℂ)) (u v : V) (c : ℂ)
    (h : ∀ i, e u i = c * e v i) : u = c • v := by
  apply e.injective
  funext i
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using h i

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "I" => centralPairedFiberIndices n s
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "F" => centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform
local notation "basis" => centralOriginalPlaneRadicalBasis s hs hpos mu hmu hlen hform

theorem centralOriginalRadicalPlaneProjection_lie
    (i : I) (x : (N).parabolic) (v : (N).radical.V) :
    centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform i.val i.property
      ((N).radical.action x v) =
      ⁅centralOrdinaryDerivedPlaneProjection s hs i.val i.property ((E).symm x.val),
        centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform i.val i.property v⁆ := by
  have h : (F) ((N).radical.action x v) = ⁅(E).symm x.val, (F) v⁆ :=
    (congrArg (E).symm ((N).radical_action x v)).trans ((E).symm.map_lie _ _)
  exact (congrArg (centralOrdinaryDerivedPlaneProjection s hs i.val i.property) h).trans
    ((centralOrdinaryDerivedPlaneProjection s hs i.val i.property).map_lie _ _)

theorem centralOriginalPlaneRadicalBasis_action (x : (N).parabolic) (q : I) :
    (N).radical.action x ((basis) q) =
      (2 * planeIsotropicLieMatrix
        (centralOrdinaryDerivedPlaneProjection s hs q.val q.property ((E).symm x.val)) 0 0) •
      (basis) q := by
  let e := centralOriginalRadicalCoordinateEquiv s hs hpos mu hmu hlen hform
  have he : e ((basis) q) = Pi.single q 1 := by
    rw [centralOriginalPlaneRadicalBasis_apply]
    exact centralOriginalRadicalCoefficients_vector s hs hpos mu hmu hlen hform q
  refine eq_smul_of_coordinates e ((N).radical.action x ((basis) q)) ((basis) q) _ ?_
  intro i
  let p := centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform i.val i.property
  let ell : planeLie →ₗ[ℂ] ℂ :=
    (LinearMap.proj 1).comp ((LinearMap.proj 0).comp planeIsotropicLieMatrix)
  have hc : (LinearMap.proj i).comp e.toLinearMap = ell.comp p := rfl
  have hu : e ((N).radical.action x ((basis) q)) i =
      ell (p ((N).radical.action x ((basis) q))) :=
    LinearMap.congr_fun hc _
  have hp := centralOriginalRadicalPlaneProjection_lie s hs hpos mu hmu hlen hform
    i x ((basis) q)
  have hb := centralOriginalRadicalPlaneProjection_basis s hs hpos mu hmu hlen hform i q
  let Y := centralOrdinaryDerivedPlaneProjection s hs i.val i.property ((E).symm x.val)
  have hproj : p ((N).radical.action x ((basis) q)) = ⁅Y, if i = q then planeE else 0⁆ :=
    hp.trans (congrArg (fun Z : planeLie ↦ ⁅Y, Z⁆) hb)
  refine hu.trans ((congrArg ell hproj).trans ?_)
  have hr := congrArg (fun v : I → ℂ ↦
    (2 * planeIsotropicLieMatrix
      (centralOrdinaryDerivedPlaneProjection s hs q.val q.property ((E).symm x.val)) 0 0) * v i) he
  refine Eq.trans ?_ hr.symm
  by_cases hi : i = q
  · subst i
    rw [if_pos rfl, plane_lie_positiveRoot_of_upper _
      (centralOriginalCartanParabolic_plane_upper s hs hpos mu hmu hlen hform q.val q.property x),
      map_smul]
    have hell : ell planeE = 1 := by
      change planeIsotropicLieMatrix planeE 0 1 = 1
      rw [planeIsotropicLieMatrix_E]
      rfl
    simp only [hell, smul_eq_mul, Pi.single_eq_same, mul_one]
  · rw [if_neg hi, lie_zero, map_zero]
    simp only [Pi.single_eq_of_ne hi, mul_zero]

/-- The infinitesimal nilradical determinant has weight twice the sum
of the positive isotropic diagonal coordinates. -/
theorem centralOriginalCartanRadical_determinant_differential (x : (N).parabolic) :
    (N).determinant.differential x = ∑ q : I,
      2 * planeIsotropicLieMatrix
        (centralOrdinaryDerivedPlaneProjection s hs q.val q.property ((E).symm x.val)) 0 0 := by
  rw [relativeDeterminant_differential_trace, LinearMap.trace_eq_matrix_trace ℂ (basis)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    centralOriginalPlaneRadicalBasis_action, map_smul, Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end ClassicalFPP.SectionFour
