import SharedGK.Modules.Basic
import AlgebraicFPP.RealSectionRestriction
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints

/-! The determinant on the product of the orthogonal planes of §9.3. -/
noncomputable section
open Matrix WithConv
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000

namespace ClassicalFPP.SectionNine.TypeBD
open SectionFour.RealPlane ABPTV RationalComodule
variable {m : ℕ} {J K : Type} [Group J] [Group K] {i : K →* J}
    (C : ReflectionCosets i)

abbrev PlaneProduct (m : ℕ) :=
  Fin (m+1) → WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)

namespace PlaneProduct
variable (j : PlaneProduct m →* J)

/-- The determinant in block coordinates. -/
def BlockDeterminant : Prop :=
  ∀ s, C.det (j s) = ∏ a, (s a).ofConv planeOrthogonalGenericMatrix.det

theorem reflection_det :
    planeOrthogonalReflectionPoint planeOrthogonalGenericMatrix.det = -1 := by
  rw [AlgHom.map_det]
  change (planeOrthogonalGenericMatrix.map planeOrthogonalReflectionPoint).det = -1
  rw [planeOrthogonalReflectionPoint_matrix]
  norm_num [planeOrthogonalIsotropicForm, det_fin_two]

theorem diagonal_det (z : ℂˣ) :
    planeOrthogonalDiagonalPoint z planeOrthogonalGenericMatrix.det = 1 := by
  rw [AlgHom.map_det]
  change (planeOrthogonalGenericMatrix.map (planeOrthogonalDiagonalPoint z)).det = 1
  rw [planeOrthogonalDiagonalPoint_matrix]
  simp [planeOrthogonalDiagonalMatrix, det_fin_two]

/-- Reflect the first inducing plane, fixing all the others. -/
theorem negative (hd : BlockDeterminant C j) : ∃ s, C.det (j s) = -1 := by
  let s : PlaneProduct m := fun a ↦ if a = 0 then toConv planeOrthogonalReflectionPoint
    else toConv (planeOrthogonalDiagonalPoint 1)
  refine ⟨s,?_⟩
  rw [hd, Finset.prod_eq_single (0 : Fin (m+1))]
  · simpa only [s, if_true, ofConv_toConv] using reflection_det
  · intro a _ ha
    simpa only [s, if_neg ha, ofConv_toConv] using diagonal_det 1
  · simp

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (c : Fin (m+1) → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B)

def points (b : B →ₐ[ℂ] ℂ) : PlaneProduct m :=
  fun a ↦ toConv (b.comp (c a).toAlgHom)

/-- The coordinate identity for the intersection with the positive
component follows by evaluating the full determinant on the subgroup. -/
theorem determinant_one (hB : AlgebraicPointsSeparate B)
    (hd : BlockDeterminant C j) (hk : ∀ b, ∃ k, j (points c b) = i k) :
    (∏ a, c a planeOrthogonalGenericMatrix.det) = 1 := by
  apply hB
  intro b
  obtain ⟨k,hk⟩ := hk b
  rw [map_prod,map_one]
  exact (hd (points c b)).symm.trans ((congrArg C.det hk).trans (C.positive k))

#print axioms negative
#print axioms determinant_one
end PlaneProduct
end ClassicalFPP.SectionNine.TypeBD
