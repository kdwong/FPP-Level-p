import AlgebraicFPP.Symplectic.BilinearRegular
import ClassicalFPP.SectionFourPlaneRationalRealAction
import ClassicalFPP.CompactHopfIntegral
import Batteries.Tactic.OpenPrivate

/-! The two components of the compact real form of the plane group. -/

noncomputable section
open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "Q" => planeOrthogonalIsotropicForm

open private rotationUnit rotation_isotropic_matrix reflection_isotropic_matrix
  from ClassicalFPP.SectionFourPlaneRationalRealAction

local notation "K" => planeOriginalPlaneCompact
local notation "S" => planeIsotropicChange
local notation "T" => planeIsotropicChangeInverse
local notation "G" => WithConv (O →ₐ[ℂ] ℂ)

private theorem planePoint_exists (k : K) :
    ∃ p : G, (M).map p.ofConv = T * planeDiscreteCompactMatrix k * S := by
  obtain ⟨t, rfl | rfl⟩ := planeDiscreteCircleRotation_or_reflection k
  · exact ⟨toConv (planeOrthogonalDiagonalPoint (rotationUnit t)),
      (planeOrthogonalDiagonalPoint_matrix _).trans (rotation_isotropic_matrix t).symm⟩
  · refine ⟨toConv planeOrthogonalReflectionPoint * toConv
      (planeOrthogonalDiagonalPoint (rotationUnit t)), ?_⟩
    rw [planeOrthogonalPoint_mul_matrix, map_mul]
    change (M).map planeOrthogonalReflectionPoint *
      (M).map (planeOrthogonalDiagonalPoint (rotationUnit t)) = _
    rw [planeOrthogonalReflectionPoint_matrix, planeOrthogonalDiagonalPoint_matrix,
      ← reflection_isotropic_matrix, ← rotation_isotropic_matrix]
    have hST : S * T = 1 := mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
    simp only [mul_assoc, ← mul_assoc S T, hST, one_mul]

private theorem planePoint_ext {p q : G} (h : (M).map p.ofConv = (M).map q.ofConv) : p = q :=
  ofConv_injective (bilinearStabilizerCoordinate_ext ℂ (Q) h)

private theorem planePoint_one : (M).map (1 : G).ofConv = 1 := by
  rw [← planeOrthogonalDiagonalPoint_one, planeOrthogonalDiagonalPoint_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeOrthogonalDiagonalMatrix]

def planeRealPointHom : K →* G where
  toFun k := (planePoint_exists k).choose
  map_one' := by
    apply planePoint_ext
    rw [(planePoint_exists 1).choose_spec, planePoint_one, map_one,
      Matrix.mul_one, planeIsotropicChange_inverse_mul]
  map_mul' k l := by
    apply planePoint_ext
    rw [planeOrthogonalPoint_mul_matrix, (planePoint_exists (k * l)).choose_spec,
      (planePoint_exists k).choose_spec, (planePoint_exists l).choose_spec, map_mul]
    have hST : S * T = 1 := mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
    simp only [mul_assoc, ← mul_assoc S T, hST, one_mul]

theorem planeRealPointHom_matrix (k : K) :
    (M).map (planeRealPointHom k).ofConv = T * planeDiscreteCompactMatrix k * S :=
  (planePoint_exists k).choose_spec

theorem planeRealPointHom_continuous (a : O) :
    Continuous (fun k ↦ (planeRealPointHom k).ofConv a) := by
  have hc : Continuous (fun k : K ↦ (M).map (planeRealPointHom k).ofConv) := by
    have hv : Continuous (fun k : K ↦ (k.val.val : Matrix (Fin 2) (Fin 2) ℝ)) :=
      (Units.continuous_val («M» := Matrix (Fin 2) (Fin 2) ℝ)).comp continuous_subtype_val
    have h : Continuous (fun k : K ↦ planeDiscreteCompactMatrix k) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      change Continuous (fun k : K ↦ (k.val.val i j : ℂ))
      exact Complex.continuous_ofReal.comp ((continuous_apply j).comp
        ((continuous_apply i).comp hv))
    have hm : Continuous (fun k : K ↦ T * planeDiscreteCompactMatrix k * S) :=
      (continuous_const.mul h).mul continuous_const
    exact hm.congr fun k ↦ (planeRealPointHom_matrix k).symm
  refine ABPTV.bilinear_regular (Q) (fun k : K ↦ (planeRealPointHom k).ofConv)
    (fun k ↦ (M).map (planeRealPointHom k⁻¹).ofConv) ?_ hc (hc.comp continuous_inv) a
  intro k
  change (M).map (planeRealPointHom k).ofConv * (M).map (planeRealPointHom k⁻¹).ofConv = 1
  rw [← planeOrthogonalPoint_mul_matrix, ← map_mul, mul_inv_cancel, map_one, planePoint_one]

/-- Haar integration on the original orthogonal plane, with its reflection
component, supplies linear reductivity on its complex coordinate algebra. -/
theorem planeOrthogonal_reductive : IsLinearlyReductive.{0} O := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  apply CompactHecke.isLinearlyReductive_of_compactPoints
    planeRealPointHom planeRealPointHom_continuous
  intro x y h
  apply planeOrthogonalRealPoints_separate
  intro p k hp
  have he : p = (planeRealPointHom k).ofConv :=
    bilinearStabilizerCoordinate_ext ℂ (Q) (hp.trans (planeRealPointHom_matrix k).symm)
  rw [he]
  exact h k

end ClassicalFPP.SectionFour.RealPlane
