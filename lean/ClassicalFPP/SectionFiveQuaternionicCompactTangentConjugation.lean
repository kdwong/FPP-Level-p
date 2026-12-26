import ClassicalFPP.SectionFiveQuaternionicCompactTangent
import ClassicalFPP.SectionFiveQuaternionicFactorPointConjugation
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.CoordinateTangentConjugation

/-! The original compact real conjugation in symplectic tangent coordinates. -/

noncomputable section
open Matrix WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "A₀" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] A₀
local notation "U" => quaternionicCompactUniversal r
local notation "γ" => CoordinateConjugation.complexification A₀
local notation "E" => toSymplecticBlocks r ℂ

private theorem universal_antipode :
    (U).val.map (HopfAlgebra.antipode ℂ) = ((U)⁻¹).val := by
  letI := quaternionicCompactDefiningRepresentation r
  have h : (U).val * (U).val.map (HopfAlgebra.antipode ℂ) = 1 := by
    rw [← quaternionicCompactDefiningRepresentation_coefficients]
    exact coefficientMatrix_mul_map_antipode (C := B) (Pi.basisFun ℂ (Fin (r + r)))
  calc
    (U).val.map (HopfAlgebra.antipode ℂ) =
        ((U)⁻¹).val * ((U).val * (U).val.map (HopfAlgebra.antipode ℂ)) := by
      rw [← Matrix.mul_assoc, (U).inv_mul, Matrix.one_mul]
    _ = ((U)⁻¹).val := by rw [h, Matrix.mul_one]

/-- The compact coordinate involution transposes the antipode on the
original universal defining matrix. -/
theorem quaternionicCompactUniversal_conjugation (i j : Fin (r + r)) :
    (γ).equiv ((U).val i j) = HopfAlgebra.antipode ℂ ((U).val j i) := by
  apply quaternionicCompactAlgebraicPointsSeparate r
  intro p
  apply star_injective
  have h := congrArg (fun M : Matrix (Fin (r + r)) (Fin (r + r)) ℂ ↦ M i j)
    (quaternionicCompactPointUnit_conjugation r (toConv p))
  have ha := congrArg (fun M : Matrix (Fin (r + r)) (Fin (r + r)) B ↦ p (M j i))
    (universal_antipode r)
  change conj (p ((γ).equiv ((U).val i j))) =
    conj ((Matrix.GeneralLinearGroup.map p.toRingHom (U)⁻¹).val j i) at h
  exact h.trans (congrArg conj ha.symm)

/-- The original real conjugation is negative conjugate transpose under
the prescribed symplectic tangent equivalence. -/
theorem quaternionicCompactDefiningLieEquiv_conjugation
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    ((quaternionicCompactDefiningLieEquiv r) ((γ).tangent D)).val =
      -((quaternionicCompactDefiningLieEquiv r) D).val.conjTranspose := by
  change quaternionicCompactDefiningMatrixLieHom r ((γ).tangent D) =
    -(quaternionicCompactDefiningMatrixLieHom r D).conjTranspose
  rw [quaternionicCompactDefiningMatrixLieHom_apply,
    quaternionicCompactDefiningMatrixLieHom_apply]
  have hmatrix : (U).val.map (tangentFunctional B ((γ).tangent D)) =
      -((U).val.map (tangentFunctional B D)).conjTranspose := by
    ext i j
    change tangentFunctional B ((γ).tangent D) ((U).val i j) =
      -conj (tangentFunctional B D ((U).val j i))
    rw [← (γ).functional_tangent D]
    change conj (tangentFunctional B D ((γ).equiv ((U).val i j))) = _
    rw [quaternionicCompactUniversal_conjugation]
    have ha := LinearMap.congr_fun (tangentFunctional_comp_antipode D) ((U).val j i)
    change tangentFunctional B D (HopfAlgebra.antipode ℂ ((U).val j i)) =
      -tangentFunctional B D ((U).val j i) at ha
    rw [ha, map_neg]
  rw [hmatrix, map_neg]
  congr 1

end ClassicalFPP.SectionFive
