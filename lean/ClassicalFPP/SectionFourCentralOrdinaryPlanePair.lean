import ClassicalFPP.SectionFourCentralOrdinaryPlaneAdjointMatrix
import ClassicalFPP.SectionFourCentralOrdinaryPlaneDifferential
import ClassicalFPP.SectionFourPlaneRationalAdjointMatrix
import ClassicalFPP.SectionFourPlaneDiscreteRationalModule
import ClassicalFPP.SectionFourPlaneTracelessScalarExtension
import ClassicalFPP.SectionFourPlaneIsotropicConjugation
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The discrete plane module on the actual ordinary Levi, with its
full rational compact action and original infinitesimal action. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isotropicLieMatrix_injective : Function.Injective planeIsotropicLieMatrix := by
  intro X Y h
  apply Subtype.ext
  have hST : planeIsotropicChange * planeIsotropicChangeInverse = 1 :=
    mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
  have he := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦
    planeIsotropicChange * Z * planeIsotropicChangeInverse) h
  change planeIsotropicChange *
      (planeIsotropicChangeInverse * X.val * planeIsotropicChange) *
      planeIsotropicChangeInverse = planeIsotropicChange *
      (planeIsotropicChangeInverse * Y.val * planeIsotropicChange) *
      planeIsotropicChangeInverse at he
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc planeIsotropicChange
    planeIsotropicChangeInverse, hST, Matrix.one_mul, Matrix.mul_one] using he

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "P" => centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform

/-- The actual derived plane projection intertwines the entire
rational compact adjoint coaction. -/
theorem centralOrdinaryDerivedPlaneProjection_adjoint
    (q : Fin (n - s)) (hq : q.val < s) :
    let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
    let p := centralOrdinaryDerivedPlaneProjection s hs q hq
    (p.toLinearMap.rTensor B).comp (P).adjoint.coact =
      (coordinateRestrictedPair planeRationalPair f).adjoint.coact.comp p.toLinearMap := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  let p := centralOrdinaryDerivedPlaneProjection s hs q hq
  let a := centralOrdinaryPlaneCompactCoefficient s hs q hq
  let c := algebraMap ℂ B
  let S := planeIsotropicChange.map c
  let T := planeIsotropicChangeInverse.map c
  let J := planeOrthogonalIsotropicForm.map c
  let Y := T * a * S
  let u := (centralOrdinaryPlaneLieProjection s hs q hq).toLinearMap
  let v := (LieSubalgebra.incl planeLie).toLinearMap.comp p.toLinearMap
  have ha : a.transpose * a = 1 :=
    centralOrdinaryPlaneCompactCoefficient_orthogonal s hs q hq
  have hfconst (Z : Matrix (Fin 2) (Fin 2) ℂ) :
      (Z.map (algebraMap ℂ O)).map f = Z.map c := by
    ext i l
    exact f.toAlgHom.commutes (Z i l)
  have hfM : planeOrthogonalGenericMatrix.map f = Y :=
    centralOrdinaryPlaneIsotropicCoordinate_matrix s hs q hq
  have hright (X : planeLie) :
      matrixScalarExtension planeIsotropicLieMatrix
        ((coordinateRestrictedPair planeRationalPair f).adjoint.coact X) =
        Y * (planeIsotropicLieMatrix X).map c * (J * Y.transpose * J) := by
    change matrixScalarExtension planeIsotropicLieMatrix
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
        (planeOrthogonalAdjoint.coact X)) = _
    rw [matrixScalarExtension_coefficients, planeOrthogonalAdjoint_isotropic_matrix]
    change (planeOrthogonalGenericMatrix *
      (planeIsotropicLieMatrix X).map (algebraMap ℂ O) *
      (planeOrthogonalIsotropicForm.map (algebraMap ℂ O) *
        planeOrthogonalGenericMatrix.transpose *
        planeOrthogonalIsotropicForm.map (algebraMap ℂ O))).map f = _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      hfconst, hfconst, Matrix.transpose_map, hfM]
  apply LinearMap.ext
  intro F
  apply matrixScalarExtension_injective planeIsotropicLieMatrix isotropicLieMatrix_injective
  change matrixScalarExtension planeIsotropicLieMatrix
      (p.toLinearMap.rTensor B ((P).adjoint.coact F)) =
    matrixScalarExtension planeIsotropicLieMatrix
      ((coordinateRestrictedPair planeRationalPair f).adjoint.coact (p F))
  have hn := LinearMap.congr_fun (matrixScalarExtension_natural
    planeIsotropicLieMatrix p.toLinearMap) ((P).adjoint.coact F)
  dsimp only [LinearMap.comp_apply] at hn
  rw [hn, hright]
  have hm := matrixScalarExtension_constant_mul v
    (planeIsotropicLieMatrix.comp p.toLinearMap)
    planeIsotropicChangeInverse planeIsotropicChange (fun _ ↦ rfl)
    ((P).adjoint.coact F)
  have ht := planeTracelessMatrix_scalarExtension u ((P).adjoint.coact F)
  have hv : (LieSubalgebra.incl planeLie).toLinearMap.comp
      (planeTracelessProjection.toLinearMap.comp u) = v := by rfl
  rw [hv] at ht
  have hp : planeTracelessMatrix ((u F).map c) = (p F).val.map c := by
    have h := planeTracelessMatrix_scalarExtension u (F ⊗ₜ[ℂ] (1 : B))
    rw [hv, matrixScalarExtension_tmul, matrixScalarExtension_tmul, one_smul, one_smul] at h
    exact h.symm
  calc
    _ = T * matrixScalarExtension v ((P).adjoint.coact F) * S := hm
    _ = T * planeTracelessMatrix (matrixScalarExtension u ((P).adjoint.coact F)) * S := by
      rw [ht]
    _ = T * planeTracelessMatrix (a * (u F).map c * a.transpose) * S := by
      rw [centralOrdinaryPlaneLieProjection_adjoint_matrix]
      rfl
    _ = T * (a * planeTracelessMatrix ((u F).map c) * a.transpose) * S := by
      rw [planeTracelessMatrix_conjugation a _ ha]
    _ = Y * (T * planeTracelessMatrix ((u F).map c) * S) *
        (J * Y.transpose * J) := planeIsotropicChange_conjugation a _ ha
    _ = Y * (planeIsotropicLieMatrix (p F)).map c * (J * Y.transpose * J) := by
      rw [hp]
      congr 2
      change T * (p F).val.map c * S =
        (planeIsotropicChangeInverse * (p F).val * planeIsotropicChange).map c
      rw [Matrix.map_mul, Matrix.map_mul]

/-- The established discrete plane, restricted to the full compact
ordinary Levi and pulled back along its derived plane projection. -/
@[instance_reducible] def centralOrdinaryDiscretePlaneModule
    (q : Fin (n - s)) (hq : q.val < s) (k : ℕ) (hk : 0 < k) : PairModule (P) := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  let p := centralOrdinaryDerivedPlaneProjection s hs q hq
  have hi : p.comp (P).inclusion = (coordinateRestrictedPair planeRationalPair f).inclusion := by
    apply LieHom.ext
    exact centralOrdinaryDerivedPlaneProjection_inclusion s hs hpos mu hmu hlen hform q hq
  exact PairModule.inflate p hi
    (centralOrdinaryDerivedPlaneProjection_adjoint s hs hpos mu hmu hlen hform q hq)
    (PairModule.restrictCompact (coordinatePairRestriction planeRationalPair f)
      (planeDiscreteRationalModule k hk))

theorem centralOrdinaryDiscretePlaneModule_carrier
    (q : Fin (n - s)) (hq : q.val < s) (k : ℕ) (hk : 0 < k) :
    (centralOrdinaryDiscretePlaneModule s hs hpos mu hmu hlen hform q hq k hk).V =
      planeDiscreteCarrier := rfl

end ClassicalFPP.SectionFour
