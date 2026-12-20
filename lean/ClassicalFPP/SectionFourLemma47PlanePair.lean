import ClassicalFPP.SectionFourLemma47FibreMatrixAction
import ClassicalFPP.SectionFourLemma47CompactSmallFactors
import ClassicalFPP.SectionFourCentralOrdinaryPlaneDifferential
import ClassicalFPP.SectionFourPlaneRationalAdjointMatrix
import ClassicalFPP.SectionFourPlaneDiscreteRationalModule
import ClassicalFPP.SectionFourPlaneTracelessScalarExtension
import ClassicalFPP.SectionFourPlaneIsotropicConjugation

/-! The discrete-series plane pairs of the enlarged split Levi. -/

noncomputable section

open Matrix Module LieAlgebra TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
  (j : J) (f : I j ≃ Fin 2)

local notation "w" => lemma47SplitAxis I e d
local notation "P" => lemma47SplitLeviPair w
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "L" => lemma47OriginalSplitLeviLie n w
local notation "α" => f.symm.trans (lemma47PositiveSplitFibreEquiv I e d hd he j)
local notation "D" => lemma47SplitFibreDefiningModule w (d j)
local notation "b" => (lemma47SplitFibreDefiningBasis w (d j)).reindex (α).symm

private def splitPlaneCoefficients : Matrix (Fin 2) (Fin 2) B :=
  Matrix.reindex f f (lemma47SplitPositiveCoefficients I e d hd he j)

private def splitPlaneLieProjection : L →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ f).toAlgHom.toLieHom.comp
    (lemma47SplitPositiveLieProjection I e d hd he j)

/-- The derived plane projection to the Lie algebra acting on the
discrete series of lowest circle degree $k$. -/
def lemma47SplitDerivedPlaneProjection : L →ₗ⁅ℂ⁆ planeLie :=
  planeTracelessProjection.comp (splitPlaneLieProjection I e d hd he j f)

private theorem splitPlaneCoefficients_orthogonal :
    (splitPlaneCoefficients I e d hd he j f).transpose * splitPlaneCoefficients I e d hd he j f = 1 := by
  have h := congrArg (Matrix.reindexRingEquiv B f)
    (lemma47SplitPositiveCoefficients_orthogonal I e d hd he j)
  simp only [map_mul, map_one, Matrix.coe_reindexRingEquiv] at h
  rw [← Matrix.transpose_reindex] at h
  exact h

private theorem splitPlaneCoefficients_basis :
    letI := (D).coaction
    coefficientMatrix (C := B) (b) = splitPlaneCoefficients I e d hd he j f := by
  let _ := (D).coaction
  have hb : (b) = ((lemma47SplitFibreDefiningBasis w (d j)).reindex
      (lemma47PositiveSplitFibreEquiv I e d hd he j).symm).reindex f := by
    ext i
    simp only [Basis.reindex_apply]
    rfl
  rw [hb, coefficientMatrix_reindex, lemma47SplitPositiveCoefficients_basis]
  rfl

omit [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J] in
private theorem splitPlaneLieProjection_basis (x : L) :
    LinearMap.toMatrix (b) (b) ((D).action x) = splitPlaneLieProjection I e d hd he j f x := by
  rw [lemma47SplitFibreDefiningBasis_action]
  rfl

private theorem splitPlaneLieProjection_adjoint_matrix (x : L) :
    let M := (splitPlaneLieProjection I e d hd he j f).toLinearMap
    let A := splitPlaneCoefficients I e d hd he j f
    matrixScalarExtension M ((P).adjoint.coact x) =
      A * (M x).map (algebraMap ℂ B) * A.transpose := by
  dsimp only
  let A := splitPlaneCoefficients I e d hd he j f
  have ha := mul_eq_one_comm.mp (splitPlaneCoefficients_orthogonal I e d hd he j f)
  have h := PairModule.adjoint_actionMatrix_mul (D) (b) x
  dsimp only at h
  rw [splitPlaneCoefficients_basis I e d hd he j f] at h
  have hM : (LinearMap.toMatrix (b) (b)).toLinearMap.comp (D).action.toLinearMap =
      (splitPlaneLieProjection I e d hd he j f).toLinearMap :=
    LinearMap.ext (splitPlaneLieProjection_basis I e d hd he j f)
  rw [hM] at h
  have hh := congrArg (fun W : Matrix (Fin 2) (Fin 2) B ↦ W * A.transpose) h
  simpa only [A, Matrix.mul_assoc, ha, mul_one] using hh

private theorem splitIsotropicLieMatrix_injective : Function.Injective planeIsotropicLieMatrix := by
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

/-- The actual derived plane projection intertwines the entire
rational compact adjoint coaction. -/
theorem lemma47SplitDerivedPlaneProjection_adjoint
    :
    let φ := lemma47SplitPlaneCoordinate I e d hd he j f
    let p := lemma47SplitDerivedPlaneProjection I e d hd he j f
    (p.toLinearMap.rTensor B).comp (P).adjoint.coact =
      (coordinateRestrictedPair planeRationalPair φ).adjoint.coact.comp p.toLinearMap := by
  let φ := lemma47SplitPlaneCoordinate I e d hd he j f
  let p := lemma47SplitDerivedPlaneProjection I e d hd he j f
  let a := splitPlaneCoefficients I e d hd he j f
  let c := algebraMap ℂ B
  let S := planeIsotropicChange.map c
  let T := planeIsotropicChangeInverse.map c
  let J := planeOrthogonalIsotropicForm.map c
  let Y := T * a * S
  let u := (splitPlaneLieProjection I e d hd he j f).toLinearMap
  let v := (LieSubalgebra.incl planeLie).toLinearMap.comp p.toLinearMap
  have ha : a.transpose * a = 1 :=
    splitPlaneCoefficients_orthogonal I e d hd he j f
  have hfconst (Z : Matrix (Fin 2) (Fin 2) ℂ) :
      (Z.map (algebraMap ℂ O)).map φ = Z.map c := by
    ext i l
    exact φ.toAlgHom.commutes (Z i l)
  have hfM : planeOrthogonalGenericMatrix.map φ = Y :=
    lemma47SplitPlaneCoordinate_matrix I e d hd he j f
  have hright (X : planeLie) :
      matrixScalarExtension planeIsotropicLieMatrix
        ((coordinateRestrictedPair planeRationalPair φ).adjoint.coact X) =
        Y * (planeIsotropicLieMatrix X).map c * (J * Y.transpose * J) := by
    change matrixScalarExtension planeIsotropicLieMatrix
      (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap
        (planeOrthogonalAdjoint.coact X)) = _
    rw [matrixScalarExtension_coefficients, planeOrthogonalAdjoint_isotropic_matrix]
    change (planeOrthogonalGenericMatrix *
      (planeIsotropicLieMatrix X).map (algebraMap ℂ O) *
      (planeOrthogonalIsotropicForm.map (algebraMap ℂ O) *
        planeOrthogonalGenericMatrix.transpose *
        planeOrthogonalIsotropicForm.map (algebraMap ℂ O))).map φ = _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      hfconst, hfconst, Matrix.transpose_map, hfM]
  apply LinearMap.ext
  intro F
  apply matrixScalarExtension_injective planeIsotropicLieMatrix splitIsotropicLieMatrix_injective
  change matrixScalarExtension planeIsotropicLieMatrix
      (p.toLinearMap.rTensor B ((P).adjoint.coact F)) =
    matrixScalarExtension planeIsotropicLieMatrix
      ((coordinateRestrictedPair planeRationalPair φ).adjoint.coact (p F))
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
      rw [splitPlaneLieProjection_adjoint_matrix]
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



/-- The plane projection agrees with the full compact tangent inclusion. -/
theorem lemma47SplitDerivedPlaneProjection_inclusion :
    let φ := lemma47SplitPlaneCoordinate I e d hd he j f
    let p := lemma47SplitDerivedPlaneProjection I e d hd he j f
    p.comp (P).inclusion = (coordinateRestrictedPair planeRationalPair φ).inclusion := by
  let φ := lemma47SplitPlaneCoordinate I e d hd he j f
  let p := lemma47SplitDerivedPlaneProjection I e d hd he j f
  apply LieHom.ext
  intro E
  let v := coordinateTangentMap φ E
  let t := tangentFunctional B E
  let a := tangentFunctional O v (planeOrthogonalGenericMatrix 0 0)
  have heq : planeOrthogonalGenericMatrix.map (tangentFunctional O v) =
      (planeOrthogonalGenericMatrix.map φ).map t := by
    ext i k
    exact LinearMap.congr_fun (coordinateTangentMap_functional φ E) (planeOrthogonalGenericMatrix i k)
  change planeOrthogonalGenericMatrix.map (tangentFunctional O v) =
    (planeOrthogonalGenericMatrix.map (lemma47SplitPlaneCoordinate I e d hd he j f)).map t at heq
  rw [lemma47SplitPlaneCoordinate_matrix, matrix_linearMap_mul_const, matrix_linearMap_const_mul] at heq
  have hv : planeOrthogonalGenericMatrix.map (tangentFunctional O v) =
      Matrix.diagonal ![a, -a] := by
    obtain ⟨hb, hc, hd⟩ := planeOrthogonal_tangent_entries v
    ext i k
    fin_cases i <;> fin_cases k
    · rfl
    · exact hb
    · exact hc
    · exact hd
  change planeTracelessProjection (splitPlaneLieProjection I e d hd he j f ((P).inclusion E)) =
    a • planeH
  have ht := PairModule.tangent_actionMatrix (D) (b) E
  dsimp only at ht
  rw [splitPlaneLieProjection_basis, splitPlaneCoefficients_basis] at ht
  rw [ht]
  exact planeIsotropicChange_traceless _ a (heq.symm.trans hv)

/-- The original discrete series on a split plane as a module for the
actual Levi pair, including the action of the compact reflection. -/
def lemma47SplitDiscretePlaneModule (k : ℕ) (hk : 0 < k) : PairModule (P) :=
  PairModule.inflate (lemma47SplitDerivedPlaneProjection I e d hd he j f)
    (lemma47SplitDerivedPlaneProjection_inclusion I e d hd he j f)
    (lemma47SplitDerivedPlaneProjection_adjoint I e d hd he j f)
    (PairModule.restrictCompact
      (coordinatePairRestriction planeRationalPair (lemma47SplitPlaneCoordinate I e d hd he j f))
      (planeDiscreteRationalModule k hk))

end ClassicalFPP.SectionFour
