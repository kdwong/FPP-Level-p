import ClassicalFPP.SectionFourCentralOrdinaryFrameAdjoint
import ClassicalFPP.SectionFourCentralOrdinaryUniversalFibers
import ClassicalFPP.SectionFourCentralOrdinaryPlaneCompact

/-! Universal conjugation on an actual paired general linear factor. -/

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

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "A" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "P" => centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform

private def fiberAmbient : L →ₗ[ℂ] g :=
  (G).levi.incl.toLinearMap.comp (E).toLinearMap

local notation "ι" => fiberAmbient s hs hpos mu hmu hlen hform

private theorem fiberAmbient_coaction :
    ((ι).rTensor B).comp (P).adjoint.coact =
      (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact.comp (ι) := by
  letI := (A).adjoint
  letI := (P).adjoint
  have hE : ((E).toLinearMap.rTensor B).comp (P).adjoint.coact =
      (A).adjoint.coact.comp (E).toLinearMap :=
    (transportHom (A).adjoint (E).toLinearEquiv).map_coact
  have hA := centralOriginalOrdinaryLeviPair_adjoint s hs hpos mu hmu hlen hform
  change (((G).levi.incl.toLinearMap.comp (E).toLinearMap).rTensor B).comp _ = _
  rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hE, ← LinearMap.comp_assoc, hA,
    LinearMap.comp_assoc]
  rfl

private theorem fiberAmbient_matrix (F : L) :
    centralRealSplitMatrixLinear s hs ((ι) F) =
      Matrix.fromBlocks (centralOrdinaryCompactFiberAssembly s hs F) 0 0
        (-(centralOrdinaryCompactFiberAssembly s hs F).transpose) := by
  exact congrArg Subtype.val (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs F)

private theorem plane_matrix_restrict (q : Fin (n - s)) (hq : q.val < s) (F : L) :
    centralOrdinaryPlaneLieProjection s hs q hq F =
      (centralRealSplitMatrixLinear s hs ((ι) F)).submatrix
        (fun i ↦ Sum.inl (centralOrdinaryPlaneIndex s hs q hq i).val)
        (fun i ↦ Sum.inl (centralOrdinaryPlaneIndex s hs q hq i).val) := by
  rw [fiberAmbient_matrix]
  have h := centralOrdinaryCompactFiberAssembly_submatrix s hs F q
  ext i l
  exact (congrFun (congrFun h (centralOrdinaryPlaneIndex s hs q hq i))
    (centralOrdinaryPlaneIndex s hs q hq l)).symm

private theorem plane_matrix_tensor_restrict
    (q : Fin (n - s)) (hq : q.val < s) (t : L ⊗[ℂ] B) :
    matrixScalarExtension (centralOrdinaryPlaneLieProjection s hs q hq).toLinearMap t =
      (matrixScalarExtension (centralRealSplitMatrixLinear s hs) ((ι).rTensor B t)).submatrix
        (fun i ↦ Sum.inl (centralOrdinaryPlaneIndex s hs q hq i).val)
        (fun i ↦ Sum.inl (centralOrdinaryPlaneIndex s hs q hq i).val) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu =>
      simp only [map_add, ht, hu, Matrix.submatrix_add]
      rfl
  | tmul F z =>
      rw [LinearMap.rTensor_tmul, matrixScalarExtension_tmul, matrixScalarExtension_tmul]
      have h := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦
        z • Z.map (algebraMap ℂ B))
        (plane_matrix_restrict s hs hpos mu hmu hlen hform q hq F)
      exact h

/-- The full actual rational adjoint coaction on a paired general linear
factor is conjugation by its exact universal orthogonal matrix. -/
theorem centralOrdinaryPlaneLieProjection_adjoint_matrix
    (q : Fin (n - s)) (hq : q.val < s) (F : L) :
    matrixScalarExtension (centralOrdinaryPlaneLieProjection s hs q hq).toLinearMap
        ((P).adjoint.coact F) =
      centralOrdinaryPlaneCompactCoefficient s hs q hq *
        (centralOrdinaryPlaneLieProjection s hs q hq F).map (algebraMap ℂ B) *
        (centralOrdinaryPlaneCompactCoefficient s hs q hq).transpose := by
  let c : ℂ →ₐ[ℝ] B := IsScalarTower.toAlgHom ℝ ℂ B
  have hF : (centralRealSplitMatrixLinear s hs ((ι) F)).map (algebraMap ℂ B) =
      Matrix.fromBlocks
        (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).map c)) 0 0
        (-(centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).map c)).transpose) := by
    rw [fiberAmbient_matrix]
    change (Matrix.fromBlocks (centralOrdinaryCompactFiberAssembly s hs F) 0 0
      (-(centralOrdinaryCompactFiberAssembly s hs F).transpose)).map c = _
    rw [Matrix.fromBlocks_map, Matrix.map_neg, Matrix.transpose_map,
      Matrix.map_zero c (map_zero c), centralOrdinaryCompactFiberAssembly_map]
    exact map_neg c
  have ht := plane_matrix_tensor_restrict s hs hpos mu hmu hlen hform q hq
    ((P).adjoint.coact F)
  have hι := LinearMap.congr_fun (fiberAmbient_coaction s hs hpos mu hmu hlen hform) F
  dsimp only [LinearMap.comp_apply] at hι
  rw [hι,
    centralRealSplitMatrixLinear_coaction_conjugation,
    centralOrdinaryComplexFiberCoefficient_assembly, hF, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, centralFiberAssembly_symplectic_conjugation] at ht
  let K := centralOrdinaryComplexFiberCoefficient s hs
  let H := fun q ↦ K q * (F q).map c * (K q).transpose
  have hH := centralOrdinaryCompactFiberAssembly_submatrix s hs H q
  have hrestrict : (Matrix.fromBlocks (centralOrdinaryCompactFiberAssembly s hs H) 0 0
      (-(centralOrdinaryCompactFiberAssembly s hs H).transpose)).submatrix
        (fun i ↦ Sum.inl (centralOrdinaryPlaneIndex s hs q hq i).val)
        (fun i ↦ Sum.inl (centralOrdinaryPlaneIndex s hs q hq i).val) =
      (H q).submatrix (centralOrdinaryPlaneIndex s hs q hq)
        (centralOrdinaryPlaneIndex s hs q hq) := by
    ext i l
    exact congrFun (congrFun hH (centralOrdinaryPlaneIndex s hs q hq i))
      (centralOrdinaryPlaneIndex s hs q hq l)
  rw [hrestrict] at ht
  refine ht.trans ?_
  change (Matrix.reindexRingEquiv B (centralOrdinaryPlaneIndex s hs q hq).symm)
      (K q * (F q).map c * (K q).transpose) = _
  rw [map_mul, map_mul]
  rfl

end ClassicalFPP.SectionFour
