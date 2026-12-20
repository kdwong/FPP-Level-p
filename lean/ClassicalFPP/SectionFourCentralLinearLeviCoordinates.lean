import ClassicalFPP.OrdinaryLinearLeviCoordinates
import ClassicalFPP.SectionFourCentralOrdinaryPlaneAdjointMatrix
import ClassicalFPP.SectionFourCentralOrdinaryPlaneIsotropic

/-! The direct linear-Levi presentation of the actual central ordinary
Levi, using its existing Lie equivalence and full compact fiber points. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Idx" => Fin n ⊕ Fin n
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform

theorem centralLinearLevi_plane_iff (q : Fin (n - s)) :
    Fintype.card (Fib q) = 2 ↔ q.val < s := by
  rw [centralSplitAxis_fiber_card]
  by_cases hq : q.val < s <;> simp [hq]

/-- The paired factors of the ordinary Levi are indexed by their first axes. -/
def centralLinearLeviPlaneEquiv : Fin s ≃ LinearLeviPlaneIndices (Fib) where
  toFun i := ⟨Fin.castLE (by omega) i, (centralLinearLevi_plane_iff s hs _).mpr i.isLt⟩
  invFun q := ⟨q.val.val, (centralLinearLevi_plane_iff s hs q.val).mp q.prop⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

private def fiberProjection (q : Fin (n - s)) :
    (G).levi →ₗ[ℂ] Matrix (Fib q) (Fib q) ℂ :=
  (LinearMap.proj q).comp (E).symm.toLinearMap

private theorem fiber_matrix (X : (G).levi) (q : Fin (n - s)) :
    fiberProjection s hs hpos mu hmu hlen hform q X =
      (centralRealSplitMatrixLinear s hs X.val).submatrix
        (fun i : Fib q ↦ Sum.inl i.val) (fun i : Fib q ↦ Sum.inl i.val) := by
  let F := (E).symm X
  have h := congrArg Subtype.val (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs F)
  rw [(E).apply_symm_apply] at h
  change centralRealSplitMatrixLinear s hs X.val = Matrix.fromBlocks
    (centralOrdinaryCompactFiberAssembly s hs F) 0 0
    (-(centralOrdinaryCompactFiberAssembly s hs F).transpose) at h
  change F q = (centralRealSplitMatrixLinear s hs X.val).submatrix _ _
  rw [h]
  ext i k
  exact (congrFun (congrFun (centralOrdinaryCompactFiberAssembly_submatrix s hs F q) i) k).symm

private theorem fiber_tensor_matrix (q : Fin (n - s)) (t : (G).levi ⊗[ℂ] B) :
    matrixScalarExtension (fiberProjection s hs hpos mu hmu hlen hform q) t =
      (matrixScalarExtension (centralRealSplitMatrixLinear s hs)
        ((G).levi.incl.toLinearMap.rTensor B t)).submatrix
          (fun i : Fib q ↦ Sum.inl i.val) (fun i : Fib q ↦ Sum.inl i.val) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu =>
      simp only [map_add, ht, hu, Matrix.submatrix_add]
      rfl
  | tmul X z =>
      rw [LinearMap.rTensor_tmul, matrixScalarExtension_tmul, matrixScalarExtension_tmul]
      exact congrArg (fun M : Matrix (Fib q) (Fib q) ℂ ↦ z • M.map (algebraMap ℂ B))
        (fiber_matrix s hs hpos mu hmu hlen hform X q)

theorem centralOriginalOrdinaryLevi_fiber_adjoint_matrix
    (X : (G).levi) (q : Fin (n - s)) :
    matrixScalarExtension (fiberProjection s hs hpos mu hmu hlen hform q)
        ((P).adjoint.coact X) =
      centralOrdinaryComplexFiberCoefficient s hs q *
        (((E).symm X) q).map (algebraMap ℂ B) *
        (centralOrdinaryComplexFiberCoefficient s hs q).transpose := by
  let F := (E).symm X
  let c : ℂ →ₐ[ℝ] B := IsScalarTower.toAlgHom ℝ ℂ B
  have hF : (centralRealSplitMatrixLinear s hs X.val).map (algebraMap ℂ B) =
      Matrix.fromBlocks
        (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).map c)) 0 0
        (-(centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).map c)).transpose) := by
    have h := congrArg Subtype.val (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs F)
    rw [(E).apply_symm_apply] at h
    change centralRealSplitMatrixLinear s hs X.val = Matrix.fromBlocks
      (centralOrdinaryCompactFiberAssembly s hs F) 0 0
      (-(centralOrdinaryCompactFiberAssembly s hs F).transpose) at h
    rw [h]
    change (Matrix.fromBlocks (centralOrdinaryCompactFiberAssembly s hs F) 0 0
      (-(centralOrdinaryCompactFiberAssembly s hs F).transpose)).map c = _
    rw [Matrix.fromBlocks_map, Matrix.map_neg, Matrix.transpose_map,
      Matrix.map_zero c (map_zero c), centralOrdinaryCompactFiberAssembly_map]
    exact map_neg c
  have ht := fiber_tensor_matrix s hs hpos mu hmu hlen hform q ((P).adjoint.coact X)
  have hi := LinearMap.congr_fun
    (centralOriginalOrdinaryLeviPair_adjoint s hs hpos mu hmu hlen hform) X
  dsimp only [LinearMap.comp_apply] at hi
  rw [hi, centralRealSplitMatrixLinear_coaction_conjugation,
    centralOrdinaryComplexFiberCoefficient_assembly] at ht
  change _ = (_ * (centralRealSplitMatrixLinear s hs X.val).map (algebraMap ℂ B) * _).submatrix _ _ at ht
  rw [hF, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, centralFiberAssembly_symplectic_conjugation] at ht
  exact ht.trans (by
    ext i k
    exact congrFun (congrFun (centralOrdinaryCompactFiberAssembly_submatrix s hs
      (fun q ↦ centralOrdinaryComplexFiberCoefficient s hs q * (F q).map c *
        (centralOrdinaryComplexFiberCoefficient s hs q).transpose) q) i) k)

/-- The presentation required by the direct discrete-series
classification, for the SAME actual ordinary Levi and compact group. -/
def centralLinearLeviCoordinates : LinearLeviCoordinates (Fib) (P) where
  dimensions q := by
    rw [centralSplitAxis_fiber_card]
    split_ifs <;> simp
  planeIndex q := centralOrdinaryPlaneIndex s hs q.val
    ((centralLinearLevi_plane_iff s hs q.val).mp q.property)
  lieEquiv := (E).symm
  matrix := centralOrdinaryRealFiberCoefficient s hs
  points A := centralOrdinaryCompactFiberPointsEquiv s hs A
  points_matrix A _ _ p q := centralOrdinaryRealFiberCoefficient_map s hs p q
  inclusion D q := by
    have h := centralOriginalOrdinaryFiberPair_inclusion s hs hpos mu hmu hlen hform D q
    exact h.trans (congrArg (fun M ↦ M.map (tangentFunctional B D))
      (centralOrdinaryComplexFiberCoefficient_baseChange s hs q))
  adjoint X q := by
    change matrixScalarExtension (fiberProjection s hs hpos mu hmu hlen hform q)
      ((P).adjoint.coact X) = _
    rw [← centralOrdinaryComplexFiberCoefficient_baseChange s hs q]
    exact centralOriginalOrdinaryLevi_fiber_adjoint_matrix s hs hpos mu hmu hlen hform X q
  compact q := centralOrdinaryPlaneIsotropicCoordinate s hs q.val
    ((centralLinearLevi_plane_iff s hs q.val).mp q.property)
  compact_matrix q := by
    simpa only [centralOrdinaryPlaneCompactCoefficient,
      centralOrdinaryComplexFiberCoefficient_baseChange] using
      centralOrdinaryPlaneIsotropicCoordinate_matrix s hs q.val
        ((centralLinearLevi_plane_iff s hs q.val).mp q.property)

/-- The traceless projection on a discrete plane is the traceless part
of the indicated defining block in the mixed frame. -/
theorem centralLinearLevi_plane_matrix (q : LinearLeviPlaneIndices Fib) (X : (G).levi) :
    LinearLeviCoordinates.plane Fib (P) (centralLinearLeviCoordinates s hs hpos mu hmu hlen hform) q X =
      planeTracelessProjection ((centralRealSplitCoordinates s hs X.val).val.submatrix
        (fun i ↦ Sum.inl ((centralLinearLeviCoordinates s hs hpos mu hmu hlen hform).planeIndex q i).val)
        (fun i ↦ Sum.inl ((centralLinearLeviCoordinates s hs hpos mu hmu hlen hform).planeIndex q i).val)) := by
  let e := (centralLinearLeviCoordinates s hs hpos mu hmu hlen hform).planeIndex q
  change planeTracelessProjection ((fiberProjection s hs hpos mu hmu hlen hform q.val X).submatrix e e) = _
  rw [fiber_matrix]
  rfl

end ClassicalFPP.SectionFour
