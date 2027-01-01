import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneFibre
import AlgebraicFPP.RealFullDifferential

/-! The full matrix coordinates in the ordinary flag with two-dimensional blocks. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option maxRecDepth 2900

namespace ClassicalFPP.SectionNine.TypeBD
open SectionFour.RealPlane ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m : ℕ} {J K g t : Type} [Group J] [Group K]
  [LieRing g] [LieAlgebra ℂ g] [LieRing t] [LieAlgebra ℂ t]
  {P : HarishChandraPair K g} {Q : HarishChandraPair J t}
  (C : ReflectionPair P Q)

abbrev PlaneMatrix (m : ℕ) := Matrix (Fin 2 × Fin (m+1)) (Fin 2 × Fin (m+1)) ℂ

/-- The full group in the basis adapted to the plane flag. The
projection to the special linear Lie algebra divides out the scalars. -/
structure PlaneFrame (m : ℕ) where
  matrix : t ≃ₗ⁅ℂ⁆ PlaneMatrix m
  r : J →* (PlaneMatrix m)ˣ
  j : PlaneProduct m →* J
  block (s) : (r (j s)).val = blockDiagonal
    (fun a ↦ planeOrthogonalGenericMatrix.map (s a).ofConv)
  determinant (k) : C.cosets.det k = (r k).val.det
  action (k x) : matrix (Q.adjoint k x) = (r k).val * matrix x * ((r k)⁻¹).val
  scalar (x) : C.p x = 0 ↔ ∃ z : ℂ, matrix x = z • (1 : PlaneMatrix m)

namespace PlaneFrame
variable {C} (F : PlaneFrame C m)

def traces (a : Fin (m+1)) : t →ₗ[ℂ] ℂ where
  toFun x := F.matrix x (0,a) (0,a) + F.matrix x (1,a) (1,a)
  map_add' x y := by simp only [map_add, Matrix.add_apply]; abel
  map_smul' z x := by simp only [map_smul, Matrix.smul_apply, RingHom.id_apply, smul_add]

theorem determinant_product : PlaneProduct.BlockDeterminant C.cosets F.j :=
  PlaneProduct.IsBlockInclusion.determinant C.cosets F.j
    ⟨fun k ↦ (F.r k).val,F.determinant,F.block⟩

theorem equal_scalar_traces (x : t) (hx : C.p x = 0) (a : Fin (m+1)) :
    F.traces a x = F.traces 0 x := by
  obtain ⟨z,hz⟩ := (F.scalar x).mp hx
  simp [traces,hz]

include F in
theorem scalar_central (x y : t) (hy : C.p y = 0) : ⁅x,y⁆ = 0 := by
  obtain ⟨z,hz⟩ := (F.scalar y).mp hy
  apply F.matrix.injective
  change F.matrix ⁅x,y⁆ = F.matrix 0
  rw [F.matrix.map_lie,map_zero,hz,lie_smul]
  simp [LieRing.of_associative_ring_bracket]

include F in
theorem scalar_stable (k : J) (y : t) (hy : C.p y = 0) : C.p (Q.adjoint k y) = 0 := by
  obtain ⟨z,hz⟩ := (F.scalar y).mp hy
  apply (F.scalar _).mpr
  refine ⟨z,?_⟩
  rw [F.action,hz,mul_smul_comm,mul_one,smul_mul_assoc,Units.mul_inv]

#print axioms determinant_product
#print axioms scalar_central
end PlaneFrame
end ClassicalFPP.SectionNine.TypeBD
