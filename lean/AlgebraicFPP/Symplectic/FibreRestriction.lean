import AlgebraicFPP.Symplectic.FibreSelection

/-! The direct factor associated with a union of eigenspaces. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} {w : I → ℝ} {u : J → ℝ}

namespace Selection
variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [Fintype I] [Fintype J] (a : Selection w u) (D : Realization L w) (E : Realization M u)

def projection (x : L) : M :=
  (E.onto _ (a.restricted (D.support x))).choose

theorem projection_matrix (x : L) :
    E.matrix (a.projection D E x) = restrict a.equiv (D.matrix x) :=
  (E.onto _ (a.restricted (D.support x))).choose_spec

def extension (x : M) : L :=
  (D.onto _ (a.extended (E.support x))).choose

theorem extension_matrix (x : M) :
    D.matrix (a.extension D E x) = extend a.equiv (E.matrix x) :=
  (D.onto _ (a.extended (E.support x))).choose_spec

def project : L →ₗ⁅ℂ⁆ M where
  toFun := a.projection D E
  map_add' x y := by
    apply E.inj
    rw [map_add,projection_matrix,projection_matrix,projection_matrix,map_add]
    rfl
  map_smul' c x := by
    apply E.inj
    rw [map_smul,projection_matrix,projection_matrix,map_smul]
    rfl
  map_lie' {x y} := by
    apply E.inj
    rw [projection_matrix,E.matrix.map_lie,projection_matrix,projection_matrix,
      D.matrix.map_lie,Ring.lie_def,Ring.lie_def]
    change restrict a.equiv (D.matrix x * D.matrix y) -
      restrict a.equiv (D.matrix y * D.matrix x) = _
    rw [restrict_mul a.equiv _ _ (a.coarse (D.support x)),
      restrict_mul a.equiv _ _ (a.coarse (D.support y))]

def inclusion : M →ₗ⁅ℂ⁆ L where
  toFun := a.extension D E
  map_add' x y := by
    apply D.inj
    rw [map_add,extension_matrix,extension_matrix,extension_matrix,map_add]
    exact map_add (includeMatrix a.equiv) _ _
  map_smul' c x := by
    apply D.inj
    rw [map_smul,extension_matrix,extension_matrix,map_smul]
    exact map_smul (includeMatrix a.equiv) _ _
  map_lie' {x y} := by
    apply D.inj
    rw [D.matrix.map_lie,extension_matrix,extension_matrix,extension_matrix,E.matrix.map_lie]
    exact (includeMatrix a.equiv).map_lie _ _

theorem section_apply (x : M) : a.project D E (a.inclusion D E x) = x := by
  apply E.inj
  change E.matrix (a.projection D E (a.extension D E x)) = _
  rw [projection_matrix,extension_matrix,restrict_extend]

theorem commutes (x : M) (y : L) (hy : a.project D E y = 0) :
    ⁅a.inclusion D E x,y⁆ = 0 := by
  apply D.inj
  rw [D.matrix.map_lie, map_zero]
  have hr : restrict a.equiv (D.matrix y) = 0 :=
    (a.projection_matrix D E y).symm.trans ((congrArg E.matrix hy).trans (map_zero _))
  change ⁅D.matrix (a.extension D E x),D.matrix y⁆ = 0
  rw [extension_matrix]
  exact orthogonal a.equiv (extend_inside a.equiv _) (a.coarse (D.support y)) hr

def product : (M × (a.project D E).ker) ≃ₗ⁅ℂ⁆ L :=
  productOfSection (a.project D E) (a.inclusion D E) (a.section_apply D E) (a.commutes D E)

theorem product_first (y : L) : E.matrix (((a.product D E).symm y).1) =
    restrict a.equiv (D.matrix y) := a.projection_matrix D E y

theorem product_axis (x : M) : a.product D E (x,0) = a.inclusion D E x :=
  productOfSection_axis (a.project D E) (a.inclusion D E) (a.section_apply D E) (a.commutes D E) x

theorem product_matrix (x : M) :
    D.matrix (a.product D E (x,0)) = extend a.equiv (E.matrix x) := by
  rw [product_axis]
  exact a.extension_matrix D E x

end Selection
end ClassicalFPP.PolarRestriction.Fibre
