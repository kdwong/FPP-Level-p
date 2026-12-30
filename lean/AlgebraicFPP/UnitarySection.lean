import AlgebraicFPP.UnitaryRectangularSpace

/-! A linear section for a pair of rectangular blocks. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

/-- A maximal matching of coordinates in the two rows. Each axis is
represented by one coordinate in each row. Unmatched coordinates, if
any, all lie in the same row. -/
structure Frame (s : I → Bool) (J : Type) where
  axis : J × Bool ↪ I
  side : ∀ i, s (axis i) = i.2
  maximal : ∀ i j, s i ≠ s j → i ∈ Set.range axis ∨ j ∈ Set.range axis

def other (a : J × Bool) : J × Bool := (a.1,!a.2)

@[simp] theorem other_other (a : J × Bool) : other (other a) = a := by simp [other]

@[simp] theorem other_ne (a : J × Bool) : other a ≠ a := by
  rcases a with ⟨j,b⟩
  cases b <;> simp [other]

namespace Frame
variable (T : Frame s J)

def mat (a b : J × Bool) : M := Matrix.single (T.axis a) (T.axis b) 1

theorem mat_mul (a b c d : J × Bool) :
    T.mat a b * T.mat c d = if b = c then T.mat a d else 0 := by
  by_cases h : b = c
  · subst c
    simp [mat]
  rw [if_neg h]
  exact Matrix.single_mul_single_of_ne _ _ _ _ (fun e ↦ h (T.axis.injective e)) _

theorem mat_compact (a b : J × Bool) (h : a.2 = b.2) : T.mat a b ∈ compact s :=
  single_compact _ _ (by rw [T.side,T.side,h]) _

def root (a : J × Bool) : M := T.mat a (other a)

theorem root_tangent (a : J × Bool) : T.root a ∈ tangent s := by
  apply single_tangent
  rw [T.side,T.side]
  cases a with
  | mk j b => cases b <;> simp [other]

def direction (j : J) := T.root (j,false) + T.root (j,true)

/-- The linear section with one symmetric pair of entries for each
matched pair of coordinates. -/
def sectionMap : (J → ℂ) →ₗ[ℂ] (M) where
  toFun x := ∑ i : J × Bool, x i.1 • T.root i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem sectionMap_sum (x : J → ℂ) :
    T.sectionMap x = ∑ i : J × Bool, x i.1 • T.root i := rfl

theorem sectionMap_directions (x : J → ℂ) :
    T.sectionMap x = ∑ i, x i • T.direction i := by
  rw [sectionMap_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_bool,direction,smul_add,add_comm]

theorem sectionMap_mem (x : J → ℂ) : T.sectionMap x ∈ tangent s := by
  rw [sectionMap_sum]
  exact (tangent s).sum_mem fun i _ ↦ (tangent s).smul_mem (x i.1) (T.root_tangent i)

end Frame
end UnitarySection

end ClassicalFPP
