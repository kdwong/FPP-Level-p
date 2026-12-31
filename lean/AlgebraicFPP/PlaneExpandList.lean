import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockCoordinates

/-! Restriction to a list of planes and extension by zero or by the identity. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PairedLines
open SectionSeven.PlaneTensor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r n : ℕ} (b : Fin n ↪ Fin r)
local notation "s" => Fin n × Bool
local notation "t" => Fin r × Bool
local notation "π₀" => positiveList b
local notation "U" => cols (π₀) 1


def expandBlock (Y : Matrix (s) (s) ℂ) := (U) * Y * (U)ᵀ
def extendBlock (Y : Matrix (s) (s) ℂ) := 1 + expandBlock b (Y - 1)

theorem expand_on (Y : Matrix (s) (s) ℂ) (i j : s) :
    expandBlock b Y ((π₀) i) ((π₀) j) = Y i j := by
  simp [expandBlock,Matrix.mul_apply,cols,ite_mul,mul_ite]

theorem expand_off (Y : Matrix (s) (s) ℂ) (i : t) (hi : i.1 ∉ Set.range b) (j : t) :
    expandBlock b Y i j = 0 := by
  have ne (k : s) : i ≠ (π₀) k := fun h ↦ hi ⟨k.1,congrArg Prod.fst h.symm⟩
  simp [expandBlock,Matrix.mul_apply,cols,ne]

theorem extend_on (Y : Matrix (s) (s) ℂ) (i j : s) :
    extendBlock b Y ((π₀) i) ((π₀) j) = Y i j := by
  simp [extendBlock,expand_on,one_apply]

theorem extend_off (Y : Matrix (s) (s) ℂ) (i : t) (hi : i.1 ∉ Set.range b) (j : t) :
    extendBlock b Y i j = (1 : Matrix (t) (t) ℂ) i j := by
  rw [extendBlock,Matrix.add_apply,expand_off b _ i hi,add_zero]

theorem expand_transpose (Y : Matrix (s) (s) ℂ) : (expandBlock b Y)ᵀ = expandBlock b Yᵀ := by
  simp only [expandBlock,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem expand_mul (Y Z : Matrix (s) (s) ℂ) :
    expandBlock b Y * expandBlock b Z = expandBlock b (Y * Z) := by
  simp only [expandBlock,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (U)ᵀ (U), unit_cols (σ := 1) (π₀) (fun _ ↦ one_mul _),Matrix.one_mul]

theorem extend_orthogonal {Y : Matrix (s) (s) ℂ} (hy : Yᵀ * Y = 1) :
    (extendBlock b Y)ᵀ * extendBlock b Y = 1 := by
  rw [extendBlock,transpose_add,transpose_one,expand_transpose,transpose_sub,transpose_one,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,expand_mul,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hy]
  simp only [expandBlock,Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem expand_plane (Y : Matrix (s) (s) ℂ) (hy : IsPlaneBlock Y) :
    IsPlaneBlock (expandBlock b Y) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  by_cases hi : i ∈ Set.range b
  · by_cases hj : j ∈ Set.range b
    · obtain ⟨a,rfl⟩ := hi
      obtain ⟨z,rfl⟩ := hj
      exact (expand_on b Y (a,u) (z,v)).trans
        (hy _ _ (fun e ↦ h (congrArg b e)))
    change (expandBlock b Y)ᵀ (j,v) (i,u) = 0
    rw [expand_transpose]
    exact expand_off b _ _ hj _
  exact expand_off b _ _ hi _

theorem extend_plane (Y : Matrix (s) (s) ℂ) (hy : IsPlaneBlock Y) :
    IsPlaneBlock (extendBlock b Y) := by
  intro i j h
  rw [extendBlock,Matrix.add_apply,one_apply,if_neg (fun e ↦ h (congrArg Prod.fst e)),zero_add]
  refine expand_plane b _ ?_ i j h
  intro u v huv
  rw [Matrix.sub_apply,hy u v huv,one_apply,if_neg (fun e ↦ huv (congrArg Prod.fst e)),sub_zero]

#print axioms extend_plane
end ClassicalFPP.OrdinaryGrading.PairedLines
