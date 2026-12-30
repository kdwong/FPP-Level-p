import AlgebraicFPP.UnitarySectionRotation

/-! Tangent directions on a matched pair of coordinates. -/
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
namespace Frame
variable (T : Frame s J)

/-- The sum of the section and the tangent space to the orbit at a
specified point of the section. -/
def orbitSum (x : J → ℂ) : Submodule ℂ (M) where
  carrier := {Y | ∃ y : J → ℂ, ∃ A : compact s, Y = T.sectionMap y + ⁅(compact s).incl A,T.sectionMap x⁆}
  zero_mem' := ⟨0,0,by rw [map_zero,map_zero,zero_lie,zero_add]⟩
  add_mem' := by
    rintro U V ⟨u,A,rfl⟩ ⟨v,B,rfl⟩
    refine ⟨u+v,A+B,?_⟩
    rw [map_add,map_add,add_lie]
    abel
  smul_mem' := by
    rintro c U ⟨u,A,rfl⟩
    refine ⟨c • u,c • A,?_⟩
    rw [map_smul,map_smul,smul_lie,smul_add]

theorem orbit_mem (x : J → ℂ) (A : M) (hA : A ∈ compact s) :
    ⁅A,T.sectionMap x⁆ ∈ T.orbitSum x :=
  ⟨0,⟨A,hA⟩,by rw [map_zero,zero_add]; rfl⟩

theorem direction_mem (x : J → ℂ) (j : J) : T.direction j ∈ T.orbitSum x := by
  refine ⟨Pi.single j 1,0,?_⟩
  rw [map_zero,zero_lie,add_zero,T.sectionMap_directions]
  simp [Pi.single_apply,ite_smul]

theorem diagonal_bracket (x : J → ℂ) (j : J) :
    ⁅T.mat (j,false) (j,false),T.sectionMap x⁆ =
      x j • (T.root (j,false) - T.root (j,true)) := by
  rw [T.sectionMap_directions,lie_sum,Finset.sum_eq_single j]
  · rw [lie_smul,direction,lie_add,T.axis_weight,T.axis_weight]
    simp [pairedWeight,sub_eq_add_neg]
  · intro k _ h
    rw [lie_smul,direction,lie_add,T.axis_weight,T.axis_weight]
    simp [pairedWeight,h]
  simp

/-- The sum and difference of the two opposite root directions both
belong to the orbit sum if the matching coordinate is nonzero. -/
theorem root_mem (x : J → ℂ) (hx : ∀ i, x i ≠ 0) (a : J × Bool) :
    T.root a ∈ T.orbitSum x := by
  rcases a with ⟨j,b⟩
  have hd := T.orbit_mem x _ (T.mat_compact (j,false) (j,false) rfl)
  rw [T.diagonal_bracket] at hd
  have hd' := (T.orbitSum x).smul_mem (x j)⁻¹ hd
  rw [inv_smul_smul₀ (hx j)] at hd'
  have hp := T.direction_mem x j
  unfold direction at hp
  cases b
  · convert (T.orbitSum x).smul_mem (1/2 : ℂ) ((T.orbitSum x).add_mem hp hd') using 1
    module
  convert (T.orbitSum x).smul_mem (1/2 : ℂ) ((T.orbitSum x).sub_mem hp hd') using 1
  module

end Frame
end UnitarySection

end ClassicalFPP
