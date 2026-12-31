import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpinTensor
import AlgebraicFPP.PlaneReverseLift

/-! The compact and infinitesimal matrices of the individual general linear planes. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
open SectionFour.RealPlane OrdinaryInduction
open OrdinaryGrading OrdinaryGrading.OrthogonalPlanes Axes Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

local notation "ι" => Fin r × Bool
local notation "mat" => Matrix (ι) (ι) ℂ

def corner (i : Fin r) (X : mat) : Matrix (Fin 2) (Fin 2) ℂ :=
  X.submatrix (fun j ↦ (i,decide (j = 1))) (fun j ↦ (i,decide (j = 1)))

def IsPlaneBlock (X : mat) : Prop := ∀ i j : (ι), i.1 ≠ j.1 → X i j = 0

theorem block_skew (i : Fin r) :
    IsPlaneBlock ((2 : ℂ) • Complex.I • skewUnit (i,true) (i,false)) := by
  rintro ⟨j,u⟩ ⟨z,w⟩ h
  by_cases hj : j = i
  · subst j
    have hz : z ≠ i := Ne.symm h
    simp [skewUnit,single_apply,hz,Ne.symm hz]
  simp [skewUnit,single_apply,hj,Ne.symm hj]

theorem plane_rotation (i j : Fin r) :
    planeTracelessProjection (corner j ((2:ℂ) • Complex.I • skewUnit (i,true) (i,false))) =
    if j = i then (2:ℂ) • planeH else 0 := by
  by_cases hj : j = i
  · subst j
    have eq : corner i ((2:ℂ) • Complex.I • skewUnit (i,true) (i,false)) =
        (2:ℂ) • planeH.val := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        norm_num [corner,planeH,skewUnit,single_apply,submatrix_apply]
    rw [if_pos rfl,eq,map_smul,planeTracelessProjection_val]
  have eq : corner j ((2:ℂ) • Complex.I • skewUnit (i,true) (i,false)) = 0 := by
    ext u v
    simp [corner,skewUnit,single_apply,hj,Ne.symm hj]
  rw [if_neg hj,eq,map_zero]

theorem reverse_corner (a : Fin r → ℤˣ) (i : Fin r) :
    (corner i (reverseMatrix a)).det = (a i).val := by
  simp [Matrix.det_fin_two,corner,reverseMatrix,diagonal_apply]

theorem block_diagonal (f : (ι) → ℂ) : IsPlaneBlock (Matrix.diagonal f) := by
  intro i j hij
  exact diagonal_apply_ne _ (fun h ↦ hij (congrArg Prod.fst h))

theorem plane_centre (v : Fin r → ℝ) (i : Fin r) :
    planeTracelessProjection (corner i (PairedLines.planeDiagonal v)) = 0 := by
  apply Subtype.ext
  change !![_,_;_,_] = (0 : Matrix (Fin 2) (Fin 2) ℂ)
  ext u w
  fin_cases u <;> fin_cases w <;>
    simp [corner,PairedLines.planeDiagonal,diagonal_apply]

#print axioms plane_rotation
#print axioms plane_centre
end PlaneTensor
end ClassicalFPP.SectionSeven
