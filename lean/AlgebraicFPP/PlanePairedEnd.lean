import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneIsotropicWeights
import AlgebraicFPP.PlaneRemainingAxes
import AlgebraicFPP.PlaneEndAxes

/-! Isotropic axes on the wall at which one plane joins the residual group. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairedLines

open SectionSeven.PlaneEnd
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (R : PairedLines (Fin r × Bool) J) {y : Fin r → ℝ} {i : Fin r}

def endWeight (i : Fin r) (p : Fin r × Bool) : ℝ := if p.1 = i then 1 else 0
def outerWeight (y : Fin r → ℝ) (p : Fin r × Bool) : ℝ := y p.1

def endAxes (i : Fin r) (y : Fin r → ℝ) (hy : ∀ k, y k = 0 ↔ k = i) :
    EndAxes (R.weightsOnRows (outerWeight y)) (R.weightsOnRows (endWeight i)) R.Remaining where
  neg := ⟨fun a ↦ R.v (i,a),by intro a b h;exact (Prod.mk.inj (R.v.injective h)).2⟩
  res := ⟨Subtype.val,Subtype.val_injective⟩
  dneg := by
    intro t
    change R.weightsOnRows _ (R.v (i,t)) = 0
    simp [weightsOnRows,R.combine_v,outerWeight,(hy i).mpr rfl]
  hneg := by
    intro t
    change R.weightsOnRows _ (R.v (i,t)) = -1
    simp [weightsOnRows,R.combine_v,endWeight]
  dres := by
    intro t
    change R.weightsOnRows _ t.val = 0
    simp [weightsOnRows,R.combine_o _ _ _ t.property.1 t.property.2]
  hres := by
    intro t
    change R.weightsOnRows _ t.val = 0
    simp [weightsOnRows,R.combine_o _ _ _ t.property.1 t.property.2]
  negative := by
    intro p
    obtain ⟨((⟨k,a⟩|⟨k,a⟩)|t),rfl⟩ := R.put_bijective.2 p
    · simp [put,weightsOnRows,R.combine_u,endWeight]; split <;> norm_num
    · simp only [put,weightsOnRows,R.combine_v,endWeight]
      split
      · rename_i e;subst k; exact fun _ ↦ ⟨a,rfl⟩
      norm_num
    simp [put,weightsOnRows,R.combine_o _ _ _ t.property.1 t.property.2]
  small := by
    intro p
    obtain ⟨((⟨k,a⟩|⟨k,a⟩)|t),rfl⟩ := R.put_bijective.2 p
    · simp [put,weightsOnRows,R.combine_u,endWeight,outerWeight,hy]
      rintro rfl; simp
    · simp [put,weightsOnRows,R.combine_v,endWeight,outerWeight,hy]
      rintro rfl; simp
    exact fun _ _ _ ↦ ⟨t,rfl⟩

#print axioms endAxes
end PairedLines
end ClassicalFPP.OrdinaryGrading
