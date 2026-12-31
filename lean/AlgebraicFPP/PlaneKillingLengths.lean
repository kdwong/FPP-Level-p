import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingOrthogonal

/-! The common length of the axes of disjoint split blocks. -/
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
variable {J g : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
  {D : Matrix J J ℂ} (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D)
local notation "κ" => killingForm ℂ g


theorem swap_fix {c : J → ℂ} (i j : J) (h : c i = c j) (k : J) :
    c (Equiv.swap i j k) = c k := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | exact h | exact h.symm | rfl

variable {ι : Type} (R : PairedLines ι J) {c : J → ℂ}
    (hd : D = diagonal c)
    (hu : ∀ i j, c (R.u i) = c (R.u j)) (hv : ∀ i j, c (R.v i) = c (R.v j))
    (X : ι → g) (hx : ∀ i, (φ (X i)).val = R.axis i)

include hd hu hv hx in
theorem lengths (i j : ι) : κ (X i) (X i) = κ (X j) (X j) := by
  let σ := (Equiv.swap (R.u j) (R.u i)).trans (Equiv.swap (R.v j) (R.v i))
  have ha : σ (R.u j) = R.u i := by
    simp [σ,Equiv.swap_apply_of_ne_of_ne (R.disjoint i j) (R.disjoint i i)]
  have hb : σ (R.v j) = R.v i := by
    simp [σ,Equiv.swap_apply_of_ne_of_ne (Ne.symm (R.disjoint j j)) (Ne.symm (R.disjoint i j))]
  have hh (p : J) : c (σ.symm p) = c p := by
    change c (Equiv.swap (R.u j) (R.u i) (Equiv.swap (R.v j) (R.v i) p)) = c p
    rw [swap_fix _ _ (hu j i),swap_fix _ _ (hv j i)]
  have he : D.submatrix σ.symm σ.symm = D := by
    rw [hd]
    ext a b
    simp only [Matrix.submatrix_apply,diagonal_apply,σ.symm.injective.eq_iff,hh]
  exact move_pair φ σ he (i := R.u j) (j := R.v j) (hx j) (by rw [ha,hb]; exact hx i)

include hd hx in
theorem vanish (i j : ι) (h : i ≠ j) : κ (X i) (X j) = 0 :=
  perpendicular φ hd (R.disjoint i i) (fun e ↦ h (R.u.injective e)) (R.disjoint i j)
    (hx i) (hx j)

#print axioms lengths
#print axioms vanish
end PairedLines
end ClassicalFPP.OrdinaryGrading
