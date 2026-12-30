import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Module

/-! Prescribed eigencoordinates for a paired split operator. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP

variable {V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- For an involution $D$, the paired coordinates $(p,z,n)$ are replaced
by $((p+Dn)/2,z,p-Dn)$. The first and third coordinates are the positive
and negative eigencoordinates of the associated paired split operator. -/
def pairedSplitEigenCoordinates (D : Module.End ℂ V)
    (hD : ∀ v, D (D v) = v) : (V × Z × V) ≃ₗ[ℂ] (V × Z × V) where
  toFun v := ((1 / 2 : ℂ) • (v.1 + D v.2.2), v.2.1, v.1 - D v.2.2)
  invFun v := (v.1 + (1 / 2 : ℂ) • v.2.2, v.2.1, D (v.1 - (1 / 2 : ℂ) • v.2.2))
  left_inv v := by
    apply Prod.ext
    · dsimp
      module
    · refine Prod.ext rfl ?_
      dsimp
      simp only [map_sub, map_smul, map_add, hD]
      module
  right_inv v := by
    apply Prod.ext
    · dsimp
      rw [hD]
      module
    · refine Prod.ext rfl ?_
      dsimp
      rw [hD]
      module
  map_add' v w := by
    apply Prod.ext
    · dsimp
      rw [map_add]
      module
    · refine Prod.ext rfl ?_
      dsimp
      rw [map_add]
      module
  map_smul' c v := by
    apply Prod.ext
    · dsimp
      rw [map_smul]
      module
    · refine Prod.ext rfl ?_
      dsimp
      rw [map_smul]
      module

/-- In the prescribed coordinates, the paired operator is diagonal,
with actions $W,0,-W$ on its three summands. -/
theorem pairedSplitEigenCoordinates_action
    (D W : Module.End ℂ V) (hD : ∀ v, D (D v) = v) (v : V × Z × V) :
    pairedSplitEigenCoordinates D hD (W (D v.2.2), (0 : Z), D (W v.1)) =
      (W (pairedSplitEigenCoordinates D hD v).1, (0 : Z),
        -W (pairedSplitEigenCoordinates D hD v).2.2) := by
  apply Prod.ext
  · change (1 / 2 : ℂ) • (W (D v.2.2) + D (D (W v.1))) =
      W ((1 / 2 : ℂ) • (v.1 + D v.2.2))
    rw [hD, map_smul, map_add]
    module
  · refine Prod.ext rfl ?_
    change W (D v.2.2) - D (D (W v.1)) = -W (v.1 - D v.2.2)
    rw [hD, map_sub]
    module

end ClassicalFPP
