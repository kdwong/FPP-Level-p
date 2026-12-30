import AlgebraicFPP.CartanFactorRoots
import AlgebraicFPP.Symplectic.PositiveFactorMap
import ClassicalFPP.CartanGradingEigenspaces

/-! Positive root spaces on a direct factor of a Levi algebra. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  {C : PositiveCartan L} {e : (L × S) ≃ₗ⁅ℂ⁆ Q.l}

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "𝔤" => ℂ ⊗[ℝ] g

namespace CartanFactor

variable (F : CartanFactor Q C e)
local notation "H₀" => F.projection Q.C.positiveElement

local notation "N₀" => positiveRootSubalgebra C.h (H₀)
local notation "inc" => e.toLieHom.comp (LieHom.inl ℂ L S)
local notation "pr" => LieHom.comp (LieHom.fst ℂ L S) e.symm.toLieHom

/-- Inclusion of the first factor preserves positivity when its
positive system is determined by the projected regular element. -/
theorem include_positive (X : N₀) : e (X.val,0) ∈ Q.leviPositiveRootSubalgebra := by
  have h : (N₀).toSubmodule ≤
      Q.leviPositiveRootSubalgebra.toSubmodule.comap (inc).toLinearMap := by
    simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
    change (e (x,0)).val ∈ positiveRootSubalgebra Q.C.h Q.C.positiveElement
    let b := a.comp F.projection.toLinearMap
    have hb : 0 < (b Q.C.positiveElement).re := ha
    exact LieSubmodule.mem_iSup_of_mem b (LieSubmodule.mem_iSup_of_mem hb
      (F.root_space (a := a) hx))
  exact h X.property

/-- The image of the positive subalgebra of the Levi consists of
positive vectors in the first factor. -/
theorem project_positive (X : Q.leviPositiveRootSubalgebra) :
    (e.symm X.val).1 ∈ N₀ := by
  refine PolarRestriction.positive_span Q ((N₀).toSubmodule.comap (pr).toLinearMap) ?_ X
  intro χ y hy hp
  change (pr) y ∈ (N₀).toSubmodule
  apply cartanGrading_positive_eigenspace_le C.h (H₀) _ hp
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅(H₀).val,(pr) y⁆ = χ Q.C.positiveElement • (pr) y
  rw [F.project_eq]
  have h := congrArg (pr) (hy Q.C.positiveElement)
  rw [LieHom.map_lie,map_smul] at h
  exact h

end CartanFactor
end ClassicalFPP
