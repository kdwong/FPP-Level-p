import ClassicalFPP.CompactDerivedCoroot
import ClassicalFPP.HighestWeightZero

/-! Restriction of a simple module with a central weight to the derived
ideal. In the case of zero derived highest weight the module is a line. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

section Restriction
variable {g V : Type} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [LieModule.IsIrreducible ℂ g V]

/-- A central element acting by a scalar on a nonzero vector of a
simple module acts by the same scalar on the entire module. -/
theorem scalar_of_central_eigenvector {z : g} (hz : z ∈ center ℂ g) {c : ℂ}
    {v : V} (hv : v ≠ 0) (he : ⁅z,v⁆ = c • v) (w : V) : ⁅z,w⁆ = c • w := by
  let E : LieSubmodule ℂ g V :=
    { carrier := {x | ⁅z,x⁆ = c • x}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change ⁅z,x⁆ = c • x at hx
        change ⁅z,y⁆ = c • y at hy
        change ⁅z,x+y⁆ = c • (x+y)
        rw [lie_add,hx,hy,smul_add]
      smul_mem' := by
        intro a x hx
        change ⁅z,x⁆ = c • x at hx
        change ⁅z,a • x⁆ = c • (a • x)
        rw [lie_smul,hx,smul_comm]
      lie_mem := by
        intro X x hx
        change ⁅z,x⁆ = c • x at hx
        have h := LieModule.commute_toEnd_of_mem_center_left V hz X
        exact (LinearMap.congr_fun h.eq x).trans (by
          change ⁅X,⁅z,x⁆⁆ = c • ⁅X,x⁆
          rw [hx,lie_smul]) }
  have hvE : v ∈ E := he
  have htop : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left fun h ↦
    hv (by rw [h] at hvE; exact hvE)
  exact (show w ∈ E by rw [htop]; trivial)

variable [FiniteDimensional ℂ g] [HasCentralRadical ℂ g]
local notation "S" => derivedSeries ℂ g 1

/-- A central weight vector suffices to preserve irreducibility upon
restriction to the derived ideal of a reductive Lie algebra. -/
theorem derived_irreducible_of_central_weight {v : V} (hv : v ≠ 0)
    (hz : ∀ z ∈ center ℂ g, ∃ c : ℂ, ⁅z,v⁆ = c • v) :
    LieModule.IsIrreducible ℂ (S) V := by
  let _ : Nontrivial V := ⟨v,0,hv⟩
  apply LieModule.IsIrreducible.mk
  intro W hW
  have stable (X : g) (y : V) (hy : y ∈ W) : ⁅X,y⁆ ∈ W := by
    have hx : X ∈ (center ℂ g).toSubmodule ⊔ (S).toSubmodule := by
      rw [center_sup_derived_toSubmodule]
      exact Submodule.mem_top
    obtain ⟨z,hz',x,hx',rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc⟩ := hz z hz'
    rw [add_lie,scalar_of_central_eigenvector hz' hv hc]
    exact W.add_mem (W.smul_mem c hy) (W.lie_mem (x := ⟨x,hx'⟩) hy)
  let N : LieSubmodule ℂ g V := { W.toSubmodule with lie_mem := fun {X y} ↦ stable X y }
  rcases IsSimpleOrder.eq_bot_or_eq_top N with h|h
  · exact (hW (LieSubmodule.toSubmodule_injective
      (congrArg (fun U : LieSubmodule ℂ g V ↦ U.toSubmodule) h))).elim
  exact LieSubmodule.toSubmodule_injective
    (congrArg (fun U : LieSubmodule ℂ g V ↦ U.toSubmodule) h)

end Restriction
end ClassicalFPP
