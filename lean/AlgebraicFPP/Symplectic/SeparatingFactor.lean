import ClassicalFPP.ConnectedLieSubspaces
import Mathlib.Tactic.Abel

/-! Projections of a simple module to a direct Lie algebra factor. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
variable {B g a V : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing a] [LieAlgebra ℂ a] {P : GKCoordinates B g} [P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup V] [Module ℂ V]
  (Z : Representations P) (i : a →ₗ⁅ℂ⁆ g) (π : a →ₗ⁅ℂ⁆ Module.End ℂ V)

local instance : LieRingModule g Z.V := LieRingModule.compLieHom Z.V Z.action
local instance : LieModule ℂ g Z.V := LieModule.compLieHom Z.V Z.action

/-- Suppose that the restriction to a direct factor admits a nonzero
map into a fixed module. The common kernel of all such maps is stable
under both ideals. Hence those maps separate vectors. -/
theorem factor_maps_separate
    (hp : RationalComodule.AlgebraicPointsSeparate B) (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hi : Z.IsIrreducible)
    (r : g →ₗ⁅ℂ⁆ a) (hr : ∀ x, r (i x) = x)
    (hcomm : ∀ x y, r y = 0 → ⁅i x,y⁆ = 0)
    (f : Z.V →ₗ[ℂ] V) (hf : f ≠ 0)
    (hL : ∀ x w, f (Z.action (i x) w) = π x (f w)) (v : Z.V) (hv : v ≠ 0) :
    ∃ t : Z.V →ₗ[ℂ] V, t v ≠ 0 ∧ ∀ x w, t (Z.action (i x) w) = π x (t w) := by
  letI : LieModule.IsIrreducible ℂ g Z.V := Z.lieIrreducible_of_connected hp hc hi
  let H (t : Z.V →ₗ[ℂ] V) := ∀ x w, t (Z.action (i x) w) = π x (t w)
  let K : Submodule ℂ Z.V :=
    { carrier := {w | ∀ t, H t → t w = 0}
      zero_mem' := fun t _ ↦ map_zero t
      add_mem' := fun {x y} hx hy t ht ↦ by rw [map_add,hx t ht,hy t ht,zero_add]
      smul_mem' := fun c _ hx t ht ↦ by rw [map_smul,hx t ht,smul_zero] }
  have stable (y : g) (w : Z.V) (hw : w ∈ K) : Z.action y w ∈ K := by
    let z := y - i (r y)
    have hz : r z = 0 := by rw [show z = y - i (r y) from rfl,map_sub,hr,sub_self]
    have hy : y = i (r y) + z := by dsimp [z]; abel
    have hz' (x : a) (u : Z.V) : Z.action z (Z.action (i x) u) =
        Z.action (i x) (Z.action z u) := by
      have h := Z.action.map_lie (i x) z
      rw [hcomm _ _ hz,map_zero,Ring.lie_def] at h
      exact LinearMap.congr_fun (sub_eq_zero.mp h.symm).symm u
    change ∀ t, H t → t w = 0 at hw
    intro t ht
    have ht' : H (t.comp (Z.action z)) := by
      intro x u
      simp only [LinearMap.comp_apply,hz']
      exact ht x (Z.action z u)
    have htw : t (Z.action z w) = 0 := hw _ ht'
    rw [hy,map_add,LinearMap.add_apply,map_add,ht,hw t ht,map_zero,htw,add_zero]
  let N : LieSubmodule ℂ g Z.V := { K with lie_mem := fun {y w} hw ↦ stable y w hw }
  have hN : N = ⊥ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top N).resolve_right fun he ↦ hf ?_
    apply LinearMap.ext
    intro w
    have hw : w ∈ K := show w ∈ N from by rw [he]; exact LieSubmodule.mem_top w
    exact hw f hL
  by_contra h
  have hkv : v ∈ N := show v ∈ K from fun t ht ↦
    Classical.byContradiction fun hn ↦ h ⟨t,hn,ht⟩
  rw [hN] at hkv
  exact hv ((LieSubmodule.mem_bot _).mp hkv)

end ClassicalFPP.Representations
