import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedLinearAction
import ClassicalFPP.PairExteriorPower
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

variable (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H : h)


open LieCochain

/-- The weight of a Borel-stable frame is the sum of its diagonal
characters. The nilpotent action on its determinant line is zero. -/
theorem occursOn_of_frame {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (c : TauCeti.Comodule ℂ B V)
    (hd : letI := c
          ∀ D, d (j D) = lieAction V D) (μ : Module.Dual ℂ h)
    (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    (D : h → Module.End ℂ W) (N : positiveRootSubalgebra h H → Module.End ℂ W)
    (hD : ∀ t s, f (D t s) = d t.val (f s))
    (hN : ∀ t s, f (N t s) = d t.val (f s))
    (ht : ∀ t, LinearMap.trace ℂ W (D t) = μ t)
    (hz : ∀ t, LinearMap.trace ℂ W (N t) = 0) :
    OccursOn j h H μ := by
  let n := Module.finrank ℂ W
  have hdim : Module.finrank ℂ (⋀[ℂ]^n W) = 1 := by
    rw [exteriorPower.finrank_eq,Nat.choose_self]
  letI : Nontrivial (⋀[ℂ]^n W) := Module.nontrivial_of_finrank_pos (R := ℂ) (hdim ▸ Nat.one_pos)
  obtain ⟨z,hz₀⟩ := exists_ne (0 : ⋀[ℂ]^n W)
  let q := exteriorPower.map n f
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hq : Function.Injective q := by
    have hp' : p.comp f = LinearMap.id := hp
    have he : (exteriorPower.map n p).comp q = LinearMap.id := by
      change (exteriorPower.map n p).comp (exteriorPower.map n f) = LinearMap.id
      rw [← exteriorPower.map_comp,hp',exteriorPower.map_id]
    exact (show Function.LeftInverse (exteriorPower.map n p) q from LinearMap.congr_fun he).injective
  letI := c
  refine occursOn_of_action j h H ((exteriorActionLieHom n).comp d)
    (exteriorPowerComodule c n) ?_ μ (q z)
    (fun e ↦ hz₀ (hq (e.trans q.map_zero.symm))) ?_ ?_
  · intro X
    change exteriorAction (d (j X)) n = _
    rw [hd]
    exact (differential_exteriorPower c X n).symm
  · intro t
    change exteriorAction (d t.val) n (exteriorPower.map n f z) = μ t • q z
    rw [← exteriorAction_natural _ _ _ (hD t),topExteriorAction_eq_trace,ht,map_smul]
  · intro t
    change exteriorAction (d t.val) n (exteriorPower.map n f z) = 0
    rw [← exteriorAction_natural _ _ _ (hN t),topExteriorAction_eq_trace,hz,zero_smul,map_zero]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
