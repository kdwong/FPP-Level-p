import SharedGK.Modules.Basic
import ClassicalFPP.PolynomialCharacterTwist

/-! The Lie action and simplicity for an extension by the scalar circle. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle

variable {K J V : Type} [Group K] [Group J] [AddCommGroup V] [Module ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  (q : K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ g) (d : l →ₗ⁅ℂ⁆ ℂ)

/-- The derived part acts by projection and the scalar direction by the
differential of the character of degree a. -/
abbrev differential (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (a : ℕ) : l →ₗ⁅ℂ⁆ Module.End ℂ V :=
  characterTwistAt V (ρ.comp p) d (a : ℂ)

theorem differential_apply (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (a : ℕ) (x : l) (v : V) :
    differential p d ρ a x v = ρ (p x) v + ((a : ℂ) * d x) • v :=
  characterTwistAt_apply (ρ.comp p) d (a : ℂ) x v

variable (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (τ : Representation ℂ J V) (a : ℕ)
  (he : ∀ k t, τ (q (k,t)) = ((t : ℂ) ^ a) • ρ k)

include he in
theorem restrict_compact (k : K) : τ (q (k,1)) = ρ k := by
  rw [he,Units.val_one,one_pow,one_smul]

include he in
theorem simple (hp : Function.Surjective p)
    (hs : IsSimpleModule (jointActionAlgebra ρ σ) V) :
    IsSimpleModule (jointActionAlgebra τ (differential p d σ a)) V := by
  letI := IsSimpleModule.nontrivial (jointActionAlgebra ρ σ) V
  apply (isSimpleModule_jointActionModule_iff τ (differential p d σ a)).mpr
  intro W hK hL
  apply (isSimpleModule_jointActionModule_iff ρ σ).mp hs W
  · intro k v hv
    change ρ k v ∈ W
    rw [← restrict_compact q ρ τ a he k]
    exact hK _ v hv
  · intro x v hv
    obtain ⟨y,rfl⟩ := hp x
    have h := W.sub_mem (hL y v hv) (W.smul_mem ((a : ℂ) * d y) hv)
    change differential p d σ a y v - ((a : ℂ) * d y) • v ∈ W at h
    rw [differential_apply,add_sub_cancel_right] at h
    exact h

include he in
theorem covariance (hq : Function.Surjective q)
    (hp : ∀ k t x, p (Q.adjoint (q (k,t)) x) = H.adjoint k (p x))
    (hd : ∀ j x, d (Q.adjoint j x) = d x)
    (hσ : IsGKModule H ρ σ) (j : J) (x : l) (v : V) :
    τ j (differential p d σ a x v) =
      differential p d σ a (Q.adjoint j x) (τ j v) := by
  obtain ⟨⟨k,t⟩,rfl⟩ := hq j
  rw [he,differential_apply,differential_apply,hp,hd]
  simp only [LinearMap.smul_apply,map_add,map_smul,hσ.2.1,smul_add]

end ABPTV.ScalarCircle
end ClassicalFPP
