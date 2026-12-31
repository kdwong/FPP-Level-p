import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationBracket

/-! Restriction to an invariant subspace of the odd rotations. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 490000

namespace ClassicalFPP.SectionSeven
open Axes SpinClifford
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I J g V : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]


theorem square_from_odd_axis (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (hl : Function.Injective L)
    (d : g →ₗ⁅ℂ⁆ End ℂ V) {H K : g} (h : L H = Complex.I • L K)
    (hs : let T := (2*Complex.I : ℂ) • d H; T * T = -1) :
    ((2:ℂ) • d K) * ((2:ℂ) • d K) = -1 := by
  have hc : H = Complex.I • K := hl (h.trans (map_smul L Complex.I K).symm)
  have ht : (2*Complex.I : ℂ) • d H = -((2:ℂ) • d K) := by
    rw [hc,map_smul,smul_smul,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_smul]
  dsimp only at hs
  rwa [ht,neg_mul_neg] at hs

omit [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g] in
theorem restricted_odd_action [Fintype I] (hc : Odd (Fintype.card I))
    (R : I → I → End ℂ V)
    (hR : DoubleRotations (fun i j ↦ (2:ℂ) • R i j))
    {a b : I} (hab : a ≠ b) (hs : ((2:ℂ) • R a b) * ((2:ℂ) • R a b) = -1)
    (X : Submodule ℂ V) (hx : ∀ i j, ∀ v ∈ X, R i j v ∈ X) :
    ∃ F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X,
      ∀ i j, i ≠ j → ∀ x : X, R i j x.val = (planeJ F i j x).val := by
  let S (i j : I) := (R i j).restrict (fun v hv ↦ hx i j v hv)
  have hS : DoubleRotations (fun i j ↦ (2:ℂ) • S i j) := by
    constructor
    · intro i j hij
      apply LinearMap.ext
      intro v
      exact Subtype.ext (DFunLike.congr_fun (hR.neg i j hij) v.val)
    · intro i j k hij hik hjk
      apply LinearMap.ext
      intro v
      exact Subtype.ext (DFunLike.congr_fun (hR.bracket i j k hij hik hjk) v.val)
  have hss : ((2:ℂ) • S a b) * ((2:ℂ) • S a b) = -1 :=
    LinearMap.ext fun v ↦ Subtype.ext (DFunLike.congr_fun hs v.val)
  obtain ⟨F,hF⟩ := hS.plane_action hab hss hc
  refine ⟨F, fun i j hij x ↦ ?_⟩
  have he : S i j = planeJ F i j :=
    smul_right_injective (End ℂ X) (by norm_num : (2:ℂ) ≠ 0) (hF i j hij)
  exact congrArg Subtype.val (DFunLike.congr_fun he x)

end ClassicalFPP.SectionSeven
