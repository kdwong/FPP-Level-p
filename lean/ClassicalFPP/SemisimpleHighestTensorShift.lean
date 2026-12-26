import ClassicalFPP.SemisimpleRootPowerPresentation
import ClassicalFPP.HighestTensorPowerPresentation
import ClassicalFPP.SectionFiveDualIrreducible
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! A highest tensor obtained from a prescribed weight in the second factor. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

variable {g M E : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
  [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [LieRingModule g M] [LieModule ℂ g M]
  [LieModule.IsIrreducible ℂ g M]
  [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] [LieRingModule g E] [LieModule ℂ g E]

/-- Every root operator on a finite-dimensional module is annihilated by
the power whose exponent is the dimension of the module. -/
theorem rootOperator_pow_finrank_eq_zero
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] [IsTriangularizable ℂ h E]
    (α : Module.Dual ℂ h) (hα : α ≠ 0) (X : g)
    (hX : X ∈ rootSpace h (α : h → ℂ)) :
    (LieModule.toEnd ℂ g E X) ^ Module.finrank ℂ E = 0 := by
  let T := LieModule.toEnd ℂ g E X
  have hn : IsNilpotent T := LieModule.isNilpotent_toEnd_of_mem_rootSpace (M := E)
    h (fun he ↦ hα (DFunLike.coe_injective he)) hX
  change T ^ Module.finrank ℂ E = 0
  simpa only [hn.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] using T.aeval_self_charpoly

set_option backward.isDefEq.respectTransparency false in
/-- Suppose the dual of the first factor has highest weight `κ` for
the opposite chamber. If its simple-coroot values are at least the
dimension of the second factor minus one, every nonzero vector of
weight `ν` in the second factor is the prescribed coefficient of a
highest tensor of weight `ν - κ`. -/
theorem exists_highestTensor_of_weight_of_large_oppositeWeight
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] [IsTriangularizable ℂ h E]
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ α : h.root, base.IsPos α ↔ 0 < (α.1 H).re)
    (κ ν : Module.Dual ℂ h) (m : base.support → ℕ)
    (hm : ∀ i, κ (IsKilling.coroot i.val.val) = (m i : ℂ))
    (hlarge : ∀ i, Module.finrank ℂ E ≤ m i + 1)
    (φ : Module.Dual ℂ M) (hφ : IsHighestWeightVector h (positiveRootSubalgebra h H) κ φ)
    (w : E) (hw : w ≠ 0) (hwν : ∀ T : h, ⁅(T : g), w⁆ = ν T • w) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector h (positiveRootSubalgebra h (-H)) (ν - κ) t ∧
      SectionFive.tensorDualHomLinearEquiv M E t φ = w := by
  letI := SectionFive.dual_lie_irreducible (k := ℂ) (g := g) (V := M)
  let p := positiveRootSubalgebra h (-H)
  obtain ⟨F, hF, hpres⟩ :=
    exists_simpleRoot_power_presentation h H hreg base hbase κ m hm φ hφ
  have hnorm (T : h) (X : g) (hX : X ∈ p) : ⁅(T : g), X⁆ ∈ p := by
    let N : LieSubmodule ℂ h g := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re),
      rootSpace h (a : h → ℂ)
    exact N.lie_mem (x := T) (show X ∈ N from hX)
  have hpow (i : base.support) : (LieModule.toEnd ℂ g E (F i : g) ^ (m i + 1)) w = 0 := by
    let a : Module.Dual ℂ h := -(i.val.val : Module.Dual ℂ h)
    have ha : a ≠ 0 := neg_ne_zero.mpr (fun hz ↦
      (h.isNonZero_coe_root i.val) (by exact congrArg (fun f : Module.Dual ℂ h ↦ (f : h → ℂ)) hz))
    have hFa : (F i : g) ∈ rootSpace h (a : h → ℂ) := (hF i).2
    have hz := rootOperator_pow_finrank_eq_zero (E := E) h a ha (F i : g) hFa
    rw [← Nat.add_sub_of_le (hlarge i), pow_add, hz, zero_mul, LinearMap.zero_apply]
  exact exists_tensor_highestWeight_of_positivePowerPresentation h p F (fun i ↦ m i + 1)
    κ ν φ w hw hnorm ((LieModule.mem_weightSpace _ _).mp hφ.2.1) hwν hpow hpres

end ClassicalFPP
