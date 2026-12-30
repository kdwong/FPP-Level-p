import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralWeightSpan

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

open LieModule
variable {I L V : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  (h : LieSubalgebra ℂ L) [h.IsCartanSubalgebra] (H : h)

variable (X : I → h) (hX : ∀ i, IntegralAxis h H (X i))


include hX in
/-- Every finite-dimensional module is spanned by vectors of integral
weights on the given axes. The complementary module, if nonzero,
would have a highest vector with integral weight on every axis. -/
theorem integral_weights_span [FiniteDimensional ℂ V] :
    Submodule.span ℂ (jointWeights (fun i ↦ toEnd ℂ L V (X i).val)) = ⊤ := by
  let U : LieSubmodule ℂ L V :=
    { toSubmodule := Submodule.span ℂ (jointWeights (fun i ↦ toEnd ℂ L V (X i).val))
      lie_mem := fun {Y v} hv ↦ stable_integral_weights h H X Y hv hX }
  change U.toSubmodule = ⊤
  have hsplit : TauCeti.HasInvariantOutsideIrreducible.{0} ℂ L :=
    semisimple_hasInvariantOutsideIrreducible
  obtain ⟨S,hS⟩ := hsplit.exists_isCompl U
  have hc := LieSubmodule.isCompl_toSubmodule.mpr hS
  by_contra hU
  have hne : S ≠ ⊥ := by
    intro e
    apply hU
    simpa [e] using hc.sup_eq_top
  letI : Nontrivial S := (LieSubmodule.nontrivial_iff_ne_bot ℂ L V).mpr hne
  obtain ⟨μ,v,hv⟩ := exists_highestWeightVector_positiveRootSubalgebra (V := S) h H
  have hμ (α : h.root) (hp : 0 < (α.val H).re) :
      ∃ z : ℤ, μ (IsKilling.coroot α.val) = (z : ℂ) := by
    obtain ⟨n,hn⟩ := SectionFive.highest_weight_coroot_nat h H μ v hv α hp
    exact ⟨(n : ℤ),by rw [hn,Int.cast_natCast]⟩
  choose m hm using fun i ↦ hX i μ hμ
  have hmem : v.val ∈ U.toSubmodule := by
    apply Submodule.subset_span
    refine ⟨m,fun i ↦ ?_⟩
    have he : ⁅(X i).val,v⁆ = μ (X i) • v :=
      (LieModule.mem_weightSpace _ _).mp hv.2.1 (X i)
    rw [hm] at he
    exact congrArg Subtype.val he
  exact hv.1 (Subtype.ext ((Submodule.disjoint_def.mp hc.disjoint) v.val hmem v.property))

end InvariantDifferentials
end ABPTV
end ClassicalFPP
