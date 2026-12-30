import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableTensorWeights
import AlgebraicFPP.IntegrableSimpleModules
import AlgebraicFPP.IntegrableLieSums
import ClassicalFPP.SemisimpleHighestProjection
import ClassicalFPP.SectionFiveHighestDominance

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

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

variable [FiniteDimensional ℂ L] [IsKilling ℂ L]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hs : AlgebraicPointsSeparate B) (hc : ∀ b : B, b * b = b → b = 0 ∨ b = 1)

variable (h : LieSubalgebra ℂ L) [h.IsCartanSubalgebra] (H : h)

include hs hc in
/-- A highest vector suffices to integrate the irreducible module of
the same highest weight. -/
theorem rationalOn_of_highest [LieModule.IsIrreducible ℂ L V]
    (hreg : ∀ α : h.root, (α.val H).re ≠ 0) (μ : Module.Dual ℂ h)
    (v : V) (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) μ v)
    (hm : μ ∈ integrableWeights j h H) : RationalOn j V := by
  change OccursOn j h H μ at hm
  obtain ⟨M,_,_,_,_,_,hM,w,hw⟩ := hm
  obtain ⟨f,hf⟩ := exists_lieHom_map_highestWeightVector h H hreg μ w v hw hv
  exact rationalOn_simple_quotient j hs hc hM f w (hf.trans_ne hv.1)

include hs hc in
/-- Integrability of dominant integral highest weights implies
integrability on the subgroup of every finite-dimensional Lie module. -/
theorem rationalOn_of_dominant [FiniteDimensional ℂ V]
    (hreg : ∀ α : h.root, (α.val H).re ≠ 0)
    (hdom : ∀ μ : Module.Dual ℂ h, (∀ α : h.root, 0 < (α.val H).re →
      ∃ m : ℕ, μ (IsKilling.coroot α.val) = (m : ℂ)) → μ ∈ integrableWeights j h H) :
    RationalOn j V := by
  refine rationalOn_of_simple j ?_
  intro M _ _ _ _ _ _
  letI := LieModule.nontrivial_of_isIrreducible ℂ L M
  obtain ⟨μ,v,hv⟩ := exists_highestWeightVector_positiveRootSubalgebra (V := M) h H
  exact rationalOn_of_highest j hs hc h H hreg μ v hv
    (hdom μ (SectionFive.highest_weight_coroot_nat h H μ v hv))

end InvariantDifferentials
end ABPTV
end ClassicalFPP
