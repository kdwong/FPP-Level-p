import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedHighestWeights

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
/-- Let c be a basis of positive coroots. If the weights dual to c
occur, all finite-dimensional modules integrate on the subgroup. -/
theorem rationalOn_of_coroot_basis [FiniteDimensional ℂ V]
    (hreg : ∀ α : h.root, (α.val H).re ≠ 0)
    {ι : Type} [Fintype ι] (c : Module.Basis ι ℂ h)
    (hpos : ∀ i, ∃ α : h.root, 0 < (α.val H).re ∧ c i = IsKilling.coroot α.val)
    (hw : ∀ i, c.coord i ∈ integrableWeights j h H) : RationalOn j V := by
  classical
  apply rationalOn_of_dominant j hs hc h H hreg
  intro μ hμ
  have hnat (i : ι) : ∃ m : ℕ, μ (c i) = (m : ℂ) := by
    obtain ⟨α,hα,he⟩ := hpos i
    rw [he]
    exact hμ α hα
  choose m hm using hnat
  have he : μ = ∑ i, m i • c.coord i := by
    apply c.ext
    intro i
    rw [LinearMap.sum_apply,hm]
    simp [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
      nsmul_eq_mul]
  rw [he]
  exact (integrableWeights j h H).sum_mem fun i _ ↦
    (integrableWeights j h H).nsmul_mem (hw i) _

include hs hc in
/-- It suffices to realize the fundamental weights of the positive system. -/
theorem rationalOn_of_fundamental [FiniteDimensional ℂ V]
    (hreg : ∀ α : h.root, (α.val H).re ≠ 0)
    (b : (IsKilling.rootSystem h).Base) (hp : ∀ i : b.support, 0 < (i.val.val H).re)
    (hw : ∀ i, b.toCoweightBasis.coord i ∈ integrableWeights j h H) : RationalOn j V := by
  classical
  letI := Fintype.ofFinite b.support
  exact rationalOn_of_coroot_basis j hs hc h H hreg b.toCoweightBasis
    (fun i ↦ ⟨i.val,hp i,b.toCoweightBasis_apply i⟩) hw

end InvariantDifferentials
end ABPTV
end ClassicalFPP
