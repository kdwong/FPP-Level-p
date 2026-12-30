import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedWeightGenerators
import AlgebraicFPP.CompactRealization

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

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] (P : CartanPair A g)
  (K : CompactRealization A) (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
  (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ L)

/-- Transport of the integration problem to Lie algebra coordinates. -/
theorem integratesFinite_of_coordinates
    (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
      [LieModule ℂ L V] [FiniteDimensional ℂ V],
      RationalOn (e.toLieHom.comp P.inclusion) V) : IntegratesFinite P := by
  intro V _ _ _ d
  let r := d.comp e.symm.toLieHom
  letI : LieRingModule L V := LieRingModule.compLieHom V r
  letI : LieModule ℂ L V := LieModule.compLieHom V r
  obtain ⟨c,hd⟩ := h V
  letI := c
  refine ⟨c,fun D ↦ LinearMap.ext fun v ↦ (hd D v).trans ?_⟩
  change d (e.symm (e (P.inclusion D))) v = d (P.inclusion D) v
  rw [e.symm_apply_apply]

variable [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (h : LieSubalgebra ℂ L) [h.IsCartanSubalgebra] (H : h)

include K hc in
theorem integratesFinite_of_integral_weights (hreg : ∀ α : h.root, (α.val H).re ≠ 0)
    (hw : ∀ μ : Module.Dual ℂ h, (∀ α : h.root, 0 < (α.val H).re →
      ∃ m : ℕ, μ (IsKilling.coroot α.val) = (m : ℂ)) →
        μ ∈ integrableWeights (e.toLieHom.comp P.inclusion) h H) : IntegratesFinite P := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  apply integratesFinite_of_coordinates P e
  intro V _ _ _ _ _
  exact rationalOn_of_dominant _ K.algebraicPoints hc h H hreg hw

include K hc in
/-- The fundamental representations of the complexified Lie algebra
suffice for the finite-dimensional integration in the covering argument. -/
theorem integratesFinite_of_fundamental (hreg : ∀ α : h.root, (α.val H).re ≠ 0)
    (b : (IsKilling.rootSystem h).Base) (hp : ∀ i : b.support, 0 < (i.val.val H).re)
    (hw : ∀ i, b.toCoweightBasis.coord i ∈
      integrableWeights (e.toLieHom.comp P.inclusion) h H) : IntegratesFinite P := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  apply integratesFinite_of_coordinates P e
  intro V _ _ _ _ _
  exact rationalOn_of_fundamental _ K.algebraicPoints hc h H hreg b hp hw

end InvariantDifferentials
end ABPTV
end ClassicalFPP
