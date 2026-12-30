import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRegularCoefficients
import AlgebraicFPP.CompactMomentDescent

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
namespace CompactQuotient

open MeasureTheory TopologicalSpace SectionTen CompactHecke
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (K : CompactRealization B) (r : A →ₐc[ℝ] B)

local notation "s" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
local notation "ε" => K.complexPoints

include K in
/-- Descent of regular functions on the complexification of a compact
group. Invariance on the right under the complex kernel suffices. -/
theorem regular_descent (f : ℂ ⊗[ℝ] B)
    (hf : ∀ x y : Points (ℂ ⊗[ℝ] B), pointPullback (F := ℂ) (s) y = 1 →
      (x * y).ofConv f = x.ofConv f) :
    ∃ a, (s) a = f := by
  let U := LinearMap.range (s).toCoalgHom.toLinearMap
  change f ∈ U
  by_contra hn
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_ne_zero ℂ
    (show U.mkQ f ≠ 0 from fun e ↦ hn ((Submodule.Quotient.mk_eq_zero _).mp e))
  let l := d.comp U.mkQ
  have hl (a) : l ((s) a) = 0 :=
    (congrArg d (show U.mkQ ((s) a) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩)).trans (map_zero d)
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let I := (compactIntegral (ε) K.regular).ofConv
  have hI := (integral_iff K.algebraicPoints I).mp
    (compactIntegral_isLeftIntegral (ε) K.regular K.separating)
  have hz := regular_moments K r (oppositeCoefficient l f)
    (opposite_constant K.algebraicPoints (s) l f hf)
    (coefficient_annihilator K.algebraicPoints (s) I hI l hl f)
  apply hd
  change l f = 0
  rw [← opposite_identity K.algebraicPoints,hz,map_zero]

end CompactQuotient
end ABPTV
end ClassicalFPP
