import SharedGK.Modules.Basic
import AlgebraicFPP.CentralCharacterAverage
import AlgebraicFPP.CentralCharacterExact

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K g ι : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]

namespace CentralFamily
variable {P : HarishChandraPair K g} (c : CentralFamily P ι) (χ : ι → ℂ)

variable [Group ι] [Fintype ι]
  (hm : ∀ s t, c.point (s*t) = c.point s * c.point t)
  (hχ : ∀ s t, χ (s*t) = χ s * χ t)
  (hn : ∀ t, χ t ≠ 0)

/-- Projection to a fixed central character, natural on arbitrary pair modules. -/
def projection : 𝟭 (GK.{0} P) ⟶ c.functor χ where
  app X := c.lift χ (c.endomorphism χ X) (c.average_mem χ hm hχ hn X)
  naturality X Y f := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    apply c.inclusion_injective χ Y
    exact c.average_map χ f v

theorem projection_apply (X : GK.{0} P) (v : X.V) :
    GK.linear (c.inclusion χ X) (GK.linear ((c.projection χ hm hχ hn).app X) v) =
      c.average χ X v := rfl

theorem projection_inclusion (X : GK.{0} P) (v : (c.part χ X).V) :
    GK.linear ((c.projection χ hm hχ hn).app X) (GK.linear (c.inclusion χ X) v) = v := by
  apply c.inclusion_injective χ X
  exact c.average_on_space χ hn X _ v.property

theorem after_projection {X : GK.{0} P} {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : X.V →ₗ[ℂ] V) (hf : ∀ t v, f (X.compactAction (c.point t) v) = χ t • f v)
    (v : X.V) :
    f (GK.linear (c.inclusion χ X) (GK.linear ((c.projection χ hm hχ hn).app X) v)) = f v := by
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (t : ι) : f ((χ t)⁻¹ • X.compactAction (c.point t) v) = f v := by
    rw [map_smul,hf t,inv_smul_smul₀ (hn t)]
  rw [projection_apply,average_apply,map_smul,map_sum]
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hc]

end CentralFamily
end ABPTV
end ClassicalFPP
