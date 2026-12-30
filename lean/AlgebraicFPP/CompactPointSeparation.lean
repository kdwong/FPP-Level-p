import SharedGK.Modules.Basic
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.PointRepresentation

noncomputable section
open WithConv Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

open private ClassicalFPP.RationalComodule.rightTranslate_apply
  ClassicalFPP.RationalComodule.counit_rightTranslate
  from ClassicalFPP.HopfReducednessCharacteristicZero

set_option quotPrecheck false
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A

/-- Irreducible compact types distinguish the identity from every
other point, by the isotypic decomposition of the regular representation. -/
theorem point_one_of_compact_types (hred : IsLinearlyReductive.{0} (B))
    (p : WithConv ((B) →ₐ[ℂ] ℂ))
    (hp : ∀ δ : CompactType A, ∀ x, atPoint p.ofConv δ.action x = x) : p = 1 := by
  let c : TauCeti.Comodule ℂ (B) (B) := inferInstance
  let f := atPoint p.ofConv c - LinearMap.id
  have ht : (⊤ : Submodule ℂ (B)) ≤ LinearMap.ker f := by
    rw [← CompactType.iSup_isotypic_eq_top c hred]
    refine iSup_le fun δ ↦ ?_
    letI := δ.action
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr ((atPoint_natural p.ofConv i.toLinearMap i.2 v).trans
      (congrArg i.toLinearMap (hp δ v)))
  have he (k : WithConv ((B) →ₐ[ℂ] ℂ)) (x : B) :
      Coalgebra.counit (R := ℂ) (atPoint k.ofConv c x) = k.ofConv x := by
    rw [← ClassicalFPP.RationalComodule.rightTranslate_apply]
    exact ClassicalFPP.RationalComodule.counit_rightTranslate _ _
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  have hx : atPoint p.ofConv c x = x :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (ht (show x ∈ (⊤ : Submodule ℂ (B)) from Submodule.mem_top)))
  rw [← he,← he,hx,atPoint_convOne]

end ClassicalFPP.RationalComodule
