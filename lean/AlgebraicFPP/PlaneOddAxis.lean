import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrefixNorm
import ClassicalFPP.RestrictedPositiveRootMultiplicity
import ClassicalFPP.CompactTypeNegativeRootWeightBasis

/-! The first rotation of the odd compact row. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven
open SectionSix RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  (L : PlaneCoordinates D E)

include L in
omit [Q.ambientPair.Presentation] [P.pairCoordinates.Presentation] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem PlaneCoordinates.short_axis (i : Fin b) :
    ∃ γ : D.h.root, γ.1.toLinear = E.dualBasis (.inr i) ∧ D.coroot γ = (2:ℂ) • E (.inr i) := by
  have hm : E.dualBasis (.inr i) ∈ Set.range (fun γ : D.h.root ↦ γ.1.toLinear) := by
    rw [L.roots]
    exact .inr ⟨E.dualBasis.ne_zero _,.inl ⟨inferInstance,i,.inl rfl⟩⟩
  obtain ⟨γ,hγ⟩ := hm
  change (γ.1 : Dual ℂ D.h) = E.dualBasis (.inr i) at hγ
  refine ⟨γ,hγ,?_⟩
  obtain ⟨c,hc⟩ := L.coroots γ
  have hn : (γ.1 : Dual ℂ D.h) (D.coroot γ) = 2 := D.coroot_normalized γ
  rw [hγ,hc,hγ] at hn
  have he : c = 2 := by simpa using hn
  apply E.repr.injective
  ext k
  rw [← E.dualBasis_apply k (D.coroot γ),← E.dualBasis_apply k ((2:ℂ) • E (.inr i))]
  rw [hc,hγ,he,map_smul,smul_eq_mul]
  simp [Finsupp.single_apply,eq_comm]

include C L in
omit [Q.ambientPair.Presentation] [P.pairCoordinates.Presentation] in
theorem PlaneCoordinates.short_inversion {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : P.k →ₗ⁅ℂ⁆ End ℂ V) (i : Fin b) :
    ∃ U : (End ℂ V)ˣ, d (E (.inr i)) * (U : End ℂ V) = -((U : End ℂ V) * d (E (.inr i))) := by
  obtain ⟨γ,hγ,hc⟩ := L.short_axis E i
  obtain ⟨U,hU⟩ := C.compactRoot_reflection_representation_intertwiner d γ
  have hu := hU (E (.inr i))
  have hn : γ.1 (E (.inr i)) = 1 := by
    change (γ.1 : Dual ℂ D.h) (E (.inr i)) = 1
    rw [hγ]; simp
  have hm : E (.inr i) - γ.1 (E (.inr i)) • D.coroot γ = - E (.inr i) := by
    rw [hn,one_smul,hc,two_smul,←sub_sub,sub_self,zero_sub]
  rw [hm] at hu
  change d (-((E (.inr i)) : P.k)) * (U : End ℂ V) = _ at hu
  rw [map_neg,neg_mul] at hu
  exact ⟨U,neg_eq_iff_eq_neg.mp hu⟩

end ClassicalFPP.SectionSeven
