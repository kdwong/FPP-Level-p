import ClassicalFPP.UnitaryPairProjection
import SharedGK.Subquotients.SubquotientCriterion

/-! Subquotients of admissible unitary representations split. -/
noncomputable section
open WithConv Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}
  {V : Type} [AddCommGroup V] [Module ℂ V]

open CategoryTheory.Limits

/-- Every subquotient of a unitarizable admissible module is a
direct summand. No finite-generation hypothesis is imposed on the
ambient module or on the subquotient. -/
theorem summand_of_unitary_subquotient {γ : PairConjugation P}
    (hu : Z.IsUnitarizable γ) (ha : FiniteTypeMultiplicities Z.coaction)
    {Y : GK.{0} R.pair} (h : Y.IsSubquotient Z) :
    ∃ (j : Y ⟶ Z) (p : Z ⟶ Y), j ≫ p = 𝟙 Y := by
  have hZ : Z.CompactAdmissible := fun T _ _ _ c ↦ finite_hom_finite_source Z.coaction ha T c
  obtain ⟨S,i,q,hi,hq⟩ := h
  haveI : Mono i := hi
  haveI : Epi q := hq
  have hi' : Function.Injective (linearMap i) := GK.injective i
  obtain ⟨r,hr⟩ := exists_orthogonal_retraction i hi' R.separates hu (hZ.of_injective i hi')
  let k := kernelInclusion q
  have hk : Function.Injective (linearMap (k ≫ i)) := hi'.comp (kernelInclusion_injective q)
  obtain ⟨s,hs⟩ := exists_orthogonal_retraction (k ≫ i) hk R.separates hu
    (hZ.of_injective _ hk)
  have hc := isColimitCokernelOfKer k q (kernelInclusion_comp q)
    (GK.surjective q) (range_kernelInclusion q).symm
  let d := i - (i ≫ s) ≫ (k ≫ i)
  have hd : k ≫ d = 0 := by
    unfold d
    rw [Preadditive.comp_sub,← Category.assoc k (i ≫ s) (k ≫ i),← Category.assoc k i s,hs,
      Category.id_comp,sub_self]
  obtain ⟨j,hj⟩ := CokernelCofork.IsColimit.desc' hc d hd
  change q ≫ j = d at hj
  refine ⟨j,r ≫ q,(cancel_epi q).mp ?_⟩
  have h₁ : i ≫ r ≫ q = q := by rw [← Category.assoc,hr,Category.id_comp]
  have h₂ : k ≫ q = 0 := kernelInclusion_comp q
  rw [← Category.assoc,hj,Category.comp_id]
  simp only [d,Preadditive.sub_comp,Category.assoc,h₁,h₂,comp_zero,sub_zero]

end Representations

end ClassicalFPP
