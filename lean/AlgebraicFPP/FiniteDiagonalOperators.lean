import AlgebraicFPP.FiniteSeparatingFunctions
import ClassicalFPP.PairCategory

/-! Functions on a finite family of summands act by diagonal endomorphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {I : Type} [Fintype I]
  (X : I → Representations.{0} P)

/-- The endomorphism with the specified scalar on every summand. -/
def onSummands (c : I → ℂ) : (⨁ X) ⟶ (⨁ X) :=
  biproduct.desc fun i ↦ c i • biproduct.ι X i

@[simp] theorem ι_onSummands (c : I → ℂ) (i : I) :
    biproduct.ι X i ≫ onSummands X c = c i • biproduct.ι X i :=
  biproduct.ι_desc _ _

/-- Diagonal endomorphisms form a homomorphic image of the
algebra of scalar functions on the finite index set. -/
def summandAlgebra : (I → ℂ) →ₐ[ℂ] Module.End ℂ (⨁ X).V where
  toFun c := linearMap (onSummands X c)
  map_zero' := by
    have h : onSummands X 0 = 0 := by
      apply biproduct.hom_ext'
      intro i
      rw [ι_onSummands,Pi.zero_apply,zero_smul,comp_zero]
    rw [h,linearMap_zero]
  map_one' := by
    have h : onSummands X 1 = 𝟙 _ := by
      apply biproduct.hom_ext'
      intro i
      rw [ι_onSummands,Pi.one_apply,one_smul,Category.comp_id]
    rw [h]
    rfl
  map_add' c d := by
    have h : onSummands X (c+d) = onSummands X c + onSummands X d := by
      apply biproduct.hom_ext'
      intro i
      rw [Preadditive.comp_add,ι_onSummands,ι_onSummands,ι_onSummands,Pi.add_apply,add_smul]
    rw [h,linearMap_add]
  map_mul' c d := by
    have h : onSummands X (c*d) = onSummands X d ≫ onSummands X c := by
      apply biproduct.hom_ext'
      intro i
      rw [← Category.assoc,ι_onSummands,ι_onSummands,Linear.smul_comp,ι_onSummands,
        Pi.mul_apply,smul_smul,mul_comm]
    rw [h]
    rfl
  commutes' c := by
    have h : onSummands X (algebraMap ℂ (I → ℂ) c) = c • 𝟙 _ := by
      apply biproduct.hom_ext'
      intro i
      rw [ι_onSummands,Linear.comp_smul,Category.comp_id]
      rfl
    rw [h]
    rfl

/-- Pairwise separation of summands suffices to generate all
diagonal endomorphisms. -/
theorem onSummands_mem {J : Type} (c : J → I → ℂ)
    (hs : ∀ i j : I, i ≠ j → ∃ k, c k i ≠ c k j) (f : I → ℂ) :
    linearMap (onSummands X f) ∈ Algebra.adjoin ℂ (Set.range fun k ↦ linearMap (onSummands X (c k))) := by
  let S := Algebra.adjoin ℂ (Set.range fun k ↦ linearMap (onSummands X (c k)))
  change f ∈ S.comap (summandAlgebra X)
  apply all_functions_of_separating
  intro i j hij
  obtain ⟨k,hk⟩ := hs i j hij
  exact ⟨c k,Algebra.subset_adjoin ⟨k,rfl⟩,hk⟩

end Representations

end ClassicalFPP
