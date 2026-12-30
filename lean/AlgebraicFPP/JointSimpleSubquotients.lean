import AlgebraicFPP.FiniteSumRelations

/-! Simultaneous realization of simple subquotients separated by compact types. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
namespace Representations
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {I : Type} [Fintype I]
  {Y : Representations.{0} P}

/-- Suppose the submodules Nᵢ of Y have simple quotients Xᵢ, each
with a compact type missing from all the other Nⱼ. Their direct sum
is a quotient of the sum of the Nᵢ inside Y. -/
theorem joint_simple_quotients (N X : I → Representations.{0} P)
    (f : ∀ i, N i ⟶ Y) (p : ∀ i, N i ⟶ X i)
    (hf : ∀ i, Function.Injective (linearMap (f i)))
    (hp : ∀ i, Function.Surjective (linearMap (p i)))
    (hx : ∀ i, (X i).IsIrreducible) (τ : I → CompactType A)
    (ho : ∀ i, (τ i).Occurs (X i).coaction)
    (hu : ∀ i j, (τ i).Occurs (N j).coaction → j = i) :
    Representations.IsSubquotient (⨁ X) Y := by
  haveI : ∀ i, Epi (p i) := fun i ↦ epi_of_surjective (p i) (hp i)
  refine SectionThree.isPairSubquotient_of_quotient_vanishes_on_kernel
    (biproduct.desc f) (biproduct.map p) (surjective_of_epi _) ?_
  apply biproduct.hom_ext
  intro i
  rw [Limits.zero_comp]
  exact zero_to_simple_of_no_type _ (hx i) (τ i) (ho i)
    (not_occurs_sum_kernel N f hf (τ i) i (hu i))

/-- It suffices to separate the types on submodules in which the
prescribed simple objects occur as subquotients. -/
theorem joint_simple_subquotients (N X : I → Representations.{0} P)
    (f : ∀ i, N i ⟶ Y)
    (hf : ∀ i, Function.Injective (linearMap (f i)))
    (h : ∀ i, Representations.IsSubquotient (X i) (N i))
    (hx : ∀ i, (X i).IsIrreducible) (τ : I → CompactType A)
    (ho : ∀ i, (τ i).Occurs (X i).coaction)
    (hu : ∀ i j, (τ i).Occurs (N j).coaction → j = i) :
    Representations.IsSubquotient (⨁ X) Y := by
  choose B b p hb hp using h
  refine joint_simple_quotients B X (fun i ↦ b i ≫ f i) p
    (fun i ↦ (hf i).comp (hb i)) hp hx τ ho ?_
  intro i j hj
  have hs : GK.IsSubquotient (B j) (N j) :=
    ⟨B j,b j,𝟙 _,mono_of_injective _ (hb j),inferInstance⟩
  exact hu i j (ABPTV.occurs_of_gk_subquotient R R.linearReductivity hs (τ i) hj)

end Representations

end ClassicalFPP
