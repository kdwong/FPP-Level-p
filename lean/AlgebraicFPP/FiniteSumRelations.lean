import AlgebraicFPP.FiniteSummandMultiplicity
import AlgebraicFPP.SubquotientOccurrence
import ClassicalFPP.SelectedSubquotientExactSequence

/-! Compact types and the relations among a finite family of submodules. -/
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

/-- Suppose that the compact type τ occurs in at most one member of
a finite family of submodules. It does not occur in the relations
among these submodules, even when their sum is not direct. -/
theorem not_occurs_sum_kernel (N : I → Representations.{0} P) (f : ∀ i, N i ⟶ Y)
    (hf : ∀ i, Function.Injective (linearMap (f i)))
    (τ : CompactType A) (i : I) (hu : ∀ j, τ.Occurs (N j).coaction → j = i) :
    ¬ τ.Occurs (linearKernel (biproduct.desc f)).asGK.coaction := by
  let a := biproduct.desc f
  let k := kernelInclusion a
  letI := τ.action
  letI := (⨁ N).coaction
  letI := (linearKernel a).asGK.coaction
  rintro ⟨u,hu'⟩
  let b := (toComoduleHom (morphism_intertwines k)).comp u
  apply hu'
  apply LinearMap.ext
  intro v
  have he := in_unique_summand N τ i hu b v
  have hz : linearMap a (b v) = 0 :=
    LinearMap.congr_fun (congrArg linearMap (kernelInclusion_comp a)) (u v)
  have hi : linearMap (biproduct.π N i) (b v) = 0 := by
    apply hf i
    rw [map_zero,← hz]
    have e : biproduct.ι N i ≫ a = f i := biproduct.ι_desc f i
    rw [← e]
    exact congrArg (linearMap a) he
  rw [hi,map_zero] at he
  apply kernelInclusion_injective a
  rw [LinearMap.zero_apply,map_zero]
  exact he.symm

/-- A compact type in a simple target detects every nonzero
morphism to that target. -/
theorem zero_to_simple_of_no_type {N X : Representations.{0} P} (q : N ⟶ X)
    (hx : X.IsIrreducible) (τ : CompactType A)
    (ho : τ.Occurs X.coaction) (hn : ¬τ.Occurs N.coaction) : q = 0 := by
  by_contra h
  haveI : Epi q := epi_of_surjective q (surjective_of_nonzero_of_irreducible q hx h)
  have hq : GK.IsSubquotient X N := ⟨N,𝟙 N,q,inferInstance,inferInstance⟩
  exact hn (ABPTV.occurs_of_gk_subquotient R R.linearReductivity hq τ ho)

end Representations

end ClassicalFPP
