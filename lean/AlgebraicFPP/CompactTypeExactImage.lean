import AlgebraicFPP.SubquotientOccurrence
import ClassicalFPP.SelectedSubquotientExactSequence
import ClassicalFPP.SelectedConstituentCommonSource

/-! Locating a simple subquotient in the image of a representation map. -/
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
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {Y : Representations.{0} P}

variable {U W X : Representations.{0} P}

/-- In a sequence exact at Y, a simple constituent of Y whose
compact type is absent from W occurs in the image of U inside Y. -/
theorem separate_by_exact (f : U ⟶ Y) (g' : Y ⟶ W)
    (he : (linearMap f).range = (linearMap g').ker)
    (hx : X.IsIrreducible) (hs : Representations.IsSubquotient X Y)
    (τ : CompactType A) (ho : τ.Occurs X.coaction) (hn : ¬τ.Occurs W.coaction) :
    ∃ (N : Representations.{0} P) (i : N ⟶ Y), Function.Injective (linearMap i) ∧
      Representations.IsSubquotient X N ∧ Representations.IsSubquotient N U := by
  let N := (linearKernel g').asGK
  let i : N ⟶ Y := kernelInclusion g'
  have hi := kernelInclusion_injective g'
  have hr : (linearMap f).range = (linearMap i).range :=
    he.trans (range_kernelInclusion g').symm
  refine ⟨N,i,hi,?_,?_⟩
  · let S := ShortComplex.mk i g' (kernelInclusion_comp g')
    have hS : S.Exact := (shortComplex_exact_iff_range S).mpr (range_kernelInclusion g')
    refine (Representations.IsSubquotient.of_exact hx S hS hs).resolve_right ?_
    rintro ⟨M,j,q,hj,hq⟩
    have h : GK.IsSubquotient X W := ⟨M,j,q,mono_of_injective _ hj,epi_of_surjective _ hq⟩
    exact hn (ABPTV.occurs_of_gk_subquotient R R.linearReductivity h τ ho)
  obtain ⟨p,hp⟩ := exists_factor_of_range_le i hi f hr.le
  refine ⟨U,𝟙 _,p,fun _ _ e ↦ e,?_⟩
  intro v
  have hv : linearMap i v ∈ (linearMap f).range :=
    hr.symm ▸ LinearMap.mem_range_self (linearMap i) v
  obtain ⟨u,hu⟩ := hv
  exact ⟨u,hi ((LinearMap.congr_fun (congrArg linearMap hp) u).trans hu)⟩

end Representations

end ClassicalFPP
