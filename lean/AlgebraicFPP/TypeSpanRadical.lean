import SharedGK.Modules.Basic
import AlgebraicFPP.TypeSpanDetection
import AlgebraicFPP.SimpleSumTypeSpan
import AlgebraicFPP.FiniteSumRelations

/-! Maps to simple modules from the span of the prescribed compact types. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
namespace Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {I : Type}
  {N Y : Representations.{0} P}

/-- The intrinsic quotient has the universal property of the maximal
semisimple quotient when its target is semisimple. -/
theorem IsTypeSpan.factor_to_simple {τ : I → CompactType A} {j : N ⟶ Y}
    (hj : IsTypeSpan τ j) (hm : ∀ k, (τ k).OccursOnce Y.coaction)
    {W : Representations.{0} P} (ho : ∀ k, (τ k).Occurs W.coaction)
    (p : N ⟶ W) (hp : Function.Surjective (linearMap p))
    (X : Representations.{0} P) (hX : X.IsIrreducible) (q : N ⟶ X) :
    ∃! f : W ⟶ X, p ≫ f = q := by
  have hN : GK.IsSubquotient W N := ⟨N,𝟙 N,p,inferInstance,epi_of_surjective p hp⟩
  have hocc (k : I) : (τ k).Occurs N.coaction :=
    ABPTV.occurs_of_gk_subquotient R R.linearReductivity hN (τ k) (ho k)
  have hz : kernelInclusion p ≫ q = 0 := by
    by_cases h : q = 0
    · rw [h,comp_zero]
    obtain ⟨k,hk⟩ := hj.occurs_of_nonzero hm hocc q h
    exact zero_to_simple_of_no_type _ hX (τ k) hk
      (types_absent_on_kernel j hj.1 hm ho p hp _ (kernelInclusion_injective p) (kernelInclusion_comp p) k)
  obtain ⟨f,hf⟩ := CokernelCofork.IsColimit.desc'
    (isColimitCokernelOfKer (kernelInclusion p) p (kernelInclusion_comp p)
      hp (range_kernelInclusion p).symm) q hz
  letI : Epi p := epi_of_surjective p hp
  exact ⟨f,hf,fun g hg ↦ (cancel_epi p).mp (hg.trans hf.symm)⟩

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The kernel is the intersection of the kernels of all maps to simple
modules, expressed by the submodules it contains. -/
theorem IsTypeSpan.radical {J : Type} [Fintype J] {τ : I → CompactType A}
    {j : N ⟶ Y} (hj : IsTypeSpan τ j) (hm : ∀ k, (τ k).OccursOnce Y.coaction)
    {X : J → Representations.{0} P} (hs : ∀ a, (X a).IsIrreducible)
    (ho : ∀ k, (τ k).Occurs (⨁ X).coaction)
    (p : N ⟶ ⨁ X) (hp : Function.Surjective (linearMap p))
    {L : Representations.{0} P} (l : L ⟶ N) :
    l ≫ p = 0 ↔ ∀ T : Representations.{0} P, T.IsIrreducible →
      ∀ q : N ⟶ T, l ≫ q = 0 := by
  constructor
  · intro h T hT q
    obtain ⟨f,rfl,_⟩ := hj.factor_to_simple hm ho p hp T hT q
    rw [← Category.assoc,h,zero_comp]
  intro h
  apply biproduct.hom_ext
  intro a
  rw [zero_comp,Category.assoc]
  exact h _ (hs a) _

end Representations

end ClassicalFPP
