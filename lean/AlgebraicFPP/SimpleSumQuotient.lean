import SharedGK.Modules.Basic
import AlgebraicFPP.SimpleSumTypeSpan
import AlgebraicFPP.FiniteSumRelations

/-! The quotient of the span of the selected compact types and its intrinsic kernel. -/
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

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The quotient from the span of the indicated types onto a simple sum has
as kernel the largest submodule containing none of the indicated types. -/
theorem IsTypeSpan.quotient_to_sum {J : Type} [Fintype J]
    {τ : I → CompactType A} {X : J → Representations.{0} P} {j : N ⟶ Y}
    (hj : IsTypeSpan τ j) (hm : ∀ k, (τ k).OccursOnce Y.coaction)
    (hs : ∀ a, (X a).IsIrreducible) (ht : ∀ a, ∃ k, (τ k).Occurs (X a).coaction)
    (ho : ∀ k, (τ k).Occurs (⨁ X).coaction) (hq : IsSubquotient (⨁ X) Y) :
    ∃ p : N ⟶ ⨁ X, Function.Surjective (linearMap p) ∧
      ∀ (L : Representations.{0} P) (l : L ⟶ N), Function.Injective (linearMap l) →
        (l ≫ p = 0 ↔ ∀ k, ¬(τ k).Occurs L.coaction) := by
  obtain ⟨M,i,q,hi,hq⟩ := hq
  have hM : GK.IsSubquotient (⨁ X) M :=
    ⟨M,𝟙 M,q,inferInstance,epi_of_surjective q hq⟩
  have hc := containsTypes_of_occurs i hi hm
    (fun k ↦ ABPTV.occurs_of_gk_subquotient R R.linearReductivity hM (τ k) (ho k))
  obtain ⟨z,hz⟩ := exists_factor_of_range_le i hi j (hj.2.2 M i hc)
  have hp := (hj.2.1.restrict_quotient i hi z hz q hq).surjective_to_sum hs ht
  refine ⟨z ≫ q,hp,fun L l hl ↦
    ⟨types_absent_on_kernel j hj.1 hm ho _ hp l hl,?_⟩⟩
  intro hn
  apply biproduct.hom_ext
  intro a
  rw [zero_comp]
  obtain ⟨k,hk⟩ := ht a
  exact zero_to_simple_of_no_type _ (hs a) (τ k) hk (hn k)

/-- Two quotients characterized by omission of the same compact types have
the same kernel. -/
theorem ker_eq_of_type_criterion {τ : I → CompactType A}
    {W W' : Representations.{0} P} (p : N ⟶ W) (q : N ⟶ W')
    (hp : ∀ (L : Representations.{0} P) (l : L ⟶ N), Function.Injective (linearMap l) →
        (l ≫ p = 0 ↔ ∀ k, ¬(τ k).Occurs L.coaction))
    (hq : ∀ (L : Representations.{0} P) (l : L ⟶ N), Function.Injective (linearMap l) →
        (l ≫ q = 0 ↔ ∀ k, ¬(τ k).Occurs L.coaction)) :
    (linearMap p).ker = (linearMap q).ker := by
  have h (L : Representations.{0} P) (l : L ⟶ N)
      (hl : Function.Injective (linearMap l)) : l ≫ p = 0 ↔ l ≫ q = 0 :=
    (hp L l hl).trans (hq L l hl).symm
  have hpq := (h _ _ (kernelInclusion_injective p)).mp (kernelInclusion_comp p)
  have hqp := (h _ _ (kernelInclusion_injective q)).mpr (kernelInclusion_comp q)
  apply le_antisymm
  · rw [← range_kernelInclusion p, LinearMap.range_le_ker_iff, ← linearMap_comp, hpq,
      linearMap_zero]
  · rw [← range_kernelInclusion q, LinearMap.range_le_ker_iff, ← linearMap_comp, hqp,
      linearMap_zero]

end Representations

end ClassicalFPP
