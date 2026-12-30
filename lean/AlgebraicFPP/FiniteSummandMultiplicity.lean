import AlgebraicFPP.CompactLineEndomorphism

/-! Compact multiplicities in a finite direct sum of representations of the pair. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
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
  (X : I → Representations.{0} P)

/-- All compact intertwiners of a type occurring in just one
summand have image in that summand. -/
theorem in_unique_summand (τ : CompactType A) (i : I)
    (hu : ∀ j : I, τ.Occurs (X j).coaction → j = i) :
    letI := τ.action
    letI := (⨁ X).coaction
    ∀ f : Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) (⨁ X).V, ∀ u,
      linearMap (biproduct.ι X i) (linearMap (biproduct.π X i) (f u)) = f u := by
  letI := τ.action
  letI := (⨁ X).coaction
  intro f u
  let e : ((⨁ X) ⟶ (⨁ X)) →+ (⨁ X).V :=
    { toFun := fun h ↦ linearMap h (f u)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have he := congrArg e (biproduct.total (f := X))
  rw [map_sum,Finset.sum_eq_single i] at he
  · exact he
  · intro j _ hji
    letI := (X j).coaction
    let b := (toComoduleHom (morphism_intertwines (biproduct.π X j))).comp f
    have hb : b.toLinearMap = 0 := by
      by_contra h
      exact hji (hu j ⟨b,h⟩)
    have hz : linearMap (biproduct.π X j) (f u) = 0 := LinearMap.congr_fun hb u
    change linearMap (biproduct.ι X j) (linearMap (biproduct.π X j) (f u)) = 0
    rw [hz,map_zero]
  exact fun hn ↦ (hn (Finset.mem_univ i)).elim

/-- A compact multiplicity one in a unique summand gives
multiplicity one in the direct sum. -/
theorem occursOnce_of_unique_summand (τ : CompactType A) (i : I)
    (hm : τ.OccursOnce (X i).coaction)
    (hu : ∀ j : I, τ.Occurs (X j).coaction → j = i) :
    τ.OccursOnce (⨁ X).coaction := by
  letI := τ.action
  letI := (X i).coaction
  letI := (⨁ X).coaction
  letI : AddCommGroup (Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) (⨁ X).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨a,ha⟩ := hm.occurs
  let f := toComoduleHom (morphism_intertwines (biproduct.ι X i))
  let q := toComoduleHom (morphism_intertwines (biproduct.π X i))
  have hi : Function.Injective (linearMap (biproduct.ι X i)) :=
    Function.LeftInverse.injective (g := linearMap (biproduct.π X i)) (fun x ↦
      LinearMap.congr_fun (congrArg linearMap (biproduct.ι_π_self X i)) x)
  have hn : f.comp a ≠ 0 := by
    intro h
    apply ha
    apply LinearMap.ext
    intro t
    apply hi
    rw [LinearMap.zero_apply,map_zero]
    change f.comp a t = 0
    rw [h,Hom.zero_apply]
  apply (finrank_eq_one_iff_of_nonzero' (f.comp a) hn).mpr
  intro b
  obtain ⟨c,hc⟩ := hm.proportional (𝟙 (X i)) (fun _ _ h ↦ h) a (q.comp b) ha
  refine ⟨c,DFunLike.ext _ _ fun t ↦ ?_⟩
  change c • linearMap (biproduct.ι X i) (a t) = b t
  rw [← map_smul,hc]
  exact in_unique_summand X τ i hu b t

end Representations

end ClassicalFPP
