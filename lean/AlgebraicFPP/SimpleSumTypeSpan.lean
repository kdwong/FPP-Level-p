import AlgebraicFPP.CompactTypeSpanImage

/-! A criterion for surjectivity onto a sum of simple modules. -/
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

open private injective_of_nonzero_from_irreducible from ClassicalFPP.SelectedConstituentCommonSource
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- A map to a finite sum of simple modules is surjective if it contains
each of a family of full isotypic subspaces meeting every summand. -/
theorem ContainsTypes.surjective_to_sum {J : Type} [Fintype J]
    {τ : I → CompactType A} {X : J → Representations.{0} P} {p : N ⟶ ⨁ X}
    (hp : ContainsTypes τ p) (hs : ∀ j, (X j).IsIrreducible)
    (ht : ∀ j, ∃ k, (τ k).Occurs (X j).coaction) :
    Function.Surjective (linearMap p) := by
  have he : cokernelProjection p = 0 := by
    apply biproduct.hom_ext'
    intro j
    rw [comp_zero]
    by_contra hn
    have hi := injective_of_nonzero_from_irreducible (hs j) _ hn
    obtain ⟨k,ho⟩ := ht j
    letI := (τ k).action
    letI := (X j).coaction
    letI := (⨁ X).coaction
    obtain ⟨a,ha⟩ := ho
    apply ha
    apply LinearMap.ext
    intro u
    apply hi
    rw [LinearMap.zero_apply,map_zero]
    change linearMap (biproduct.ι X j) (a u) ∈ (linearMap (cokernelProjection p)).ker
    rw [ker_cokernelProjection]
    exact hp k ((toComoduleHom (morphism_intertwines (biproduct.ι X j))).comp a) u
  intro v
  change v ∈ (linearMap p).range
  rw [← ker_cokernelProjection,he]
  exact LinearMap.mem_ker.mpr rfl

/-- The kernel of a quotient containing all the indicated multiplicity-one
types contains none of these types. -/
theorem types_absent_on_kernel {τ : I → CompactType A}
    {W L : Representations.{0} P}
    (j : N ⟶ Y) (hj : Function.Injective (linearMap j))
    (hm : ∀ k, (τ k).OccursOnce Y.coaction) (ho : ∀ k, (τ k).Occurs W.coaction)
    (p : N ⟶ W) (hp : Function.Surjective (linearMap p))
    (l : L ⟶ N) (hl : Function.Injective (linearMap l)) (he : l ≫ p = 0) :
    ∀ k, ¬(τ k).Occurs L.coaction := by
  intro k h
  letI := (τ k).action
  letI := L.coaction
  letI := N.coaction
  letI := W.coaction
  obtain ⟨a,ha⟩ := ho k
  obtain ⟨b,hb⟩ := h
  let c := (toComoduleHom (morphism_intertwines l)).comp b
  have hc : c.toLinearMap ≠ 0 := by
    intro hz
    apply hb
    apply LinearMap.ext
    intro t
    apply hl
    rw [LinearMap.zero_apply,map_zero]
    exact LinearMap.congr_fun hz t
  obtain ⟨d,hd⟩ := postcompose_surjective R.linearReductivity
    (toComoduleHom (morphism_intertwines p)) hp a
  obtain ⟨s,hs⟩ := (hm k).proportional j hj c d hc
  apply ha
  apply LinearMap.ext
  intro u
  have hf : linearMap p (d u) = a u := DFunLike.congr_fun hd u
  have h₀ : linearMap p (c u) = 0 := LinearMap.congr_fun (congrArg linearMap he) (b u)
  change a u = 0
  rw [← hf,← hs u,map_smul,h₀,smul_zero]

end Representations

end ClassicalFPP
