import AlgebraicFPP.CompactNaturalGeneration

/-! A simultaneous comparison of compact endomorphisms on a subquotient. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule
namespace CompactType

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
local notation "C" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor

/-- Lift a compact copy once, so that the same scalar is obtained for
every natural endomorphism of its multiplicity space. -/
theorem OccursOnce.scalar_over_subquotient {τ : CompactType A}
    {Y X : Representations.{0} P} (hm : τ.OccursOnce Y.coaction)
    (hX : Representations.IsSubquotient X Y)
    (f : τ.tangentObject P ⟶ (Res).obj X) (hf : f ≠ 0) :
    ∃ g : τ.tangentObject P ⟶ (Res).obj Y, g ≠ 0 ∧
      ∀ L : ∀ Z : Representations.{0} P,
        (τ.tangentObject P ⟶ (Res).obj Z) → (τ.tangentObject P ⟶ (Res).obj Z),
      (∀ (N Z : Representations.{0} P) (a : τ.tangentObject P ⟶ (Res).obj N) (q : N ⟶ Z),
        L Z (a ≫ (Res).map q) = L N a ≫ (Res).map q) →
      ∃ c : ℂ, L Y g = c • g ∧ L X f = c • f := by
  obtain ⟨N,i,q,hi,hq⟩ := hX
  letI := τ.action
  letI := X.coaction
  letI := N.coaction
  let j := toComoduleHom (morphism_intertwines q)
  obtain ⟨a,ha⟩ := postcompose_surjective R.linearReductivity j hq (τ.tangentHom P X f)
  let u := (τ.tangentHom P N).symm a
  have hu : linearMap u = a.toLinearMap :=
    (τ.tangentHom_linear P N u).symm.trans
      (congrArg Hom.toLinearMap ((τ.tangentHom P N).apply_symm_apply a))
  have he : u ≫ (Res).map q = f := by
    apply hom_ext
    rw [τ.tangentHom_comp P u q,hu,← τ.tangentHom_linear P X f]
    exact congrArg Hom.toLinearMap ha
  have hn : a.toLinearMap ≠ 0 := by
    intro h
    have h₀ : u = 0 := hom_ext (hu.trans h)
    rw [h₀,Limits.zero_comp] at he
    exact hf he.symm
  refine ⟨u ≫ (Res).map i,?_,?_⟩
  · intro h
    have hi' := τ.tangentHom_comp P u i
    rw [h,linearMap_zero,hu] at hi'
    exact hn (LinearMap.ext fun t ↦ hi ((LinearMap.congr_fun hi'.symm t).trans (map_zero _).symm))
  intro L hL
  obtain ⟨c,hc⟩ := hm.proportional i hi a (τ.tangentHom P N (L N u)) hn
  have h : L N u = c • u := by
    apply hom_ext
    rw [linearMap_smul,hu,← τ.tangentHom_linear P N (L N u)]
    exact LinearMap.ext fun t ↦ (hc t).symm
  refine ⟨c,?_,?_⟩
  · rw [hL,h,Linear.smul_comp]
  rw [← he,hL,h,Linear.smul_comp]

end CompactType

end ClassicalFPP
