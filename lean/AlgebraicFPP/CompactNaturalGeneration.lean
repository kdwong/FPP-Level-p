import AlgebraicFPP.CompactTangentObject

/-! Compact generation from a natural operation on multiplicities. -/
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
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [R : P.Presentation]
local notation "C" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor

variable {P}

/-- A natural operation on compact multiplicities that sends zero to
zero and is nonvanishing on every copy in $X$ realizes generation. -/
theorem generates_of_natural (τ σ : CompactType A) (X : Representations.{0} P)
    (b : ∀ Y : Representations.{0} P,
      (τ.tangentObject P ⟶ (Res).obj Y) → (σ.tangentObject P ⟶ (Res).obj Y))
    (h₀ : ∀ Y, b Y 0 = 0)
    (hnat : ∀ (N Y : Representations.{0} P) (f : τ.tangentObject P ⟶ (Res).obj N) (q : N ⟶ Y),
      b Y (f ≫ (Res).map q) = b N f ≫ (Res).map q)
    (hX : ∀ f, f ≠ 0 → b X f ≠ 0) :
    τ.Generates σ X := by
  letI := τ.action
  letI := σ.action
  intro N i hi₀
  letI := N.coaction
  intro a ha
  let f := (τ.tangentHom P N).symm a
  have hf : linearMap f = a.toLinearMap :=
    (τ.tangentHom_linear P N f).symm.trans
      (congrArg Hom.toLinearMap ((τ.tangentHom P N).apply_symm_apply a))
  have hi : f ≫ (Res).map i ≠ 0 := by
    intro h
    have he := τ.tangentHom_comp P f i
    rw [h,linearMap_zero,hf] at he
    apply ha
    exact LinearMap.ext fun t ↦ hi₀ ((LinearMap.congr_fun he.symm t).trans (map_zero _).symm)
  refine ⟨σ.tangentHom P N (b N f),?_,?_⟩
  · intro e
    have hb : b N f = 0 := hom_ext ((σ.tangentHom_linear P N (b N f)).symm.trans e)
    apply hX _ hi
    rw [hnat,hb,CategoryTheory.Limits.zero_comp]
  intro Y q hq
  have hq' : f ≫ (Res).map q = 0 := by
    apply hom_ext
    rw [τ.tangentHom_comp P f q,hf,hq,linearMap_zero]
  have he := hnat N Y f q
  rw [hq',h₀] at he
  rw [σ.tangentHom_linear P N,← σ.tangentHom_comp P (b N f) q,← he,linearMap_zero]

end CompactType

end ClassicalFPP
