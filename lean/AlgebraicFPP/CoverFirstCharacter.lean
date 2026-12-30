import ClassicalFPP.SectionSevenLeviCover
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

/-! The infinitesimal character of one factor of a product covering. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.LeviCover
open RationalComodule SectionFour

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  (M : LeviCover Γ γ₁ γ₂ Z J W)

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "j₁" => M.map.lie.toLieHom.comp (LieHom.inl ℂ g₁ g₂)

/-- Tensoring with a fixed nonzero vector in the second factor
gives an equivariant injection for the first Lie algebra. -/
theorem first_factor_injection (hw : Nontrivial W.V) :
    ∃ f : J.V →ₗ[ℂ] Z.V, Function.Injective f ∧
      ∀ X x, f (J.action X x) = (Z.action.comp (j₁)) X (f x) := by
  letI := hw
  obtain ⟨w,hw⟩ := exists_ne (0 : W.V)
  let t := (TensorProduct.mk ℂ J.V W.V).flip w
  have ht : Function.Injective t := by
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
    let r := (TensorProduct.rid ℂ J.V).toLinearMap.comp (l.lTensor J.V)
    have h : Function.LeftInverse r t := by
      intro v
      change TensorProduct.rid ℂ J.V (l.lTensor J.V (v ⊗ₜ[ℂ] w)) = v
      rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,hl,one_smul]
    exact h.injective
  letI := productRationalTensor J.coaction W.coaction
  letI := (M.map.pull Z).coaction
  refine ⟨M.tensor.toLinearMap.comp t,M.bijective.1.comp ht,?_⟩
  intro X x
  have h := M.action X 0 x w
  rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] at h
  exact h

/-- Restriction to the first Lie algebra already determines the
infinitesimal character of the first module. -/
theorem first_character (hw : Nontrivial W.V)
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g₁) →ₐ[ℂ] ℂ}
    (h : HasInfinitesimalCharacter (Z.action.comp (j₁)) χ) :
    HasInfinitesimalCharacter J.action χ := by
  obtain ⟨f,hf,he⟩ := M.first_factor_injection hw
  intro z v
  apply hf
  rw [SectionThree.intertwines_enveloping_lift _ _ f he,h z (f v),map_smul]

end ClassicalFPP.SectionSeven.LeviCover
