import AlgebraicFPP.Symplectic.CentralStageGeometry
import AlgebraicFPP.Symplectic.RelativeRadicalImage

/-! The central relative radical in the product coordinates of the coarser Levi. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Matrix WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

namespace RelativeNormalizedInductionData
variable {A B C g l W : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

theorem point_through_image (a : A ≃ₐc[ℂ] C)
    (e : W → g) (u : (C →ₐ[ℂ] ℂ) → W → g)
    (hu : ∀ q w, atPoint (q.comp a.toAlgEquiv.toAlgHom) P.adjoint (e w) = u q w)
    (p : B →ₐ[ℂ] ℂ) (v : N.radical.V) (w : W) (hw : N.radicalEmbedding v = e w) :
    N.radicalEmbedding (atPoint p N.radical.coaction v) =
      u ((p.comp N.compact.coordinate.toAlgHom).comp a.symm.toAlgEquiv.toAlgHom) w :=
  (N.radical_point_in_coordinates p v a (e w) hw).trans (hu _ w)

end RelativeNormalizedInductionData

section Image

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (S : Submodule ℂ W)
  (f : V →ₗ[ℂ] W) (hi : Function.Injective f) (hf : LinearMap.range f = S)
  (e : U ≃ₗ[ℂ] S)

private def throughImage : V ≃ₗ[ℂ] U :=
  (LinearEquiv.ofBijective (f.codRestrict S (fun v ↦ hf ▸ ⟨v,rfl⟩))
    ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), fun x ↦ by
      have hx : x.val ∈ LinearMap.range f := hf.symm ▸ x.property
      obtain ⟨v,hv⟩ := hx
      exact ⟨v,Subtype.ext hv⟩⟩).trans e.symm

private theorem throughImage_eq (v : V) : f v = (e (throughImage S f hi hf e v)).val :=
  (congrArg Subtype.val (e.apply_symm_apply (⟨f v, hf ▸ ⟨v,rfl⟩⟩ : S))).symm

end Image

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

local notation "d" => signedContent μ
local notation "c" => centralContentValue ∘ d
local notation "m" => centralContentIntermediateValue ∘ d
local notation "r" => (contentLevelIndexSet c 0).card
local notation "ν" => centralContentFactorWeight μ
local notation "e" => zeroFirstProductAxes c
local notation "k" => (nonzeroContentIndexSet c).card
local notation "S" => originalGradedLevi k (c ∘ (e).symm ∘ Sum.inr)
local notation "L" => originalGradedLevi n c
local notation "E" => zeroFactorProductLieEquiv c
local notation "N₀" => originalGradedRadical r (signedContent ν)
local notation "P" => (originalGradedParabolic n m).comap (L).incl
local notation "relativeRadical" => (originalGradedRadical n m).comap (L).incl
section ActualStage
variable (hc : centralContentValue ∘ signedContent μ ≠ (0 : Fin n → ℝ))
local notation "R" => (centralContentIntermediateNestedData μ hμ hc).relative

include hμ in
private theorem centralContentIntermediate_actualRadical_range :
    LinearMap.range (R).radicalEmbedding = (relativeRadical).toSubmodule :=
  subalgebra_range_of_intersection (L) (originalGradedRadical n m) (R).radicalEmbedding
    (centralContentIntermediateNestedData μ hμ hc).radical_eq

/-- The central nilradical identifies with the actual inducing
nilradical of the normalized relative stage, with its specified
embedding in the coarse Levi. -/
def centralContentIntermediate_actualRadicalEquiv : (R).radical.V ≃ₗ[ℂ] N₀ :=
  throughImage (relativeRadical).toSubmodule (R).radicalEmbedding (R).radical_injective
    (centralContentIntermediate_actualRadical_range μ hμ hc)
    (centralContentIntermediate_relativeRadicalEquiv μ hμ)

theorem centralContentIntermediate_actualRadicalEquiv_embedding (v : (R).radical.V) :
    (R).radicalEmbedding v =
      (E) ((centralContentIntermediate_actualRadicalEquiv μ hμ hc v).val, 0) :=
  throughImage_eq (relativeRadical).toSubmodule (R).radicalEmbedding (R).radical_injective
    (centralContentIntermediate_actualRadical_range μ hμ hc)
    (centralContentIntermediate_relativeRadicalEquiv μ hμ) v

end ActualStage
end ClassicalFPP.SectionFour
