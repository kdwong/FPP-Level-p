import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationSelectedImage
import AlgebraicFPP.DeformationImageOrder

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- The contribution at a reducible parameter is the rank of the
ordered operator. The final numerical equality is the isotypic part of
Lemma 3.11. There is no equality of the two full standard modules among
the hypotheses. -/
theorem selected_operator_multiplicity (J : Ray → HC.{0} R.pair) (μ τ : CompactType A₀)
    (S₁ S₂ : Ray → ClassicalFPP.Representations.{0} P)
    (J' : Ray → HC.{0} R.pair) (op : ∀ t, S₁ t ⟶ S₂ t)
    (hJ' : ∀ t, Simple (J' t)) (hsub' : ∀ t, GK.IsSubquotient (J' t).obj (S₁ t))
    (hμ' : ∀ t, μ.Occurs (inCoordinates R (J' t)).coaction)
    (hm' : ∀ t, letI := μ.action
                letI := (S₁ t).coaction
                Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) (S₁ t).V) = 1)
    (hirr : ∀ t, Simple (Representations.intertwinerImage (op t)))
    (hn : ∀ t, letI := μ.action
               letI := (S₁ t).coaction
               ∃ (i : TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) (S₁ t).V) (u : Fin μ.dim → ℂ),
                 Representations.linearMap (op t) (i u) ≠ 0)
    (hsort : ∀ t, Module.finrank ℂ (τ.isotypic (inCoordinates R (J t)).coaction) =
      Module.finrank ℂ (τ.isotypic (inCoordinates R (J' t)).coaction)) (t : Ray) :
    Nonempty (IntertwiningMap (krep τ.action) (krep (inCoordinates R (J t)).coaction) ≃ₗ[ℂ]
      (Representations.compactMultiplicityMap K.complexPoints (krep τ.action) (op t)).range) := by
  letI : IsSemisimpleRepresentation (krep (S₁ t).coaction) :=
    restriction_semisimple K.complexPoints K.separating K.linearlyReductive (S₁ t).coaction
  obtain ⟨e⟩ := selected_image_restriction K (S₁ t) (S₂ t) (J' t) μ (op t)
    (hJ' t) (hsub' t) (hμ' t) (hm' t) (hirr t) (hn t)
  exact multiplicity_range_in_order K (J t) (J' t) τ
    (Representations.restrictMorphism K.complexPoints (op t)) e (hsort t)

end ClassicalFPP.SectionThree
