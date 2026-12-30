import SharedGK.Modules.Basic
import AlgebraicFPP.HCObject
import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.SectionThreeAlgebraicForwardCocycle
import AlgebraicFPP.CompactTypeIndex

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

open private compactEquivOfPairIso from ClassicalFPP.SectionThreeAlgebraicForwardCocycle
open Representations

include K in
/-- On the ordered standard module the simple image of an operator
nonzero on the lowest compact type is the selected constituent. -/
theorem selected_image_iso
    (S T : ClassicalFPP.Representations.{0} P) (J : HC.{0} R.pair) (μ : CompactType A₀)
    (op : S ⟶ T) (hJ : Simple J) (hsub : GK.IsSubquotient J.obj S)
    (hμ : μ.Occurs (inCoordinates R J).coaction)
    (hm : letI := μ.action
          letI := S.coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) S.V) = 1)
    (hirr : Simple (Representations.intertwinerImage op))
    (hn : letI := μ.action
          letI := S.coaction
          ∃ (i : TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) S.V) (u : Fin μ.dim → ℂ),
            Representations.linearMap op (i u) ≠ 0) :
    Nonempty (intertwinerImage op ≅ J.obj) := by
  letI := μ.action
  letI := S.coaction
  letI := (intertwinerImage op).coaction
  obtain ⟨i,u,hu⟩ := hn
  have hocc : μ.Occurs (intertwinerImage op).coaction := by
    let f := toComoduleHom (morphism_intertwines (intertwinerToImage op))
    refine ⟨f.comp i, fun hz ↦ hu ?_⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hz u)
  have hI : Representations.IsSubquotient (intertwinerImage op) S :=
    ⟨S,𝟙 S,intertwinerToImage op,fun _ _ h ↦ h,intertwinerToImage_surjective op⟩
  have hq : Representations.IsSubquotient (inCoordinates R J) S := by
    obtain ⟨N,a,b,ha,hb⟩ := hsub
    exact ⟨N,a,b,GK.injective a,GK.surjective b⟩
  exact nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates K.linearlyReductive ((Representations.simple_iff (intertwinerImage op)).mpr ((GK.simple_iff _).mp hirr))
    ((inCoordinates_simple R J).mp hJ) hI hq μ.action μ.simple.2 hocc hμ hm

/-- Identification of the image of the standard operator at the
compact real points, before any change of order. -/
theorem selected_image_restriction
    (S T : ClassicalFPP.Representations.{0} P) (J : HC.{0} R.pair) (μ : CompactType A₀)
    (op : S ⟶ T) (hJ : Simple J) (hsub : GK.IsSubquotient J.obj S)
    (hμ : μ.Occurs (inCoordinates R J).coaction)
    (hm : letI := μ.action
          letI := S.coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) S.V) = 1)
    (hirr : Simple (Representations.intertwinerImage op))
    (hn : letI := μ.action
          letI := S.coaction
          ∃ (i : TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) S.V) (u : Fin μ.dim → ℂ),
            Representations.linearMap op (i u) ≠ 0) :
    Nonempty ((restrictMorphism K.complexPoints op).range.toRepresentation.Equiv
      (krep (inCoordinates R J).coaction)) := by
  obtain ⟨e⟩ := selected_image_iso K S T J μ op hJ hsub hμ hm hirr hn
  exact ⟨(intertwinerImageRestrictEquiv K.complexPoints op).trans
    (compactEquivOfPairIso K.complexPoints e)⟩

end ClassicalFPP.SectionThree
