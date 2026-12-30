import ClassicalFPP.AlgebraicKnappStein
import SharedGK.Subquotients.Multiplicities

/-! A compact type in the image of a composite intertwiner survives every factor. -/
noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFive.QuaternionicRay

variable {A g D : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]
  {U X Y Z : Representations.{0} P} [AddCommGroup D] [Module ℂ D]

def nonzero_on (δ : TauCeti.Comodule ℂ A D) (T : X ⟶ Y) : Prop :=
  letI := δ
  letI := X.coaction
  letI := Y.coaction
  ∃ f : TauCeti.Comodule.Hom ℂ A D X.V,
    (Representations.toComoduleHom (Representations.morphism_intertwines T)).comp f ≠ 0

theorem nonzero_on_of_image [FiniteDimensional ℂ D]
    (hred : IsLinearlyReductive.{0} A) (δ : TauCeti.Comodule ℂ A D) (T : X ⟶ Y)
    (hQ : letI := δ
          letI := (Representations.intertwinerImage T).coaction
          ∃ f : TauCeti.Comodule.Hom ℂ A D (Representations.intertwinerImage T).V,
            f.toLinearMap ≠ 0) :
    nonzero_on δ T := by
  letI := δ
  letI := X.coaction
  letI := Y.coaction
  let Q := Representations.intertwinerImage T
  letI := Q.coaction
  let q := Representations.toComoduleHom
    (Representations.morphism_intertwines (Representations.intertwinerToImage T))
  obtain ⟨fQ, hfQ⟩ := hQ
  obtain ⟨f, hf⟩ := RationalComodule.postcompose_surjective hred q
    (Representations.intertwinerToImage_surjective T) fQ
  refine ⟨f, ?_⟩
  intro hzero
  apply hfQ
  apply LinearMap.ext
  intro z
  have hz := DFunLike.congr_fun hf z
  change q (f z) = fQ z at hz
  exact hz.symm.trans (Subtype.ext (DFunLike.congr_fun hzero z))

theorem nonzero_on_of_factorization (δ : TauCeti.Comodule ℂ A D)
    {T : U ⟶ Z} (i : U ⟶ X) (R : X ⟶ Y) (p : Y ⟶ Z)
    (h : T = i ≫ R ≫ p) (hT : nonzero_on δ T) : nonzero_on δ R := by
  letI := δ
  letI := U.coaction
  letI := X.coaction
  letI := Y.coaction
  letI := Z.coaction
  obtain ⟨f,hf⟩ := hT
  let g := (Representations.toComoduleHom (Representations.morphism_intertwines i)).comp f
  refine ⟨g, fun he ↦ hf ?_⟩
  apply TauCeti.Comodule.Hom.ext
  intro z
  have hz := DFunLike.congr_fun he z
  change Representations.linearMap R (Representations.linearMap i (f z)) = 0 at hz
  change Representations.linearMap T (f z) = 0
  rw [h]
  change Representations.linearMap p (Representations.linearMap R
    (Representations.linearMap i (f z))) = 0
  rw [hz, map_zero]


end ClassicalFPP.SectionFive.QuaternionicRay
