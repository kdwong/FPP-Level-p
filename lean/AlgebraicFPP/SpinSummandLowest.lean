import AlgebraicFPP.Symplectic.ProjectedMultiplicity
import ClassicalFPP.RationalFirstLevelTransport

/-! Transport of the lowest compact type on a fixed tempered summand. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open private projected_bijective from AlgebraicFPP.Symplectic.ProjectedMultiplicity

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {μ : CompactType A}
  {X Y U V : Representations.{0} P.pairCoordinates}

/-- A compact identification which intertwines the two projections
identifies their images. In particular the lowest type of the image
is unchanged, including when the tempered induction is reducible. -/
theorem lowest_on_fixed_summand
    (i : U ⟶ X) (p : X ⟶ U) (j : V ⟶ Y) (q : Y ⟶ V)
    (hu : i ≫ p = 𝟙 U) (hv : j ≫ q = 𝟙 V)
    (e : letI := X.coaction; letI := Y.coaction
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) X.V Y.V)
    (he : Function.Bijective e)
    (hp : ∀ z, Representations.linearMap (q ≫ j) (e z) =
      e (Representations.linearMap (p ≫ i) z)) (hl : D.IsLowest V.coaction μ) :
    D.IsLowest U.coaction μ := by
  letI := X.coaction
  letI := Y.coaction
  letI := U.coaction
  letI := V.coaction
  let a := (Representations.toComoduleHom (Representations.morphism_intertwines q)).comp
    (e.comp (Representations.toComoduleHom (Representations.morphism_intertwines i)))
  have ha : Function.Bijective a := (projected_bijective e he
    (Representations.linearMap i) (Representations.linearMap p)
    (Representations.linearMap j) (Representations.linearMap q)
    (fun z ↦ LinearMap.congr_fun (congrArg Representations.linearMap hu) z)
    (fun z ↦ LinearMap.congr_fun (congrArg Representations.linearMap hv) z) hp).1
  exact (isLowest_iff_of_bijectiveRationalHom D U.coaction V.coaction a ha μ).mpr hl

end ClassicalFPP.SectionSeven
