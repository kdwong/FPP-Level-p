import AlgebraicFPP.Symplectic.NeutralRank
import ClassicalFPP.AlgebraicKnappStein

/-! Constancy of the rank on the selected summand under a change of compact realization. -/
noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFive.QuaternionicRay

private theorem projected_bijective {X Y U V : Type} (j : X → Y) (hj : Function.Bijective j)
    (i₀ : U → X) (p₀ : X → U) (i : V → Y) (p : Y → V)
    (h₀ : Function.LeftInverse p₀ i₀) (h : Function.LeftInverse p i)
    (hf : ∀ x, i (p (j x)) = j (i₀ (p₀ x))) :
    Function.Bijective (fun z ↦ p (j (i₀ z))) ∧
      ∀ z, i (p (j (i₀ z))) = j (i₀ z) := by
  have hi (z : U) : i (p (j (i₀ z))) = j (i₀ z) := by rw [hf, h₀ z]
  refine ⟨⟨?_, ?_⟩, hi⟩
  · intro x y hxy
    exact h₀.injective (hj.1 ((hi x).symm.trans ((congrArg i hxy).trans (hi y))))
  · intro y
    obtain ⟨x, hx⟩ := hj.2 (i y)
    refine ⟨p₀ x, h.injective ?_⟩
    change i (p (j (i₀ (p₀ x)))) = i y
    rw [hi, ← hf, hx, h y]

variable {A g D : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]
  {U₀ U X₀ X Y₀ Y : Representations.{0} P} [AddCommGroup D] [Module ℂ D]

abbrev onMultiplicity (c : TauCeti.Comodule ℂ A D) (q : X ⟶ Y) :=
  letI := c
  letI := X.coaction
  letI := Y.coaction
  RationalComodule.postcompose (U := D)
    (Representations.toComoduleHom (Representations.morphism_intertwines q))

theorem projected_rank [FiniteDimensional ℂ D]
    (hred : IsLinearlyReductive.{0} A) (c : TauCeti.Comodule ℂ A D)
    (i₀ : U₀ ⟶ X₀) (p₀ : X₀ ⟶ U₀) (i : U ⟶ X) (p : X ⟶ U)
    (h₀ : i₀ ≫ p₀ = 𝟙 U₀) (h : i ≫ p = 𝟙 U) (q₀ : X₀ ⟶ Y₀) (q : X ⟶ Y) :
    letI := X₀.coaction
    letI := X.coaction
    letI := Y₀.coaction
    letI := Y.coaction
    ∀ (j : TauCeti.Comodule.Hom ℂ A X₀.V X.V) (k : TauCeti.Comodule.Hom ℂ A Y₀.V Y.V),
      Function.Bijective j → Function.Bijective k →
      (∀ z, Representations.linearMap (p ≫ i) (j z) =
        j (Representations.linearMap (p₀ ≫ i₀) z)) →
      (∀ z, Representations.linearMap q (j z) = k (Representations.linearMap q₀ z)) →
      Module.finrank ℂ (onMultiplicity c (i ≫ q)).range =
        Module.finrank ℂ (onMultiplicity c (i₀ ≫ q₀)).range := by
  letI := X₀.coaction
  letI := X.coaction
  letI := Y₀.coaction
  letI := Y.coaction
  intro j k hj hk hf hq
  letI := U₀.coaction
  letI := U.coaction
  letI := c
  let a := (Representations.toComoduleHom (Representations.morphism_intertwines p)).comp
    (j.comp (Representations.toComoduleHom (Representations.morphism_intertwines i₀)))
  obtain ⟨ha,ha'⟩ := projected_bijective j hj
    (Representations.linearMap i₀) (Representations.linearMap p₀)
    (Representations.linearMap i) (Representations.linearMap p)
    (fun z ↦ LinearMap.congr_fun (congrArg Representations.linearMap h₀) z)
    (fun z ↦ LinearMap.congr_fun (congrArg Representations.linearMap h) z) hf
  refine postcompose_rank (W := D) hred
    (Representations.toComoduleHom (Representations.morphism_intertwines (i₀ ≫ q₀)))
    (Representations.toComoduleHom (Representations.morphism_intertwines (i ≫ q))) a k ha hk ?_
  intro z
  exact (hq (Representations.linearMap i₀ z)).symm.trans
    (congrArg (Representations.linearMap q) (ha' z).symm)


end ClassicalFPP.SectionFive.QuaternionicRay
