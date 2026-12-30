import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.AlgebraicKnappStein

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing


open CategoryTheory Representations

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  {X Y : Representations.{0} P}

/-- The image retains a compact type as soon as a vector of that type
has nonzero image. No cyclicity assumption is needed. -/
theorem image_contains_column (f : X ⟶ Y) (U : CompactType A)
    (hn : letI := U.action
          letI := X.coaction
          ∃ (j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin U.dim → ℂ) X.V)
            (v : Fin U.dim → ℂ), linearMap f (j v) ≠ 0) :
    U.Occurs (intertwinerImage f).coaction := by
  letI := U.action
  letI := X.coaction
  letI := (intertwinerImage f).coaction
  obtain ⟨j,v,hv⟩ := hn
  refine ⟨(toComoduleHom (morphism_intertwines (intertwinerToImage f))).comp j, ?_⟩
  intro hz
  apply hv
  change j v ∈ (linearMap f).ker
  rw [← ker_intertwinerToImage]
  exact LinearMap.congr_fun hz v

theorem operator_image_subquotient (f : X ⟶ Y) :
    Representations.IsSubquotient (intertwinerImage f) X :=
  ⟨X, 𝟙 X, intertwinerToImage f, fun _ _ h ↦ h, intertwinerToImage_surjective f⟩

def compactAtIso (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (e : X ≅ Y) :
    (compactAt κ X).Equiv (compactAt κ Y) := by
  refine (restrictMorphism κ e.hom).ofBijective
    (Function.bijective_iff_has_inverse.mpr ⟨linearMap e.inv, ?_, ?_⟩)
  · intro x
    exact LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) x
  intro y
  exact LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) y

end ClassicalFPP.SectionSix
