import AlgebraicFPP.CompactMutualGeneration
import AlgebraicFPP.CompactMultiplicityOccurrence
import AlgebraicFPP.Symplectic.SimpleEigenvalue

/-! Schur's lemma from a compact type of multiplicity one. -/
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

/-- A single compact multiplicity of dimension one suffices for
Schur's lemma on a simple module. -/
theorem OccursOnce.endomorphism {τ : CompactType A} {X : Representations.{0} P}
    (hm : τ.OccursOnce X.coaction)
    (hs : X.IsIrreducible) (g : X ⟶ X) : ∃ c : ℂ, g = c • 𝟙 X := by
  letI := τ.action
  letI := X.coaction
  obtain ⟨f,hf⟩ := hm.occurs
  obtain ⟨c,hc⟩ := hm.proportional (𝟙 X) (fun _ _ h ↦ h) f
    ((toComoduleHom (morphism_intertwines g)).comp f) hf
  have hn : ∃ t, f t ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨t,ht⟩ := hn
  exact ⟨c,scalar_of_eigenvector hs g c (f t) ht (hc t).symm⟩

end CompactType

end ClassicalFPP
