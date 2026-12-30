import SharedGK.Modules.Basic
import SharedGK.Modules.Structure
import ClassicalFPP.RationalTangent

/-! Differentiation of a compact intertwiner with source the adjoint representation. -/

noncomputable section
open TauCeti.Comodule Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.ABPTV
open RationalComodule

universe u
variable {B l : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} (R : P.Presentation) (X : GK.{u} R.pair)

/-- If $F$ intertwines the compact action on the Lie algebra and on a
representation $X$, then the compact Lie algebra acts on $F$ by the bracket. -/
theorem adjoint_covariant_differential (F : l →ₗ[ℂ] X.V)
    (hF : ∀ k Z, X.compactAction k (F Z) = F (R.pair.adjoint k Z))
    (W : l) (hW : W ∈ P.inclusion.range) (Z : l) :
    X.lieAction W (F Z) = F ⁅W,Z⁆ := by
  letI := P.adjoint
  letI := Representations.coaction (P := P) (R := R) X
  have h : F.rTensor B ∘ₗ P.adjoint.coact =
      (Representations.coaction (P := P) (R := R) X).coact ∘ₗ F := by
    apply colinear_of_algebraicPoints R.separates
    intro p v
    obtain ⟨k, rfl⟩ := R.point_surjective p
    rw [← R.action_apply, R.adjoint_action, ← R.action_apply,
      Representations.action_coaction (P := P) (R := R)]
    exact (hF _ _).symm
  let G : Hom ℂ B l X.V := ⟨F,h⟩
  obtain ⟨D, rfl⟩ := hW
  have he := differential_natural D G Z
  rw [R.adjoint_differential] at he
  exact (LinearMap.congr_fun
    (Representations.differential (P := P) (R := R) X D) (F Z)).trans he

end ClassicalFPP.ABPTV
