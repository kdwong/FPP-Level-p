import ClassicalFPP.RationalInducedTangent

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups TauCeti.Comodule

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe g v


variable {B : Type*} {𝔤 : Type g} [CommRing B] [Bialgebra ℂ B]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (k : LieSubalgebra ℂ 𝔤)

variable (P : GKCoordinates B 𝔤) [P.Presentation] (Q : GKCoordinates B k) [Q.Presentation]
  (Z : Representations.{v} Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (k.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp k.incl.toLinearMap)

/-- The identification of an inducing action carries the compact
coaction and its differential to the same balanced quotient. -/
theorem pairModule_tangent_iso
    (hinc : k.incl.comp Q.inclusion = P.inclusion)
    (hder : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : 𝔤),
        coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
    (a : k →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (ha : a = Z.action)
    (j : AlgebraicGroupLieAlgebra ℂ B → 𝔤) (hj : ∀ D, j D = P.inclusion D) :
    let W := compactLieInducedModule k a
    let X := pairModule k P Q Z hP hi hinc hder
    ∃ (c : TauCeti.Comodule ℂ B W) (e : W ≃ₗ[ℂ] X.V),
      e.toLinearMap.rTensor B ∘ₗ c.coact = X.coact ∘ₗ e.toLinearMap ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (z : compactLieInducedModule k a),
        UniversalEnvelopingAlgebra.ι ℂ (j D) • z =
          LinearMap.tensorComponent (tangentFunctional B D) (c.coact z) := by
  subst a
  intro W X
  refine ⟨X.coaction, LinearEquiv.refl ℂ _, ?_, fun D z ↦ ?_⟩
  · letI := X.coaction
    exact (Hom.id ℂ B X.V).map_coact
  · rw [hj]
    exact pairModule_tangent k P Q Z hP hi hinc hder D z

end ClassicalFPP.RationalInduction
