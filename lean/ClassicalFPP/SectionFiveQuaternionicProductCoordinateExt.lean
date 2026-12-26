import ClassicalFPP.SectionFiveQuaternionicProductDefining
import ClassicalFPP.SectionFiveQuaternionicCompactDifferential
import ClassicalFPP.ProductCoordinateTensor

/-! Algebra homomorphisms on the compact product are determined by its defining matrix. -/

noncomputable section

set_option maxHeartbeats 600000
set_option quotPrecheck false

open Matrix ClassicalFPP.SectionFour Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Equality on the defining matrix implies equality on the complexified compact product. -/
theorem quaternionicCompactProductCoordinate_ext
    {f g : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] S}
    (h : (quaternionicCompactProductMatrix p q).map f =
      (quaternionicCompactProductMatrix p q).map g) : f = g := by
  let L := quaternionicCompactCoordinateAlgebra p
  let R := quaternionicCompactCoordinateAlgebra q
  have hb := congrArg (quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S) h
  change quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
    ((quaternionicCompactProductMatrix p q).map f.toLinearMap) =
      quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
        ((quaternionicCompactProductMatrix p q).map g.toLinearMap) at hb
  rw [quaternionicCompactProductMatrix_blocks p q f.toLinearMap,
    quaternionicCompactProductMatrix_blocks p q g.toLinearMap] at hb
  have hl : f.comp (productCoordinateInl L R).toAlgHom =
      g.comp (productCoordinateInl L R).toAlgHom := by
    apply quaternionicCompactUpperCoordinate_ext p
    apply (toSymplecticBlocks p S).injective
    exact congrArg Matrix.toBlocks₁₁ hb
  have hr : f.comp (productCoordinateInr L R).toAlgHom =
      g.comp (productCoordinateInr L R).toAlgHom := by
    apply quaternionicCompactUpperCoordinate_ext q
    apply (toSymplecticBlocks q S).injective
    exact congrArg Matrix.toBlocks₂₂ hb
  let Γ := productCoordinateTensorEquiv L R
  have he : f.comp Γ.toAlgHom = g.comp Γ.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro x
      change f (Γ (x ⊗ₜ[ℂ] 1)) = g (Γ (x ⊗ₜ[ℂ] 1))
      rw [productCoordinateTensorEquiv_inl]
      exact AlgHom.congr_fun hl x
    · apply AlgHom.ext
      intro x
      change f (Γ (1 ⊗ₜ[ℂ] x)) = g (Γ (1 ⊗ₜ[ℂ] x))
      rw [productCoordinateTensorEquiv_inr]
      exact AlgHom.congr_fun hr x
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Γ.surjective x
  exact AlgHom.congr_fun he y

end ClassicalFPP.SectionFive
