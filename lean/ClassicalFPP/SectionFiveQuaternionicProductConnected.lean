import ClassicalFPP.SectionFiveQuaternionicCompactConnected
import ClassicalFPP.SectionFiveQuaternionicCompactInclusion
import ClassicalFPP.ProductCoordinateTensor
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! Connectedness of the original quaternionic compact product. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem symplecticProductCoordinate_connectedSpace (p q : ℕ) :
    ConnectedSpace (PrimeSpectrum
      ((symplecticCoordinateAlgebra ℂ p) ⊗[ℂ]
        (symplecticCoordinateAlgebra ℂ q))) := by
  let f := (symplecticGroupScheme ℂ p).X.hom
  let g := (symplecticGroupScheme ℂ q).X.hom
  letI : GeometricallyConnected f := symplecticGroupScheme_geometricallyConnected ℂ p
  letI : Smooth f := symplecticGroupScheme_smooth ℂ p
  letI : UniversallyOpen f := inferInstance
  letI : GeometricallyConnected g := symplecticGroupScheme_geometricallyConnected ℂ q
  letI : ConnectedSpace ((symplecticGroupScheme ℂ q).X.left : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton g
  have hp : ConnectedSpace ↥(pullback f g) := inferInstance
  exact (Scheme.homeoOfIso (pullbackSpecIso ℂ
    (symplecticCoordinateAlgebra ℂ p) (symplecticCoordinateAlgebra ℂ q))).connectedSpace_iff.mp hp

private theorem symplecticProductCoordinate_connected (p q : ℕ)
    (a : (symplecticCoordinateAlgebra ℂ p) ⊗[ℂ]
      (symplecticCoordinateAlgebra ℂ q)) (ha : a * a = a) :
    a = 0 ∨ a = 1 := by
  letI := symplecticProductCoordinate_connectedSpace p q
  have hi : IsIdempotentElem a := ha
  have hc : IsClopen ((PrimeSpectrum.basicOpen a : TopologicalSpace.Opens _) : Set _) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨a, hi, rfl⟩
  rcases isClopen_iff.mp hc with h0 | h1
  · left
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem hi (by simp [IsIdempotentElem])
    apply SetLike.ext'
    simpa [PrimeSpectrum.basicOpen_zero] using h0
  · right
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem hi (by simp [IsIdempotentElem])
    apply SetLike.ext'
    simpa [PrimeSpectrum.basicOpen_one] using h1

/-- The original quaternionic compact product has no nontrivial idempotents
after complexification. -/
theorem quaternionicCompactProductCoordinate_connected (p q : ℕ)
    (a : ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
    (ha : a * a = a) : a = 0 ∨ a = 1 := by
  let e := productCoordinateTensorEquiv
    (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)
  let f := (quaternionicCompactSymplecticHopfEquiv p).toAlgEquiv.symm
  let g := (quaternionicCompactSymplecticHopfEquiv q).toAlgEquiv.symm
  let t := (Algebra.TensorProduct.congr f g).symm.trans e
  have ht : t (t.symm a) * t (t.symm a) = t (t.symm a) := by
    rw [t.apply_symm_apply, ha]
  have hb : t.symm a * t.symm a = t.symm a := by
    apply t.injective
    simpa only [map_mul] using ht
  rcases symplecticProductCoordinate_connected p q (t.symm a) hb with h0 | h1
  · left
    apply t.symm.injective
    simpa only [map_zero] using h0
  · right
    apply t.symm.injective
    simpa only [map_one] using h1

end ClassicalFPP.SectionFive
