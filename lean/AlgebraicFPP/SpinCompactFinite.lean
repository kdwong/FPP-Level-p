import ClassicalFPP.SectionSixCompactAction
import AlgebraicFPP.CompactRealization

/-! Finiteness of the compact multiplicities used for the Knapp–Stein operators. -/

noncomputable section
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven
open SectionSix
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  (K : ABPTV.CompactRealization A)

theorem finite_at_compact_points (T : Representations.{0} P)
    (h : FiniteTypeMultiplicities T.coaction) (τ : CompactType A) :
    FiniteDimensional ℂ ((typeAt K.complexPoints τ).IntertwiningMap (compactAt K.complexPoints T)) := by
  letI := T.coaction
  letI := τ.action
  letI : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) T.V) :=
    h τ.dim τ.action τ.simple
  exact Module.Finite.equiv (restrictionHomEquiv K.complexPoints K.separating τ.action T.coaction)

end ClassicalFPP.SectionSeven
