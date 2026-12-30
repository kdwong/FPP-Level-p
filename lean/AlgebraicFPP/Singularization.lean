import AlgebraicFPP.HCSelected

/-! The shifted parameter at proper coarsenings of a fixed parabolic. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionThree
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3072

namespace ClassicalFPP.SectionSix

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]

/-- The singularization conclusion of Salamanca-Riba–Vogan, Proposition 2.12,
Theorem 2.13 and Proposition 4.1(c), on the chosen fine Cartan. The equality
is for the full shifted parameter. -/
def SingularizationAt (X : HC.{0} ρP.pair) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (x : Dual ℂ Q.C.h) : Prop :=
  ∀ H : Q.C.h,
    (∃ T : P.kReal, (H : ℂ ⊗[ℝ] g) = Complex.I ⊗ₜ[ℝ] (T : g)) →
    (∀ a : Q.C.h.root, (a.1 H).im = 0) →
    (∀ a : Q.C.h.root, 0 ≤ (a.1 Q.grading).re → 0 ≤ (a.1 H).re) →
    nonnegativeRootSubalgebra Q.C.h H ≠ ⊤ →
    ∃ (B' : Type) (_ : CommRing B') (_ : HopfAlgebra ℂ B')
      (Q' : ProperThetaStableParabolic P B') (T : Q'.ambientPair.Presentation),
      letI := T
      ∃ (Z' : ABPTV.SelectedCohomologicalDatum Q' X)
      (e : Q'.C = Q.C), (e ▸ Q'.grading : Q.C.h) = H ∧
      (e ▸ (Z'.parameter + Q'.rhoU) : Dual ℂ Q.C.h) = x

end ClassicalFPP.SectionSix
