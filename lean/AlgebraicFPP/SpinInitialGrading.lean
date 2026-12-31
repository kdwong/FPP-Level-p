import AlgebraicFPP.SpinPrincipalInput
/-! Selection for the principal series at a fixed regular grading. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 2048
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (H : ℂ ⊗[ℝ] g₀) [(splitLevi P H).Presentation]
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hreal : complexificationConjugation g₀ H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A}
  (J₀ : ((Fin (c+d) → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)

variable {X : HC.{0} ρP.pair} {x : Fin c → ℝ} {ε δ : ℕ}

variable {allowed : CompactType A → Prop}
open Langlands.LinearAlgebraicGroups
variable (D : PositiveCartan (ℂ ⊗[ℝ] g₀)) (hD : D.positiveElement.val = H)
  (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

/-- At a fixed regular grading the compact
positive series can be constructed before choosing the Cartan. -/
theorem spinPrincipalImages_of_initial {y : Fin c → ℝ}
    (W : Ray → Representations.{0} P.pairCoordinates)
    (hseries : ∀ S : Ray → Representations.{0} P.pairCoordinates,
      (∀ t, Representations.IsSubquotient (W t) (S t)) →
      SpinPositiveSeries (P := P) K U x y I μ allowed S)
    (hinit : FineSpinRay (I := I) H K hP hreal hp J₀ D hD X fun S ↦
        (∀ t, Representations.IsSubquotient (W t) (S t)) ∧
        (ε = 1 → δ = 1 → OddOpposition (P := P) K x I ε δ X μ S)) :
    SpinPrincipalImages (I := I) H K hP hreal hp J₀ D hD U X μ ε δ x y allowed := by
  unfold SpinPrincipalImages
  refine FineSpinRay.mono H K hP hreal hp J₀ D hD hinit ?_
  intro S h
  exact ⟨fun J hj hs hq hu hm he hd ↦ h.2 he hd J hj hs hq hu hm he hd, hseries S h.1⟩

end ClassicalFPP.SectionSeven
