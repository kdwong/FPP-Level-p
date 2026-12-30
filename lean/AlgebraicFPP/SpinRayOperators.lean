import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRayMultiplicity
import AlgebraicFPP.SpinOrdinaryPrincipal

/-! The ordinary operator statements at a simple constituent. The algebraic
multiplicity of the distinguished type is available throughout the ray. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
variable {c : ℕ} {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)

def SpinRayExchangeFor (x : Fin c → ℝ) (I : Finset (Fin c)) (ε δ : ℕ)
    (Φ : CompactType A → ℝ → Branches)
    (X : HC.{0} ρP.pair) (μ : CompactType A) (allowed : CompactType A → Prop)
    (S : Ray → Representations.{0} P.pairCoordinates) : Prop :=
  ∀ J : Ray → HC.{0} ρP.pair, J origin = X →
      (∀ t, Simple (J t)) →
      (∀ t, Representations.IsSubquotient (ABPTV.inCoordinates ρP (J t))
        (S t)) →
      (∀ t, μ.Occurs (ABPTV.inCoordinates ρP (J t)).coaction) →
      SpinMultiplicityOne S μ →
        (ε = 1 → δ = 1 → Nonempty (SectionSeven.SplitData x I P K.complexPoints
          S (fun t ↦ ABPTV.inCoordinates ρP (J t)) μ)) ∧
        (∀ τ : CompactType A, allowed τ → Nonempty (Intertwiners x I (typeAt K.complexPoints τ)
          (fun t ↦ compactAt K.complexPoints (ABPTV.inCoordinates ρP (J t)))
          (Φ τ) (fun _ _ _ ↦ False)))

abbrev SpinRayExchanges (x : Fin c → ℝ) (I : Finset (Fin c)) (ε δ d : ℕ)
    (X : HC.{0} ρP.pair) (μ : CompactType A) (allowed : CompactType A → Prop)
    (S : Ray → Representations.{0} P.pairCoordinates) : Prop :=
  SpinRayExchangeFor (P := P) K x I ε δ (fun _ ↦ LineFactor d x I) X μ allowed S

end ClassicalFPP.SectionSeven
