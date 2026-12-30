import AlgebraicFPP.IntegralSignature
import AlgebraicFPP.IntegralBlockFamilies

/-! The integral first-level families, with the infinitesimal
character retained in the choice of the full blocks. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 570000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)

def chosenIntegralBlockFamilies (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD) :
    AtLowest D :=
  fun {X} {μ} {_B} [_] [_] Q [_] C hi hlow Λ ↦
    IntegralBlockFamilies P hθ D Q C hD hε hδ hpos (X := X) (μ := μ) hi hlow Λ

local notation "W" => chosenIntegralBlockFamilies P hθ D hD hε hδ hpos

/-- Existence of a positive Cartan adapted to a given lowest
compact type, with its corresponding inducing families. -/
def HasIntegralBlockFamilies (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) : Prop :=
  GivenIntegral (D := D) J (chosenIntegralBlockFamilies P hθ D hD hε hδ hpos)

theorem HasIntegralBlockFamilies.families
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (h : HasIntegralBlockFamilies P hθ D hD hε hδ hpos J) :
    HasIntegralFamilies P hθ D hD hε hδ hpos J := by
  intro X hi hH Λ hχ hno μ hlow
  obtain ⟨B,hB,hHopf,Q,T,C,series⟩ := h X hi hH Λ hχ hno μ hlow
  letI := T
  refine ⟨B,hB,hHopf,Q,T,C,?_⟩
  intro ν hν
  obtain ⟨H,hH⟩ := hH
  exact IntegralBlockFamilies.families P hθ D Q C hD hε hδ hpos
    (X := X) (μ := μ) hi hlow (Λ := ν) (series ν hν) H hH (by rw [hν]; exact hχ)

end ClassicalFPP.SectionSix
