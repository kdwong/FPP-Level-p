import AlgebraicFPP.SpinSignature
import AlgebraicFPP.SpinBlockFamilies

/-! The genuine first-level families, with the infinitesimal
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

namespace ClassicalFPP.SectionSeven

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
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)

def chosenSpinBlockFamilies (order : ε ≤ δ) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD) :
    AtLowest D :=
  fun {X} {μ} {_B} [_] [_] Q [_] C hi hlow Λ ↦
    SpinBlockFamilies P hθ D Q C hD order hδ hpos (X := X) (μ := μ) hi hlow Λ

local notation "W" => chosenSpinBlockFamilies P hθ D hD order hδ hpos

/-- The inducing families at a given lowest type and at the unique
real dominant parameter of the given infinitesimal character. -/
def HasSpinBlockFamilies (order : ε ≤ δ) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (R : SpinTorus D (B₀))
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) : Prop :=
  GivenAtLowest (I := Fin a ⊕ Fin b) (D := D) (e := B₀) R J
    (chosenSpinBlockFamilies P hθ D hD order hδ hpos)

theorem HasSpinBlockFamilies.families
    (R : SpinTorus D (B₀))
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (h : HasSpinBlockFamilies P hθ D hD order hδ hpos R J) :
    HasSpinFamilies P hθ D hD order hδ hpos R J := by
  intro X hi hg hH Λ hχ hno μ hlow
  obtain ⟨B,hB,hHopf,Q,T,C,series⟩ := h X hi hg hH Λ hχ hno μ hlow
  letI := T
  refine ⟨B,hB,hHopf,Q,T,C,?_⟩
  intro ν hν
  exact SpinBlockFamilies.families P hθ D Q C hD order hδ hpos
    (X := X) (μ := μ) hi hlow (Λ := ν) (series ν hν)

end ClassicalFPP.SectionSeven
