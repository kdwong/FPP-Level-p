import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCForms
import AlgebraicFPP.SpinFamilies
import AlgebraicFPP.GenuineLowest

/-! Section 7 on the original algebraic Harish–Chandra pair.
The compact lattice supplies a lowest type. The adapted Cartan
and induction data may depend on that type. -/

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

def chosenSpinFamilies (order : ε ≤ δ) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD) :
    AtLowest D :=
  fun {X} {μ} {_B} [_] [_] Q [_] C hi hlow Λ ↦
    SpinFamilies P hθ D Q C hD order hδ hpos (X := X) (μ := μ) hi hlow Λ

local notation "W" => chosenSpinFamilies P hθ D hD order hδ hpos

/-- The inducing families at a given lowest type and at the unique
real dominant parameter of the given infinitesimal character. -/
def HasSpinFamilies (order : ε ≤ δ) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (R : SpinTorus D (B₀))
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) : Prop :=
  GivenAtLowest (I := Fin a ⊕ Fin b) (D := D) (e := B₀) R J
    (chosenSpinFamilies P hθ D hD order hδ hpos)

theorem validSpinFamilies (S : SpinTorus D (B₀))
    (hgood : ABPTV.GoodRangeIrreducibility P) :
    ValidAtLowest (I := Fin a ⊕ Fin b) (D := D) (e := B₀) S (W) := by
  intro X μ B _ _ Q _ C hi hlow Λ hg H hH hχ
  exact indefinite_of_spinFamilies P hθ D Q C hD order hδ hpos (X := X) (μ := μ)
    hi hlow Λ S hg H hH hχ hgood

/-- The first-level assertion on the genuine part of the compact
double cover. There is no hypothesis on the signs of the terminal
weights, or on the existence of a lowest type. -/
theorem genuineAssertion
    (S : SpinTorus D (B₀))
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hs : HasSpinFamilies P hθ D hD order hδ hpos S J) :
    ABPTV.GenuineAssertion S.z D J := by
  have ht : ValidAtLowest (I := Fin a ⊕ Fin b) (D := D) (e := B₀) S (W) :=
    validSpinFamilies P hθ D hD order hδ hpos S hgood
  exact genuine_of_lowest (I := Fin a ⊕ Fin b) (D := D) (e := B₀) (P := P) S J (W) ht hs

end ClassicalFPP.SectionSeven
