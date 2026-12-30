import SharedGK.Modules.Basic
import AlgebraicFPP.RealFormAlternatives

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSix SectionNine

open ClassicalLinearRealGroup Complexification
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

/-- The complex case of the first-level theorem cited in the proof on
p. 68, [DW26, §§2–4]. The identification is one of real Lie algebras.
The compact pair is the given maximal compact subgroup of the group. -/
def ComplexClassicalFirstLevel (H : ClassicalLinearRealGroup G) : Prop :=
  letI := H.simple
  ∀ (l : Type) [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l] [IsSimple ℂ l],
  ClassicalRootSystem l → (𝔤₀ ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ l) →
  ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A 𝔤₀)
    (h : H.HasCompactPair P),
    letI := P.complex_isKilling
    letI := HasCompactPair.finite_type (G := H) h
    ∀ (D : CompactWeightData P) (C : PositiveCartan (𝔤)), D.HasKillingNorm →
      FirstLevelAssertion (HasCompactPair.reductive (G := H) h) D C

/-- Reduction of Theorem 1.1 to the real matrix forms, using the result
for complex classical groups on the restriction-of-scalars summand. -/
theorem theorem11_of_real_forms (H : ClassicalLinearRealGroup G)
    (hc : RealFormClassification) (hdw : ComplexClassicalFirstLevel H)
    (hr : letI := H.simple
      ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A 𝔤₀)
        (h : H.HasCompactPair P),
      letI := P.complex_isKilling
      MatrixAlternatives P → Theorem11 G H) :
    Theorem11 G H := by
  letI := H.simple
  intro A a hA P D
  letI := P.complex_isKilling
  intro C h hD
  rcases real_or_complex hc H.classicalType P with hm | ⟨J,_,hs,hJ,⟨e⟩⟩
  · exact hr P h hm A P D C h hD
  · letI := hs
    exact hdw J hJ e P h D C hD

end ClassicalFPP.ABPTV
