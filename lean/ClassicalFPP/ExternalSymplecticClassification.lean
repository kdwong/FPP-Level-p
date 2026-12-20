import ClassicalFPP.ExternalRealFineLanglandsQuotient
import ClassicalFPP.ExternalLinearDiscreteSeriesClassification
import ClassicalFPP.SectionFourCentralOrdinaryInductionGeometry
import ClassicalFPP.SectionFourZeroPrincipalData

/-! The authorized classification inputs on the original symplectic data.

The fields specialize the reusable SR--V/Langlands statements to the
actual symplectic parabolics constructed in the project. They are explicit
external hypotheses. The selected subset of sign lines and the identification
of the actual discrete coefficient are conclusions of the subsequent proofs.
No global axiom is introduced.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.SRV

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- SR--V Propositions 4.1--4.2 and Theorem 4.3, including the real
infinitesimal character specialization, for the original symplectic groups.
Each field is an instance of an independently stated classification result. -/
structure SymplecticClassificationStatements : Prop where
  zero : ∀ n : ℕ, (originalZeroFinePrincipalData n).Proposition41LanglandsStatement
  real : ∀ (n s j b : ℕ) (hs : 2 * s ≤ n) (hpos : 0 < s)
      (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
      (hform : ∀ i, mu i =
        if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1),
      (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).RealLanglandsRealizationStatement
  discrete : ∀ (n s j b : ℕ) (hs : 2 * s ≤ n) (hpos : 0 < s)
      (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
      (hform : ∀ i, mu i =
        if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
      (J : InductionGeometry
        (centralOriginalCartanGeometry s hs hpos mu hmu hlen hform)
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu)),
      InductionGeometry.LinearDiscreteSeriesClassificationStatement
        (O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q}) J

end ClassicalFPP.OrdinaryInduction.SRV
