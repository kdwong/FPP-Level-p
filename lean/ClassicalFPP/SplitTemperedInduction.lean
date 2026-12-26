import ClassicalFPP.SplitDiscreteSeries
import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.ExternalOrdinaryInduction

/-! Normalized unitary induction in a split Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

variable {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
  {Q : PairCoordinates C h}

/-- The inner parabolic is the intersection with the coarse Levi.
The projection to the discrete datum is the block projection followed
by the given projection of the fine Levi, which may omit its split centre.
The compact map is checked on the full ambient coordinate algebra. -/
structure RelativeSplitInduction (d c : Fin n → ℝ)
    (M : NormalizedData (L c) Q)
    (χ : PairCharacter M.parabolicData.parabolicPair)
    (Z : GKModule.{0} Q) : Prop where
  refines : ∀ i j, w c i < w c j → w d i < w d j
  parabolic : M.parabolicData.parabolic = (p d).comap (l c).incl
  discrete : ∃ j : l d →ₗ⁅ℂ⁆ h,
    DiscreteSplitFibre d Q (M.parabolicData.compact.coordinate.comp (r c)) j Z ∧
    ∀ Y : M.parabolicData.parabolic, ∀ X : p d, Y.val.val = X.val →
      M.parabolicData.projection Y = j (lemma47OriginalSplitLeviProjection n d X)
  compact : (χ.value : C) = 1
  zero : ∀ Y, χ.differential Y = 0

variable {d c : Fin n → ℝ} {M : NormalizedData (lemma47SplitLeviPair c) Q}
    {χ : PairCharacter M.parabolicData.parabolicPair} {Z : GKModule.{0} Q}
    (hP : EnvelopingCoaction.PreservesBracket (lemma47SplitLeviPair c).adjoint)

/-- The commuting algebra theorem at the unitary parameter, in the
Harish--Chandra category. We use only finiteness and splitting, with
no bound on the order of the R-group or assertion of multiplicity one.

Knapp--Stein, *Intertwining operators for semisimple groups II*,
Invent. Math. 60 (1980), Thm. 13.4(iii,iv), p. 74. See also Knapp,
*Commutativity of intertwining operators for semisimple groups*,
Compositio Math. 46 (1982), Main Theorem and §1. Apply these to the
factor with compact centre, with trivial differential on the remaining
central split torus, and pass to the compact-finite vectors. The
splitting is the orthogonal splitting in the unitary direct sum.
https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf
https://www.math.stonybrook.edu/~aknapp/pdf-files/compositio-1982.pdf -/
axiom unitary_induction_commutant
    (h : RelativeSplitInduction d c M χ Z) :
    let X := (M.parameterFunctor χ hP).obj Z
    FiniteDimensional ℂ (X ⟶ X) ∧
      ∀ {Y : GKModule.{0} (L c)} (i : Y ⟶ X), Function.Injective (GKModule.linearMap i) →
        ∃ q : X ⟶ Y, i ≫ q = 𝟙 Y

/-- A simultaneous finite decomposition in the algebraic pair category. -/
theorem RelativeSplitInduction.decomposition
    (h : RelativeSplitInduction d c M χ Z) :
    ((M.parameterFunctor χ hP).obj Z).HasFiniteIrreducibleSum := by
  obtain ⟨hf, hs⟩ := unitary_induction_commutant hP h
  exact GKModule.finite_sum_of_retractions hf hs

end ClassicalFPP.SectionFour
