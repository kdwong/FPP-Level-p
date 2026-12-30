import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma44Compact
import ClassicalFPP.ExternalFineLanglandsQuotient
import ClassicalFPP.SectionFourCentralOrdinaryInductionGeometry
import ClassicalFPP.SectionFourCentralLinearLeviCoordinates
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters
import ClassicalFPP.SectionFourZeroPrincipalData
import ClassicalFPP.OrdinaryDiscretePlaneTensor

/-! # The complete statement of Lemma 4.4

`Lemma44Statement` is a proposition, not an admitted theorem. It may be
used explicitly as a hypothesis in subsequent propositions. Its inducing
assertion concerns every prescribed irreducible representation with the
specified central lowest compact type, and hence also the selected central
representation. The same representation is the target of the asserted
Langlands quotient. All rational compact actions, including disconnected
components, belong to the conclusion.

Reference: FPP_Classical_Revised.tex, Lemma `centralnormal`.
-/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

section Planes

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "I" => centralOriginalInductionGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "coordinates" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform

/-- The prescribed representation is a Langlands quotient of actual
normalized induction from exactly s discrete planes D_2, j coordinate
signs and b trivial lines. The ordinary parabolic is chosen together with
the dominant real continuous parameter. The Lie maps and full compact
maps are those of the actual central ordinary Levi. -/
def CentralPlaneInducingDatum

    (Y : HC.{0} (splitSymplecticPresentation n).pair) : Prop :=
  ∃ J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T),
    (I).SameCompactRestrictions J ∧
    ∃ (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := n) s))
      (nu : Module.Dual ℂ (G).splitSpace),
      S.card = j ∧ J.IsDominant nu ∧
      (∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin n) ℝ),
        H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (nu H).im = 0) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane (F) (P) (coordinates))
        (coordinates).compact (centralOrdinarySubsetSign s hs S)) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation n) Y)
        (J.data.ordinaryFrom Z nu)

end Planes

/-- The complete inducing assertion for a central weight in normal
form. When s is zero the assertion uses the actual minimal principal
series; its character is a product of precisely j distinct coordinate
signs. This includes rank zero. -/
def CentralNormalInductionStatement
    {n s j b : ℕ} (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) : Prop :=
  ∀
    (Y : HC.{0} (splitSymplecticPresentation n).pair)
    (delta : CompactType (compactSymplecticCoordinateAlgebra n)),
    (ABPTV.inCoordinates (splitSymplecticPresentation n) Y).IsIrreducible →
    (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) Y).coaction delta →
    (originalNativeCompactWeightData n).IsHighestWeight delta
      (originalNativeCompactWeight n (fun i ↦ (mu i : ℂ))) →
    ∀ psi : Module.Dual ℂ (originalNativeFullCartan n),
      HasInfinitesimalCharacter Y.obj.lieAction
        ((originalLowestPositiveCartan n mu hmu).centralCharacter psi) →
      (∀ i, ((originalNativeFullWeightBasis n).repr psi i).im = 0) →
      if hpos : 0 < s then
        CentralPlaneInducingDatum (by omega) hpos mu hmu hlen hform Y
      else
        ∃ (S : Set.powersetCard (Fin n) j) (nu : Module.Dual ℂ (Fin n → ℂ)),
          OrdinaryInduction.ZeroFinePrincipalData.IsDominant nu ∧
          (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate nu i).im = 0) ∧
          OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation n) Y)
            ((originalZeroFinePrincipalData n).principal
              (zeroFineSignModule (zeroSignCartanPair n)
                (∏ i ∈ S.val, Multiplicative.ofAdd (Pi.single i 1))) nu)

/-- Lemma 4.4, with both exterior inequalities and the full real inducing
assertion. The oriented central weight is chosen once. Every prescribed
irreducible module with this lowest compact type and real infinitesimal
character has the asserted inducing datum; it is never replaced by a
module having only the same numerical invariants.

This definition introduces no axiom and supplies no proof of the lemma.
Subsequent results may take `h44 : Lemma44Statement` as a hypothesis. -/
def Lemma44Statement : Prop :=
  ∀ (n : ℕ) (mu : Fin n → ℤ), Antitone mu →
    (∃ (s j b : ℕ) (mu₀ : Fin (centralRank mu) → ℤ),
      (mu₀ = centralWeight mu ∨ mu₀ = dualWeight (centralWeight mu)) ∧
      ∃ (hmu₀ : Antitone mu₀) (hlen : 2 * s + j + b = centralRank mu)
        (hform : ∀ i, mu₀ i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1),
        CentralNormalInductionStatement mu₀ hmu₀ hlen hform) ∧
    (∀ i : Fin n, i.val + 1 = (positiveIndices mu).card →
      ((positiveIndices mu).card : ℤ) - (negativeIndices mu).card + 1 ≤ mu i) ∧
    (∀ i : Fin n, i.val = n - (negativeIndices mu).card →
      mu i ≤ ((positiveIndices mu).card : ℤ) - (negativeIndices mu).card - 1)

end ClassicalFPP.SectionFour
