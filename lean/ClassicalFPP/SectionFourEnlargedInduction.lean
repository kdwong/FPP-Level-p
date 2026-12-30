import AlgebraicFPP.Symplectic.SplitSelectedCartan
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourLemma44Theorem
import ClassicalFPP.SectionFourPlateauTransfer
import ClassicalFPP.SectionFourDualFirstLevel

/-! Ordinary induction on the enlarged symplectic factor. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "B" => originalNativeFullWeightBasis n

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (hU : ∀ (f : Fin (Nat.succ m) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)

include hU in
/-- If no moving character is a sign, induction from the retained blocks
gives both signs on the first noncompact level of the original module. -/
theorem enlarged_induction
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate) (hpos : H.PositiveOnFirstNoncompactLevel D)
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hr : ∀ i, ((B).repr Λ i).im = 0)
    {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range fun i ↦ |((B).repr Λ i).re|) ℓ h)
    (L : OrdinaryLines)
    (hL : SelectedLines μ hμ X δ hX hδ hw (symplecticTheorem23 n) L (R := fun k ↦ @NormalLines k))
    (hsep : ∀ i, 0 ≤ L.x i ∧ (L.x i ≤ ℓ ∨ h ≤ L.x i))
    (hsign : ¬ L.SignMoves h) (hmov : ∃ i, h ≤ L.x i) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) D X) := by
  let h23 := symplecticTheorem23 n
  obtain ⟨d,hd,tags,s,j,b,counts,hlen,normal⟩ :=
    selected_fine_cartan μ hμ X δ hX hδ hw h23 Λ hχ hr L hL (fun i ↦ (hsep i).1)
  have hb := RealFineAt.restored n μ hμ X δ hX hδ hw h23 hd
  have lines : d.AtGap ℓ h := ⟨L,tags,hsep,hsign,hmov⟩
  have low := fineParameters_chain_bound μ hμ X δ hX hδ hw h23 hU H hH hpos
    Λ hχ hr gap d hb
  exact oriented_enlarged_induction
    (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hw h23 hord H hH
      hlen normal hd hd.2.1 low counts lines gap.nonneg gap.width

end ClassicalFPP.SectionFour
