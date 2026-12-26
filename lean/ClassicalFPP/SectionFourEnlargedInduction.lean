import ClassicalFPP.SectionFourLemma44Theorem
import ClassicalFPP.SectionFourPlateauTransfer
import ClassicalFPP.SectionFourDualFirstLevel

/-! Ordinary induction on the enlarged symplectic factor. -/

noncomputable section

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HarishChandraAction (originalSymplecticCartanPair (Nat.succ m)) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest X.compactAction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (hpacket : ∀ r, Theorem23PacketStagesStatement (originalSymplecticCartanPair r))
    (hU : ∀ (f : Fin (Nat.succ m) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)

include hpacket hU in
/-- If no moving character is a sign, induction from the retained blocks
gives both signs on the first noncompact level of the original module. -/
theorem enlarged_induction
    {paramRel : SymplecticParameterRelation} {Δ : DiscreteSeriesParameter}
    (srv : SymplecticParameterLaws paramRel) (unique : RealLineSupportUniqueness)
    (hhol : HolomorphicDiscreteSeriesStatement Δ) (hord : OrdinaryCorrespondenceStatement paramRel Δ)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate) (hpos : H.PositiveOnFirstNoncompactLevel D)
    (Λ : (originalLowestPositiveCartan n μ hμ).DominantRealParameter)
    (hχ : X.HasInfinitesimalCharacter Λ.centralCharacter) (hout : Λ.OutsideFPP)
    {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range fun i ↦ |((B).repr Λ.val.val i).re|) ℓ h)
    (L : OrdinaryLines)
    (hL : SelectedLines μ hμ X δ hX hδ hw (symplecticTheorem23 n) L)
    (hsign : ¬ L.SignMoves h) (hmov : ∃ i, h ≤ L.x i) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  let h23 := symplecticTheorem23 n
  have hr := (native_absolute_gap (originalLowestPositiveCartan n μ hμ) B
    (originalNativeFull_rootSystem_range n) 0 Λ hout).1
  obtain ⟨d, hd, hcomp, hl, hb⟩ := srv.character n μ hμ V X δ hX hδ hw h23 Λ.val.val hχ hr
  obtain ⟨tags, s, j, b, counts, hlen, normal⟩ :=
    selectedLines_parameters μ hμ X δ hX hδ hw h23 (hpacket n) srv hord unique hd hcomp
      (fun z hz ↦ (hl z hz).1) L hL
  have lines := fineLines_at_gap d L gap hl tags hsign hmov
  have low := fineParameters_chain_bound μ hμ X δ hX hδ hw h23 (hpacket n) hU H hH hpos
    Λ.val.val hχ hr gap d hb
  rcases normal with hform | hform
  · exact oriented_enlarged_induction μ hμ X δ hX hδ hw h23 (hpacket n) srv hhol hord H hH
      hlen hform hd hcomp low counts lines gap.nonneg gap.width
  · obtain ⟨F, hF, he⟩ := centralDual_invariant_form X H hH
    have hi := oriented_enlarged_induction (dualWeight μ) (dualWeight_antitone μ hμ)
      (centralDualHarishChandraAction n X) (centralDualCompactType δ)
      (centralDualHarishChandraAction_irreducible n X hX) (centralDualCompact_lowest n _ _ hδ)
      (centralDualCompact_highest_integral n δ μ hw) h23 (hpacket n) srv hhol hord F hF
      (hlen.trans (dualWeight_centralRank μ).symm) (dualWeight_original_central_normal_form μ hform)
      (srv.dual n X.toGKModule d hd) (fineCompact_dual μ d hcomp) low.dual counts lines gap.nonneg gap.width
    rw [he] at hi
    obtain ⟨x, hx, y, hy, hx', hy'⟩ := hi
    exact ⟨x, centralDual_firstLevel_le X hx, y, centralDual_firstLevel_le X hy, hx', hy'⟩

end ClassicalFPP.SectionFour
