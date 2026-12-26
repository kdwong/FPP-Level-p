import ClassicalFPP.SectionFourOriginalUnitaryWitnessTypes
import ClassicalFPP.SectionFourOriginalLocalReversalTransfer

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- A horizontal two-strip in the specified direction. -/
def reversalDirectionalStrip {m : ℕ} (ε : UnitaryDirection)
    (row₀ row₁ : Fin m → ℤ) : Prop :=
  match ε with
  | .plus => IsHorizontalTwoStrip row₀ row₁
  | .minus => IsHorizontalTwoStrip row₁ row₀

variable {n : ℕ}
private local instance unitaryReversalTransferRealKilling (m : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance unitaryReversalTransferComplexKilling (m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalSymplecticCartanPair (n + 1)) V)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
  (hX : X.IsIrreducible)
  (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest X.compactAction δ)
  (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : Theorem23Statement (originalSymplecticCartanPair (n + 1)))

set_option backward.isDefEq.respectTransparency.types true

local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "C" => originalContentBottomLayerCartan (n + 1) μ hμ hc
local notation "Q" => originalContentParabolic (n + 1) μ hμ hc
local notation "I" => originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
local notation "Z" => (I).selectedLevi h23
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "κ" => originalCommonDeterminantWeight (n + 1) μ hμ hc (C)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "c" => signedContent μ
local notation "ζ" => originalContentTwistedWeight (n + 1) μ hμ hc (C)

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "P₂" => originalGradedLeviPair r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) c
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha
local notation "η" => (fun i : Fin r ↦ originalNativeCompactWeightCoordinates (n + 1)
  (ζ μ) ((Axes).symm (.inr i)))


variable (d : UnitaryBlockDatum p q) (k : Fin d.length)
local notation "ν" => contentLocalReversedRow c a d k μ

set_option maxHeartbeats 800000 in
/-- A witness on the reversed lowest weight of the same actual unitary
factor transfers to the same original representation. The actual full
Levi minimum follows from the proved local reversal norm identity. -/
theorem original_lemma42_reversed_actual_unitary_transfer
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation (C).realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (F : UnitarySignatureContext (P₁) p q)
    (hcompact : ∀ η₀ hη₀, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (F.compactType η₀ hη₀) η₀)
    (Y : GKModule.{0} (P₁)) (W : GKModule.{0} (P₂))
    (HY : Y.InvariantHermitianForm F.conjugation)
    (HW : W.InvariantHermitianForm (originalGradedLeviPairConjugation r (c₂)))
    (hW : W.IsIrreducible) (hHW : HW.toForm ≠ 0)
    (E : letI := productRationalTensor Y.coaction W.coaction
      letI := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
        (Φ).toBialgHom.toCoalgHom (T).coaction
      Hom ℂ (Bprod) (Y.V ⊗[ℂ] W.V) (T).V)
    (hform : ∀ y w, b.toForm (E (y ⊗ₜ[ℂ] w)) (E (y ⊗ₜ[ℂ] w)) =
      HY.toForm y y * HW.toForm w w)
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (w : Fin σ.dim → ℂ) (hw : OriginalNativeMatrixHighestVector (c₂) σ.action (η) w)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y HY (contentLocalTwistedWeight c a ν))
    (hwit : F.DirectionalWitnessOnModule Y HY (contentLocalTwistedWeight c a ν) ε i j)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε
      (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))) :
    let ν₁ := unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)
    Antitone ν ∧
    (∃ δ' : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
      (D).IsHighestWeight δ' (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) ∧
      (D).IsLowest X.compactAction δ') ∧
    absoluteSites ν = absoluteSites μ ∧ signedContent ν = c ∧
    Antitone ν₁ ∧
    reversalDirectionalStrip ε ν ν₁ ∧
    (∀ s : Fin n, signedContent μ s.castSucc - signedContent μ s.succ ≤
      (μ s.castSucc : ℝ) - μ s.succ + 1) ∧
    IndefiniteOn H.toForm (X.firstNoncompactLevel (D)) := by
  intro ν₁
  have hout := contentLocalReversedRow_outside_abs_level c a d k ha μ
  obtain ⟨_, _, θ₀, θ₁, _, _, ho₀, _, hh₀, hh₁, u, v, hu, hv, hs, _⟩ :=
    originalUnitary_directional_witness_types (n + 1) μ hμ hc (C) a ha F hcompact Y W HY HW hW hHW
      (T).coaction E b.toForm hform σ hσ w hw ν hout ε i j hpos hwit
  let τ₀ := originalContentLocalProductLeviType c a ha θ₀
  let τ₁ := originalContentLocalProductLeviType c a ha θ₁
  have hh₀' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight τ₀ ξ)
    (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl ν)) hh₀
  have hh₁' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight τ₁ ξ)
    (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl
      (unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)))) hh₁
  obtain ⟨hlow, hδ', hsites, hcontents, hν⟩ :=
    original_lemma42_local_reversal_of_occurrence μ hμ hc X δ hX hlowδ hδ h23
      a ha d k hd hk hlocal τ₀ ho₀ hh₀'
  have hp : 0 < signedContent ν (contentLevelIndex c a i) := by
    rw [hcontents, contentLevelIndex_level c a i]
    exact ha
  have hn : signedContent ν (contentNegativeLevelIndex c a j) < 0 := by
    rw [hcontents, contentNegativeLevelIndex_level c a j]
    exact neg_neg_of_pos ha
  have ht := original_lemma42_compact_transfer μ hμ hc X δ hX hlowδ hδ h23 H hH b hb
    ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j) hp hn hrows τ₀ τ₁
    hlow hh₁' ⟨u, hu⟩ ⟨v, hv⟩ hs
  exact ⟨hν, hδ', hsites, hcontents, ht.2⟩

#check original_lemma42_reversed_actual_unitary_transfer
#print axioms original_lemma42_reversed_actual_unitary_transfer

end ClassicalFPP.SectionFour
