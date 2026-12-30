import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialPrescribedTwoLineCoordinates
import ClassicalFPP.SectionFourTrivialPrescribedWallCases
import ClassicalFPP.SectionFourTrivialTwoLineAssociatedEvaluation
import ClassicalFPP.SectionFourTrivialTwoLineAtomicTransition
import ClassicalFPP.SectionFourTrivialPrescribedWallInjectivity
import ClassicalFPP.SectionFourLemma47ProductConstituents

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false

open CategoryTheory Matrix Representation LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option maxRecDepth 2600
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage
  prescribedComplementaryStandardModule prescribedComplementaryNativeEvaluation

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation prescribedWallRestrictionMap



open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "C" => compactSymplecticCoordinateAlgebra r
local notation "B" x => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "L" x => lemma47SplitLeviPair x
local notation "P" => originalSymplecticCartanPair r
local notation "W" x => originalNativeCompactWeight r (fun i ↦ ((x i : ℤ) : ℂ))
local notation "κ" => complexPointHom C

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x E).card

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (n + 1) ⊕ Fin (n + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ)

local notation "a" => s.descendingFlag i.castSucc
local notation "y" => s.descendingWall i
local notation "t'" => plateauTrivialLineParameters S t v
local notation "D" Z => prescribedFineCoefficient e d hd he S s href Z (.some i.castSucc)
local notation:max "V" Z:arg side:arg => prescribedWallRelativeStandardModule e d hd he S s href Z i side t v
local notation:max "ε" Z:arg side:arg => prescribedWallRelativeEvaluation e d hd he S s href Z i side t v
local notation:max "Rmap" Z:arg side:arg => prescribedWallRestrictionMap e d hd he S s href Z i side t v
local notation:max "X" Z:arg side:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v
  (.some (complementaryFineIndex e d S i side))

/-- The lowest rotation normalization of a two-line exchange in
the original inducing coefficient. -/
def PrescribedTwoLineLowestNormalization
    (Z : Representations (L x)) (T : V Z false ⟶ V Z true)
    (p : Fin b) (q : Fin j ⊕ Fin b) (opposite : Bool) : Prop :=
  ∀ {K : Type} [Fintype K] [DecidableEq K] (f₂ : Fin 2 ⊕ K ≃ Fin r) (sgn : Fin r → Bool),
    f₂ (.inl 0) = prescribedLineAxis e (.inr p) →
    f₂ (.inl 1) = prescribedLineAxis e q →
    sgn (f₂ (.inl 0)) = false → sgn (f₂ (.inl 1)) = opposite →
    ∀ hco : w y (exchangeSignedAxes sgn (.inl (f₂ (.inl 0)))) =
      w y (exchangeSignedAxes sgn (.inl (f₂ (.inl 1)))),
    ∀ u, (V Z false).action (lemma47TwoLineWallLie f₂ sgn y hco planeH) u =
      (prescribedTwoLineParity q : ℂ) • u →
    ε Z true (Representations.linearMap T u) = ε Z false u

/-- At the prescribed exchange of two line blocks, algebraic compact
branching and the rank-one recurrence give injectivity on the full
ambient multiplicity. The relative operator is specified by
Knapp--Stein restriction and its lowest rotation normalization. -/
theorem prescribedTwoLineWall_adjacent_injective
    (p : Fin b) (q : Fin j ⊕ Fin b) (hpq : (.inr p : Fin j ⊕ Fin b) ≠ q)
    (opposite : Bool)
    (hcross : ∀ u z : Ax, (w a u < w a z ∧ w y u = w y z) ↔
      (if opposite then ComplementaryRootSignature.sumFixed (.inr (.inr p) : J) (.inr q)
        else .difference (.inr (.inr p)) (.inr q)).Crosses
        (prescribedWallLabel e u) (prescribedWallLabel e z))
    (hz : 1 < (if opposite then t' (.inr (.inr p)) + t' (.inr q)
      else t' (.inr (.inr p)) - t' (.inr q)).re)
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ l, 0 < k l)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (u₀ : H.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction M u₀ = ((A : ℂ) * M.trace) • u₀)
    (hlower : ∀ M : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower M)) u₀ = 0)
    (δ τ : CompactType C) (μ ν : Fin r → ℤ)
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin r)
    (hμ : ∀ j, μ j = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm j))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ j, ν j ≤ (A : ℤ) + 1)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ (W μ))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ (W ν))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare r))) :
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : X Z false ⟶ X Z true) (T : V Z false ⟶ V Z true),
      (∀ u, Rmap Z true (Representations.linearMap F u) = Representations.linearMap T (Rmap Z false u)) →
      PrescribedTwoLineLowestNormalization e d hd he S s href i t v Z T p q opposite →
      Function.Injective (Representations.compactMultiplicityMap κ ((pointRepresentation τ.action).comp κ) F) := by
  intro Z F T hKS hnorm
  have hpq' : (.inr (.inr p) : J) ≠ .inr q := fun h ↦ hpq (Sum.inr.inj h)
  let label := ComplementaryRootSignature.exchangeBlockMap (.inr (.inr p) : J) (.inr q) hpq'
  let active := some (⟨(.inr (.inr p) : J),hpq'⟩ : {j : J // j ≠ .inr q})
  have hlabel : ∀ u z : Fin r, |y u| = |y z| →
      (label ∘ lemma47ProductBlockLabel (n := n) e) u =
        (label ∘ lemma47ProductBlockLabel (n := n) e) z := by
    apply prescribedWall_abs_eq_blockMap e d S hd he s href i label _ hcross
    intro u z h
    cases opposite
    · exact ComplementaryRootSignature.exchangeBlockMap_eq_of_difference_crosses hpq' h
    · exact ComplementaryRootSignature.exchangeBlockMap_eq_of_sumFixed_crosses hpq' h
  apply prescribedWall_adjacent_injective e d hd he S s href Z i t v label hlabel τ F T hKS
  intro ι F₀ E₀ hF₀ hE₀ f D₀ hD₀ g hg hEv het
  obtain ⟨K, hK, hKeq, f₂, sgn, hf₂₀, hf₂₁, hlt, hc, hg₀, hg₁, hwall⟩ :=
    exists_prescribedTwoLineWallCoordinates e d (.inr p) q hpq opposite a y hcross
  letI := hK
  letI := hKeq
  let u : Fin 2 → Ax := fun j ↦ exchangeSignedAxes sgn (.inl (f₂ (.inl j)))
  have hGrade (l : Fin 2) (line : Fin j ⊕ Fin b) (hline : f₂ (.inl l) = prescribedLineAxis e line) :
      w x (u l) = if sgn (f₂ (.inl l)) then -d (.inr line) else d (.inr line) := by
    change w x (if sgn (f₂ (.inl l)) then .inr (f₂ (.inl l)) else .inl (f₂ (.inl l))) = _
    by_cases hs : sgn (f₂ (.inl l)) = true
    · simp only [if_pos hs]
      rw [hline]
      exact congrArg Neg.neg (prescribedLineAxis_grade e d line)
    · simp only [if_neg hs]
      rw [hline]
      exact prescribedLineAxis_grade e d line
  have hs₀ : sgn (f₂ (.inl 0)) = false := by
    have h := (hGrade 0 (.inr p) hf₂₀).symm.trans hg₀
    cases h₀ : sgn (f₂ (.inl 0))
    · rfl
    · simp [h₀] at h
      linarith [hd (.inr (.inr p))]
  have hs₁ : sgn (f₂ (.inl 1)) = opposite := by
    have h := (hGrade 1 q hf₂₁).symm.trans hg₁
    cases h₁ : sgn (f₂ (.inl 1)) <;> cases opposite <;>
      simp [h₁] at h ⊢ <;>
      linarith [hd (.inr q)]
  have hsize : Fintype.card {l : Fin r // (label ∘ lemma47ProductBlockLabel (n := n) e) l = active} = 2 := by
    change Fintype.card {l : Fin r // (lemma47ProductBlockLabel e l).bind
      (splitExchangeWallLabels (.inr (.inr p) : J) (.inr q) hpq') = some ⟨.inr (.inr p),hpq'⟩} = 2
    rw [lemma47_wall_exchange_card e (.inr (.inr p)) (.inr q) hpq']
    cases q <;> simp [lemma47SplitBlockAxes]
  obtain ⟨o, ξ, u₁, ε₁, hu₁, hξ, hup, _, hord, hrow, _⟩ :=
    lemma47_wall_row_of_contributing_atom e d hd he label active
      (prescribedTwoLineWall_off_active p q hpq') 2 hsize A hA k hk
      (2 * (A : ℤ) - 2 + prescribedTwoLineParity q)
      (prescribedTwoLineWall_original_trace e p q hpq' A k)
      H hH u₀ hu₀ hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc D₀ hD₀
      g (by
        obtain ⟨u,hu,hn⟩ := het
        exact ⟨u,hu,fun hz ↦ hn ((hEv u).trans hz)⟩) hg
  let b : Fin 2 → Fin j ⊕ Fin b := ![.inr p,q]
  let c : Fin 2 → ℤ := ![1,if opposite then -1 else 1]
  let z : ℂ := if opposite then t' (.inr (.inr p)) + t' (.inr q)
    else t' (.inr (.inr p)) - t' (.inr q)
  have hz' : (c 0 : ℂ) * t' (.inr (b 0)) - (c 1 : ℂ) * t' (.inr (b 1)) = z := by
    cases opposite <;> simp [b,c,z] <;> ring
  let φ := prescribedWallCompactRefinement e d S s i false
  let hp := prescribedComplementaryFlags_associated e d S s href (.some i.castSucc)
  have hpar (Y : planeLie) (hY : Y.val 1 0 = 0) :
      (ε Z false).comp (((V Z false).action.comp (lemma47TwoLineWallLie f₂ sgn y hc)) Y) =
        ((z + 1) * Y.val 0 0) • ε Z false := by
    let ev₀ := prescribedWallNativeEvaluation e d hd he S s href Z i false t v
    let transport := (D Z).equiv.symm.toLinearMap
    let action := ((V Z false).action.comp (lemma47TwoLineWallLie f₂ sgn y hc)) Y
    let scalar (parameter : ℂ) := (parameter + 1) * Y.val 0 0
    let x₀ : ℂ := (c 0 : ℂ) * t' (.inr (b 0)) - (c 1 : ℂ) * t' (.inr (b 1))
    have hNative : ev₀.comp action = scalar x₀ • ev₀ :=
      lemma47AssociatedTwoLineWall_prescribedEvaluation f₂ sgn e d hd he hp φ.val φ.property
        (prescribedWallFinePointsSeparate e d hd he S s href Z i false)
        (prescribedWallGrade_lt e d S s i false) hc hwall hlt b c
        (by intro j; fin_cases j <;> cases opposite <;> simp [c])
        (by intro j; fin_cases j <;> cases opposite <;> simp [b,c,hg₀,hg₁])
        A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H) t' (D Z).inducing (D Z).equiv (D Z).lie Y hY
    change (transport.comp ev₀).comp action = scalar z • transport.comp ev₀
    calc
      _ = transport.comp (ev₀.comp action) := LinearMap.comp_assoc action ev₀ transport
      _ = transport.comp (scalar x₀ • ev₀) := congrArg (fun f ↦ transport.comp f) hNative
      _ = scalar x₀ • transport.comp ev₀ := LinearMap.comp_smul transport _ ev₀
      _ = _ := congrArg (fun parameter ↦ scalar parameter • transport.comp ev₀) hz'
  have horder :
      (f₂ (.inl 0) = (o 0).val ∧ f₂ (.inl 1) = (o 1).val) ∨
      (f₂ (.inl 0) = (o 1).val ∧ f₂ (.inl 1) = (o 0).val) := by
    rcases prescribedTwoLineWall_order_cases e p q hpq' o with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact .inl ⟨hf₂₀.trans h₀.symm, hf₂₁.trans h₁.symm⟩
    · exact .inr ⟨hf₂₀.trans h₁.symm, hf₂₁.trans h₀.symm⟩
  have hspan := original_integral_weights_span (n := n) τ ν hτ
  have hnormalized := hnorm f₂ sgn hf₂₀ hf₂₁ hs₀ hs₁ hc
  have hframe := lemma47CompactIsotropicFrame_supported e label
  exact twoLineWall_nonzero_of_ordered_row («r» := n) y τ
    (label ∘ lemma47ProductBlockLabel (n := n) e)
    active (lemma47WallOrder e) (fun _ _ _ h ↦ lemma47WallOrder_injective e h) D₀ hD₀
    o hord ξ u₁ hu₁ hξ hup hspan f₂ sgn horder hc
    A ε₁ (prescribedTwoLineParity q) (prescribedTwoLineParity_zero_or_one q) hrow
    (V Z false) (V Z true) (ε Z false) (ε Z true) F₀
    (lemma47CompactIsotropicFrame e) hframe.1 hframe.2 E₀ hE₀ f T z hz hpar hnormalized het

/-- Reduction by the actual signed crossing of each wall. The two-line
case follows from its lowest rotation normalization. The other two
cases have the respective symplectic and plane thresholds. -/
theorem prescribedWall_adjacent_injective_of_end_and_plane
    (r₀ : ComplementaryRootSignature J)
    (hr₀ : r₀.Valid (prescribedWallMovingBlocks (R := R) (j := j) S))
    (hcross : ∀ u z : Ax, (w a u < w a z ∧ w y u = w y z) ↔
      r₀.Crosses (prescribedWallLabel e u) (prescribedWallLabel e z))
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ l, 0 < k l)
    (hz : r₀.activeThreshold m k < (r₀.activeParameter t').re)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (u₀ : H.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction M u₀ = ((A : ℂ) * M.trace) • u₀)
    (hlower : ∀ M : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower M)) u₀ = 0)
    (δ τ : CompactType C) (μ ν : Fin r → ℤ)
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin r)
    (hμ : ∀ j, μ j = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm j))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ j, ν j ≤ (A : ℤ) + 1)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ (W μ))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ (W ν))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare r))) :
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : X Z false ⟶ X Z true) (T : V Z false ⟶ V Z true),
      (∀ u, Rmap Z true (Representations.linearMap F u) = Representations.linearMap T (Rmap Z false u)) →
      let InjectiveOnType := Function.Injective (Representations.compactMultiplicityMap κ
        ((pointRepresentation τ.action).comp κ) F)
      (∀ p ∈ S, r₀ = .end (.inr (.inr p)) → (m : ℝ) + 1 < (t' (.inr (.inr p))).re → InjectiveOnType) →
      (∀ p ∈ S, ∀ (q : Fin R) (s : Bool), r₀ = prescribedPlaneLineRoot q p s →
        ((k q : ℝ) + 1) / 2 < ((prescribedPlaneLineRoot q p s).activeParameter t').re → InjectiveOnType) →
      (∀ p ∈ S, ∀ (q : Fin j ⊕ Fin b) (sgn : Bool),
        (.inr p : Fin j ⊕ Fin b) ≠ q →
        (∀ u z, r₀.Crosses u z ↔
          (if sgn then ComplementaryRootSignature.sumFixed (.inr (.inr p) : J) (.inr q)
            else .difference (.inr (.inr p)) (.inr q)).Crosses u z) →
        PrescribedTwoLineLowestNormalization e d hd he S s href i t v Z T p q sgn) →
      InjectiveOnType := by
  intro Z F T hKS InjectiveOnType hend hplane hnorm
  rcases prescribedWall_cases S m k t' r₀ hr₀ with
    ⟨p,hp,heq⟩ | ⟨p,hp,q,sgn,heq⟩ | ⟨p,hp,q,sgn,hne,hcases,hthr,hparam⟩
  · exact hend p hp heq (by simpa [heq, ComplementaryRootSignature.activeThreshold,
      ComplementaryRootSignature.activeParameter] using hz)
  · apply hplane p hp q sgn heq
    cases sgn <;> simpa [heq, prescribedPlaneLineRoot, ComplementaryRootSignature.activeThreshold] using hz
  · rw [hthr, hparam] at hz
    exact prescribedTwoLineWall_adjacent_injective e d hd he S s href i t v p q hne sgn
      (fun u z ↦ (hcross u z).trans (hcases _ _)) hz
      A hA k hk H hH u₀ hu₀ hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc
      F T hKS (hnorm p hp q sgn hne hcases)

end ClassicalFPP.SectionFour
