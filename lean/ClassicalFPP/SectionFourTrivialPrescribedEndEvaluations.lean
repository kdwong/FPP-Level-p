import ClassicalFPP.SectionFourTrivialPrescribedEndStages
import ClassicalFPP.SectionFourTrivialEndAssociatedEvaluation
import ClassicalFPP.SectionFourTrivialPrescribedWallModules

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private def EndWallEvaluationIntertwines
    {B g T W : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W] {P : GKCoordinates B g} [P.Presentation]
    (V : Representations P) (ev : V.V →ₗ[ℂ] W)
    (j : T → g) (d : T → Module.End ℂ W) : Prop :=
  ∀ Y z, ev (V.action (j Y) z) = d Y (ev z)

private theorem normalizedEndEvaluation_untransport
    {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (i : I) (E : V ≃ₗ[ℂ] W)
    (ρ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (x : ℂ) (Y : endLineStabilizer i) (u : W) :
    E.symm (endNormalizedInducingAction i
      ((E.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp ρ) x Y u) =
      endNormalizedInducingAction i ρ x Y (E.symm u) := by
  simp only [endNormalizedInducingAction_apply]
  let A := ρ (endResidualLieHom i Y)
  let c := (x + (Fintype.card I : ℂ)) * endLineCharacter i Y
  change E.symm ((E.conjAlgEquiv ℂ) A u + c • u) = A (E.symm u) + c • E.symm u
  simp only [map_add, map_smul, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "i₀" => Fin.last m
local notation "sp" a => LieAlgebra.Symplectic.sp a ℂ

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x E).card

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ) (q : Fin b)

local notation "y" => s.descendingWall i
local notation "idx" side => complementaryFineIndex e d S i side
local notation "a" side => s.descendingFlag (idx side)
local notation "t'" => plateauTrivialLineParameters S t v
local notation:max "V" Z:arg side:arg => prescribedWallRelativeStandardModule e d hd he S s href Z i side t v
local notation:max "D" Z:arg side:arg => prescribedFineCoefficient e d hd he S s href Z (.some (idx side))
local notation:max "ev" Z:arg side:arg => prescribedWallRelativeEvaluation e d hd he S s href Z i side t v
local notation "f" => prescribedEndFrame e q
local notation:max "ε" side:arg => prescribedEndSign e q side
local notation:max "σ" side:arg => (exchangeSignedAxes (ε side))
local notation:max "endAxis" k:arg => endBlockAxes f (Sum.inl k)

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2800 in
/-- In the common original coefficient, the end evaluations at the
two adjacent stages have the same residual action and opposite line
exponents. Both Lie maps are the prescribed signed end embeddings. -/
theorem prescribedEndWall_relativeEvaluations
    (hcross : ∀ u z : Ax, (w (a false) u < w (a false) z ∧ w y u = w y z) ↔
      (ComplementaryRootSignature.end (.inr (.inr q) : J)).Crosses
        (prescribedWallLabel e u) (prescribedWallLabel e z))
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ j, 0 < k j)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk H
    let coeff := Z.action.comp (endWall_residualFactorLie i₀ e d (prescribedEndResidualAxes m))
    ∃ h₀ : ∀ (side : Bool) (j : Fin (m + 1) ⊕ Fin (m + 1)), w y (σ side (endAxis j)) = 0,
      ∀ side : Bool, EndWallEvaluationIntertwines (V Z side) (ev Z side)
        (fun Y : endLineStabilizer i₀ ↦ endWallLeviLie f (ε side) y (h₀ side) ⟨Y.val,Y.property.1⟩)
        (endNormalizedInducingAction i₀ coeff
          (if side then -t' (.inr (.inr q)) else t' (.inr (.inr q)))) := by
  classical
  intro Z coeff
  have hpart (side : Bool) := prescribedComplementaryFlags_associated e d S s href (.some (idx side))
  have hrev (u z : Ax) (h : w (a false) u < w (a false) z ∧ w y u = w y z) :
      w (a true) z < w (a true) u :=
    ((s.descending_comparison_reversed_iff i u z).2 h).2
  obtain ⟨hd₀, hd₁, hg₀, hg₁, hco⟩ := prescribedEndStageGrades e q d (a false) (a true) y
    (hpart false) (hpart true) hcross hrev
  have support := prescribedEndStageSupports e q (a false) (a true) y
    (fun u z ↦ (hpart false u z).trans (hpart true u z).symm) hcross hrev
  have hwall (side : Bool) (u z : Ax) :
      (w (a side) (σ side z) < w (a side) (σ side u) ∧ w y (σ side u) = w y (σ side z)) ↔
        ∃ u₀ z₀, u = endAxis u₀ ∧ z = endAxis z₀ ∧ nativeEndRootSupport i₀ u₀ z₀ := by
    cases side
    · exact support false u z
    · exact support true u z
  refine ⟨hco, ?_⟩
  intro side Y z
  let φ := prescribedWallCompactRefinement e d S s i side
  let sep := prescribedWallFinePointsSeparate e d hd he S s href Z i side
  let lt := prescribedWallGrade_lt e d S s i side
  let c := w (a side) (σ side (endAxis (.inl i₀)))
  have hc : 0 < c := by
    cases side
    · exact hd₀
    · exact hd₁
  have hg (j : Fin (m + 1) ⊕ Fin (m + 1)) :
      w (a side) (σ side (endAxis j)) = if j = .inl i₀ then c else if j = .inr i₀ then -c else 0 := by
    cases side
    · exact hg₀ j
    · exact hg₁ j
  have h := endWall_associated_parameterEvaluation f (ε side) i₀ e d hd he (prescribedEndResidualAxes m)
    q side (prescribedEndFrame_residual e q) (prescribedEndFrame_line e q)
    (prescribedEndSign_residual e q side) (prescribedEndSign_line e q side)
    (hpart side) t' φ.val φ.property sep lt (hco side) c hc hg A k hk H
    (D Z side).inducing (D Z side).equiv (D Z side).lie (hwall side) Y z
  let transport : Z.V ≃ₗ[ℂ] (D Z side).inducing.V := (D Z side).equiv
  let native : (D Z side).inducing.V :=
    prescribedWallNativeEvaluation e d hd he S s href Z i side t v z
  let lineParameter := if side then -t' (.inr (.inr q)) else t' (.inr (.inr q))
  exact (congrArg transport.symm h).trans
    (normalizedEndEvaluation_untransport i₀ transport coeff lineParameter Y native)



end ClassicalFPP.SectionFour
