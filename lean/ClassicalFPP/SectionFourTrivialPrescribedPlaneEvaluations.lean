import ClassicalFPP.SectionFourTrivialPrescribedPlaneLineStages
import ClassicalFPP.SectionFourTrivialPrescribedWallModules

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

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

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private def PlaneWallEvaluationIntertwines
    {B g T W : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W] {P : GKCoordinates B g} [P.Presentation]
    (V : Representations P) (ev : V.V →ₗ[ℂ] W)
    (j : T → g) (d : T → Module.End ℂ W) : Prop :=
  ∀ u z, ev (V.action (j u) z) = d u (ev z)

private theorem planeWallEvaluation_untransport
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (E : V ≃ₗ[ℂ] W) (A : Module.End ℂ V) (c : ℂ) (w : W) :
    E.symm ((E.conjAlgEquiv ℂ) A w + c • w) = A (E.symm w) + c • E.symm w := by
  simp only [map_add, map_smul, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private theorem normalizedPlaneEvaluation_untransport
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (E : V ≃ₗ[ℂ] W) (ρ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (x t : ℂ) (Y : planeParabolic) (u : W) :
    E.symm (normalizedPlaneInducingAction
      ((E.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp ρ) x t Y u) =
        normalizedPlaneInducingAction ρ x t Y (E.symm u) :=
  planeWallEvaluation_untransport E (ρ (planeBlock Y))
    (t * planeDeterminantCharacter Y + x * planeLine Y + parabolicHalfTrace planeNilradicalAdjoint Y) u

private theorem normalizedOppositePlaneEvaluation_untransport
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (E : V ≃ₗ[ℂ] W) (ρ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (x t : ℂ) (Y : oppositePlaneParabolic) (u : W) :
    E.symm (normalizedOppositePlaneInducingAction
      ((E.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp ρ) x t Y u) =
        normalizedOppositePlaneInducingAction ρ x t Y (E.symm u) :=
  planeWallEvaluation_untransport E (ρ (oppositePlaneBlock Y))
    (t * oppositePlaneDeterminantCharacter Y + x * oppositePlaneLine Y +
      parabolicHalfTrace oppositePlaneNilradicalAdjoint Y) u

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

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
      (S.map (plateauTrivialLineAxis e))).card) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ)

local notation "y" => s.descendingWall i
local notation "idx" side => complementaryFineIndex e d S i side
local notation "a" side => s.descendingFlag (idx side)
local notation "t'" => plateauTrivialLineParameters S t v
local notation:max "V" Z:arg side:arg => prescribedWallRelativeStandardModule e d hd he S s href Z i side t v
local notation:max "D" Z:arg side:arg => prescribedFineCoefficient e d hd he S s href Z (.some (idx side))
local notation:max "ev" Z:arg side:arg => prescribedWallRelativeEvaluation e d hd he S s href Z i side t v

variable (p : Fin R) (q : Fin b) (sumWall : Bool)

local notation "f" => prescribedPlaneLineFrame e p q
local notation "ε" => prescribedPlaneLineSign e p sumWall
local notation "σ" => exchangeSignedAxes ε
local notation:max "planeAxis" k:arg => σ (Sum.inl (f (Sum.inl k)))
local notation "ι" => associatedPlaneWall_fineLeviInclusion f ε e d p sumWall
  (prescribedPlaneLineFrame_plane e p q) (prescribedPlaneLineSign_plane e p q sumWall)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3500 in
/-- The relative Lie actions on the two prescribed plane-line standard
modules have the stated normalized evaluations in one common
inducing coefficient. The same active Lie map is used on both sides. -/
theorem prescribedPlaneLineWall_relativeEvaluations
    (hcross : ∀ u z : Ax, (w (a false) u < w (a false) z ∧ w y u = w y z) ↔
      (prescribedPlaneLineRoot p q sumWall).Crosses (prescribedWallLabel e u) (prescribedWallLabel e z))
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ j, 0 < k j)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk H
    let coeff := Z.action.comp ι
    let x₀ := t' (.inr (.inr q))
    let t₀ := if sumWall then -t' (.inl p) else t' (.inl p)
    ∃ hc : ∀ j l : Fin 3, w y (planeAxis j) = w y (planeAxis l),
      let J₀ := lemma47PlaneLineWallLie f ε y hc
      PlaneWallEvaluationIntertwines (V Z false) (ev Z false)
        (fun Y : planeParabolic ↦ J₀ Y.val) (normalizedPlaneInducingAction coeff x₀ t₀) ∧
      PlaneWallEvaluationIntertwines (V Z true) (ev Z true)
        (fun Y : oppositePlaneParabolic ↦ J₀ Y.val) (normalizedOppositePlaneInducingAction coeff x₀ t₀) ∧
      (let a₀ := coeff.comp planeLie.incl
       letI := LieRingModule.compLieHom Z.V a₀
       letI := LieModule.compLieHom Z.V a₀
       planeUntwistedAction («D» := Z.V) = coeff ∧ PlaneFibreSmallWeights («D» := Z.V) (k p)) := by
  classical
  intro Z coeff x₀ t₀
  have hpart (side : Bool) := prescribedComplementaryFlags_associated e d S s href (.some (idx side))
  have hrev (u z : Ax) (h : w (a false) u < w (a false) z ∧ w y u = w y z) :
      w (a true) z < w (a true) u :=
    ((s.descending_comparison_reversed_iff i u z).2 h).2
  obtain ⟨h₀,h₁,hg₀,hg₁,hc⟩ := prescribedPlaneLineStageGrades e p q sumWall d
    (a false) (a true) y (hpart false) (hpart true) hcross hrev
  obtain ⟨hwall₀,hwall₁⟩ := prescribedPlaneLineStageSupports e p q sumWall
    (a false) (a true) y (fun u z ↦ (hpart false u z).trans (hpart true u z).symm) hcross hrev
  let φ (side : Bool) := prescribedWallCompactRefinement e d S s i side
  let sep (side : Bool) := prescribedWallFinePointsSeparate e d hd he S s href Z i side
  let lt (side : Bool) := prescribedWallGrade_lt e d S s i side
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro Y z
    have h := lemma47AssociatedPlaneWall_parameterEvaluation f ε e d hd he p (.inr q) sumWall false
      (prescribedPlaneLineFrame_plane e p q) (prescribedPlaneLineFrame_line e p q)
      (prescribedPlaneLineSign_plane e p q sumWall) (prescribedPlaneLineSign_line e p q sumWall)
      (hpart false) t' (φ false).val (φ false).property (sep false) (lt false) hc
      A k hk H (D Z false).inducing (D Z false).equiv (D Z false).lie hwall₀ _ _ h₀ hg₀ Y z
    let transport : Z.V ≃ₗ[ℂ] (D Z false).inducing.V := (D Z false).equiv
    let w₀ : (D Z false).inducing.V :=
      prescribedWallNativeEvaluation e d hd he S s href Z i false t v z
    exact (congrArg transport.symm h).trans
      (normalizedPlaneEvaluation_untransport transport coeff x₀ t₀ Y w₀)
  · intro Y z
    have h := lemma47AssociatedPlaneWall_oppositeParameterEvaluation f ε e d hd he p (.inr q) sumWall false
      (prescribedPlaneLineFrame_plane e p q) (prescribedPlaneLineFrame_line e p q)
      (prescribedPlaneLineSign_plane e p q sumWall) (prescribedPlaneLineSign_line e p q sumWall)
      (hpart true) t' (φ true).val (φ true).property (sep true) (lt true) hc
      A k hk H (D Z true).inducing (D Z true).equiv (D Z true).lie hwall₁ _ _ h₁ hg₁ Y z
    let transport : Z.V ≃ₗ[ℂ] (D Z true).inducing.V := (D Z true).equiv
    let w₀ : (D Z true).inducing.V :=
      prescribedWallNativeEvaluation e d hd he S s href Z i true t v z
    exact (congrArg transport.symm h).trans
      (normalizedOppositePlaneEvaluation_untransport transport coeff x₀ t₀ Y w₀)
  · dsimp only
    refine ⟨?_, lemma47AssociatedPlaneWall_smallWeights f ε e d hd he p (.inr q) sumWall false
      (prescribedPlaneLineFrame_plane e p q) (prescribedPlaneLineFrame_line e p q)
      (prescribedPlaneLineSign_plane e p q sumWall) (prescribedPlaneLineSign_line e p q sumWall)
      A k hk H⟩
    apply LieHom.ext
    intro Y
    change Z.action (ι (planeTracelessProjection Y).val) = Z.action (ι Y)
    exact lemma47AssociatedPlaneWall_coefficientAction_traceless f ε e d hd he p (.inr q) sumWall false
      (prescribedPlaneLineFrame_plane e p q) (prescribedPlaneLineFrame_line e p q)
      (prescribedPlaneLineSign_plane e p q sumWall) (prescribedPlaneLineSign_line e p q sumWall)
      A k hk H Y

end ClassicalFPP.SectionFour
