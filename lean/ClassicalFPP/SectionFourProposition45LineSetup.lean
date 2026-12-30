import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SplitKnappSteinLongImage
import ClassicalFPP.SplitSignRestriction
import ClassicalFPP.SplitMinimalStages
import ClassicalFPP.SectionFourProposition45WallDegree
import ClassicalFPP.SectionFourProposition45OppositeRay
import ClassicalFPP.SectionFourZeroPrincipalHaarPairing
import ClassicalFPP.SectionFourZeroSignMinimalStages
import ClassicalFPP.SectionFourCentralDualOrdinary

/-! Compact multiplicities and invariant forms for the line deformation. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

section Lines

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {m j b : ℕ}
local notation "r" => m + 1
local notation "P₀" => originalSymplecticCartanPair r
local notation "N" => originalZeroFinePrincipalData r
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types true in
/-- Compact transport of the actual line-only ray, with the moving
differential evaluated on the prescribed finite sign coefficient. -/
theorem zeroSignOrdinaryRay_exists_affine
    (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ) :
    let compactPair := (P₀).pairCoordinates
    let compactCoordinates := compactSymplecticCoordinateAlgebra r
    let Z := centralSubsetSignModule S.val
    let z := zeroMovingLineDirection (zeroSignRayLines ν h)
    let χ (t : ℂ) : PairCharacter (N).induction.parabolicData.parabolicPair := (N).split.character (ν + t • z)
    let X (t : ℂ) : Representations.{0} (P₀).pairCoordinates := ((N).induction.parameterFunctor (χ t) (P₀).preservesBracket).obj Z
    let ev (t : ℂ) : (X t).V →ₗ[ℂ] Z.V := (N).induction.parameterEvaluation (P₀).preservesBracket (χ t) Z
    ∃ E : ∀ t, (X 0).V ≃ₗ[ℂ] (X t).V,
      (∀ t, (E t).toLinearMap.rTensor (ℂ ⊗[ℝ] compactCoordinates) ∘ₗ (X 0).coact =
        (X t).coact ∘ₗ (E t).toLinearMap) ∧
      (∀ (t : ℂ) (x : (X 0).V), ev t (E t x) = ev 0 x) ∧
      let π := (N).induction.parameterTransportedAction (P₀).preservesBracket Z χ E
      (∀ t Y x, π t Y x = π 0 Y x + t • (π 1 Y x - π 0 Y x)) ∧
      ∀ t Y x, ev 0 (π t Y x - π 0 Y x) =
        (t * zeroMovingLineEvaluation (zeroSignRayLines ν h) Y) • ev 0 x := by
  intro compactPair compactCoordinates Z z χ X ev
  let I := (N).induction
  let B := ℂ ⊗[ℝ] compactCoordinates
  let ε := complexPointHom compactCoordinates
  have hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv) :=
    fun a b hab ↦ compactOriginalRealPoints_separating r a b (fun k ↦ hab (WithConv.toConv k))
  have hspan : I.parabolicData.parabolic.toSubmodule ⊔ compactPair.inclusion.range.toSubmodule = ⊤ := by
    change (zeroSplitParabolic r).toSubmodule ⊔ (P₀).inclusion.range.toSubmodule = ⊤
    rw [(P₀).range_eq_fixed]
    exact zeroSplitParabolic_tangent_sum
  have hinter (Y : I.parabolicData.parabolic) (hY : Y.val ∈ (P₀).k) :
      Y ∈ I.parabolicData.parabolicPair.inclusion.range := by
    have hz : Y.val = 0 := Submodule.disjoint_def.mp zeroSplitParabolic_tangent_disjoint
      Y.val Y.property hY
    exact ⟨0, (map_zero _).trans (Subtype.ext hz).symm⟩
  have hF (t : ℂ) (U : Type) [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ B U) :
      Function.Bijective (I.parameterEvaluationCompactHom (P₀).preservesBracket (χ t) Z c) :=
    (P₀).ordinaryParameterEvaluation_bijective (zeroSignCartanPair r) I
      (compactCoordinateAlgebraicPointsSeparate r) zeroSplitParabolic_tangent_sum hinter (χ t) Z c
  let ζ := zeroMovingLineEvaluation (zeroSignRayLines ν h)
  have hζ (Y : AlgebraicGroupLieAlgebra ℂ B) : ζ (compactPair.inclusion Y) = 0 := by
    have hY : (P₀).inclusion Y ∈ (P₀).k := by
      rw [← show (P₀).inclusion.range = (P₀).k from (P₀).range_eq_fixed]
      exact ⟨Y, rfl⟩
    exact zeroMovingLineEvaluation_compact_zero (zeroSignRayLines ν h) ⟨_, hY⟩
  have hχ (t : ℂ) (Y : I.parabolicData.parabolic) :
      (χ t).differential Y - (χ 0).differential Y = t * ζ Y.val := by
    let Y₀ : zeroSplitParabolic r := Y
    let d (weight : Module.Dual ℂ (Fin r → ℂ)) : ℂ :=
      (zeroSplitParameterCharacter r weight).differential Y₀
    have atZero : d (ν + (0 : ℂ) • z) = d ν :=
      congrArg d (by simp only [zero_smul, add_zero])
    have atParameter : d (ν + t • z) = d ν + t * ζ Y.val :=
      zeroMovingLineEvaluation_differential ν (zeroSignRayLines ν h) t Y₀
    calc
      _ = d (ν + t • z) - d ν :=
        congrArg (fun value : ℂ ↦ d (ν + t • z) - value) atZero
      _ = (d ν + t * ζ Y.val) - d ν :=
        congrArg (fun value : ℂ ↦ value - d ν) atParameter
      _ = _ := add_sub_cancel_left _ _
  have hBracket : EnvelopingCoaction.PreservesBracket compactPair.adjoint :=
    (P₀).preservesBracket
  have hCompact : ∀ t : ℂ, (χ t).value.val = 1 := fun _ ↦ rfl
  run_tac Lean.Elab.Tactic.withMainContext do
    let arguments ← #[`I, `hBracket, `Z, `hspan, `ε, `hε, `χ, `hCompact, `hF, `ζ, `hζ, `hχ].mapM
      fun name ↦ return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
    let proof ← Lean.Meta.mkAppM
      ``OrdinaryInduction.NormalizedData.exists_parameterCompactAffineFamily arguments
    Lean.Elab.Tactic.closeMainGoal `exact proof
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The line-only detecting tensor survives compact transport to the
initial ordinary module. Its evaluation is the difference of the two
evaluated actions on the matched lowest compact maps. -/
theorem zeroSignOrdinaryRay_exists_detectingTensor
    (hlen : r = j + b) (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ))))
    (hmoving : ∃ i ∈ zeroSignRayLines ν h, i ∈ S.val) :
    let compactCoordinates := compactSymplecticCoordinateAlgebra r
    let complexCompactCoordinates := ℂ ⊗[ℝ] compactCoordinates
    let ε := complexPointHom compactCoordinates
    let Z := centralSubsetSignModule S.val
    let z := zeroMovingLineDirection (zeroSignRayLines ν h)
    let χ (t : ℂ) : PairCharacter (N).induction.parabolicData.parabolicPair := (N).split.character (ν + t • z)
    let X (t : ℂ) : Representations.{0} (P₀).pairCoordinates := ((N).induction.parameterFunctor (χ t) (P₀).preservesBracket).obj Z
    let ev (t : ℂ) : (X t).V →ₗ[ℂ] Z.V := (N).induction.parameterEvaluation (P₀).preservesBracket (χ t) Z
    ∀ E : ∀ t, (X 0).V ≃ₗ[ℂ] (X t).V,
    ∀ hE : ∀ t, (E t).toLinearMap.rTensor complexCompactCoordinates ∘ₗ (X 0).coact =
        (X t).coact ∘ₗ (E t).toLinearMap,
    (∀ (t : ℂ) (x : (X 0).V), ev t (E t x) = ev 0 x) →
    let π := (N).induction.parameterTransportedAction (P₀).preservesBracket Z χ E
    let Δ := (π 1).toLinearMap - (π 0).toLinearMap
    let ρ := signPointRestriction ε (X 0).coaction
    let α := signPointRestriction ε (P₀).adjoint
    let μ := signPointRestriction ε δ.action
    let θ := signPointRestriction ε τ.action
    let noncompact : Submodule ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
      (originalNativeCompactWeightData r).noncompact.toSubmodule
    ∃ (j₀ : μ.IntertwiningMap ρ) (T : (α.tprod μ).IntertwiningMap ρ),
      (∀ Y u, T (Y ⊗ₜ[ℂ] u) = Δ Y (j₀ u)) ∧
      ∃ x : isotypic θ (α.tprod μ),
        x.val ∈ LinearMap.range (noncompact.subtype.rTensor (Fin δ.dim → ℂ)) ∧
          ev 0 (T x.val) ≠ 0 := by
  obtain ⟨i, hi, hiS⟩ := hmoving
  intro compactCoordinates complexCompactCoordinates ε Z z χ X ev E hE he π Δ ρ α μ θ noncompact
  let movingLines := zeroSignRayLines ν h
  run_tac Lean.Elab.Tactic.withMainContext do
    let arguments ← #[`m, `j, `b, `δ, `τ, `hlen, `hδ, `hτ, `S, `movingLines, `i, `hi, `hiS].mapM
      fun name ↦ return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
    let theoremTerm ← Lean.Meta.mkConstWithFreshMVarLevels
      ``zeroSignPrincipal_matched_evaluated_action_detects
    let (_, goal) ← (← Lean.Elab.Tactic.getMainGoal).note `witnesses
      (Lean.mkAppN theoremTerm arguments)
    Lean.Elab.Tactic.replaceMainGoal [goal]
  obtain ⟨d, ⟨F, hF⟩, f, _, hf, hdet⟩ := witnesses
  let I := (N).induction
  let _ := δ.action
  let b (t : ℂ) : let _ := (X t).coaction; TauCeti.Comodule.Hom ℂ complexCompactCoordinates (Fin δ.dim → ℂ) (X t).V :=
    f (ν + t • z)
  have hspan : I.parabolicData.parabolic.toSubmodule ⊔ (P₀).pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (zeroSplitParabolic r).toSubmodule ⊔ (P₀).inclusion.range.toSubmodule = ⊤
    rw [(P₀).range_eq_fixed]
    exact zeroSplitParabolic_tangent_sum
  have hBracket : EnvelopingCoaction.PreservesBracket (P₀).adjoint :=
    (P₀).preservesBracket
  let lowestCoaction := δ.action
  have hMatch (t : ℂ) (u : Fin δ.dim → ℂ) : E t (b 0 u) = b t u := by
    let zeroParameter : ℂ := 0
    let νzero := ν + (0 : ℂ) • z
    let νt := ν + t • z
    run_tac Lean.Elab.Tactic.withMainContext do
      let localTerm (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      let bzero ← Lean.Meta.mkAppM' (← localTerm `b) #[← localTerm `zeroParameter]
      let bt ← Lean.Meta.mkAppM' (← localTerm `b) #[← localTerm `t]
      let matching ← Lean.Meta.mkAppM' (← localTerm `hf) #[← localTerm `νt, ← localTerm `νzero]
      let comparison ← Lean.Meta.mkAppM
        ``OrdinaryInduction.NormalizedData.parameterTransportedAction_matches_compactMap
        #[← localTerm `I]
      let comparison := Lean.mkAppN comparison
        (← #[`hBracket, `Z, `hspan, `χ, `E, `hE, `he].mapM localTerm)
      let comparison ← Lean.Meta.mkAppM' comparison #[← localTerm `lowestCoaction]
      let proof := Lean.mkAppN comparison #[← localTerm `t, bzero, bt, matching, ← localTerm `u]
      Lean.Elab.Tactic.closeMainGoal `exact proof
  let initialCoaction := (X 0).coaction
  let j₀ : μ.IntertwiningMap ρ := by
    let initialParameter : ℂ := 0
    run_tac Lean.Elab.Tactic.withMainContext do
      let localTerm (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      let bzero ← Lean.Meta.mkAppM' (← localTerm `b) #[← localTerm `initialParameter]
      let arguments ← #[`ε, `lowestCoaction, `initialCoaction].mapM localTerm
      let value ← Lean.Meta.mkAppM ``signPointComoduleMorphism arguments
      Lean.Elab.Tactic.closeMainGoal `exact (Lean.mkApp value bzero)
  run_tac Lean.Elab.Tactic.withMainContext do
    let localTerm (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
    let covariance ← Lean.Meta.mkAppM
      ``OrdinaryInduction.NormalizedData.parameterMovingAction_covariant
      (← #[`I, `hBracket, `Z, `ε].mapM localTerm)
    let proof := Lean.mkAppN covariance (← #[`χ, `E, `hE].mapM localTerm)
    let (_, goal) ← (← Lean.Elab.Tactic.getMainGoal).note `hCov proof
    Lean.Elab.Tactic.replaceMainGoal [goal]
  run_tac Lean.Elab.Tactic.withMainContext do
    let localTerm (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
    let arguments ← #[`ρ, `μ, `j₀, `α].mapM localTerm
    let value ← Lean.Meta.mkAppM ``SectionThree.algebraicCompactDirectionTensorMap arguments
    let value := Lean.mkAppN value (← #[`Δ, `hCov].mapM localTerm)
    let goal ← (← Lean.Elab.Tactic.getMainGoal).define `T (← Lean.Meta.inferType value) value
    let (_, goal) ← goal.intro1P
    Lean.Elab.Tactic.replaceMainGoal [goal]
  let _ : Module.Free ℂ complexCompactCoordinates := Module.Free.of_divisionRing ..
  let _ : Module.Flat ℂ complexCompactCoordinates := Module.Flat.of_free
  let _ := d
  let _ := (P₀).adjoint
  let _ := (originalNativeCompactWeightData r).noncompact.instComodule
  let l := (originalNativeCompactWeightData r).noncompact.subtype.comp F
  let adjointCoaction := (P₀).adjoint
  let L : (signPointRestriction ε d).IntertwiningMap α := by
    run_tac Lean.Elab.Tactic.withMainContext do
      let localTerm (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      let arguments ← #[`ε, `d, `adjointCoaction].mapM localTerm
      let value ← Lean.Meta.mkAppM ``signPointComoduleMorphism arguments
      Lean.Elab.Tactic.closeMainGoal `exact (Lean.mkApp value (← localTerm `l))
  have hl (B : symmetricMatrices (Fin r)) : L B =
      (originalNativeSymplecticMatrixCoordinates r).lie.symm (symplecticLower B) := by
    change ((F.toLinearMap B).val : _) = _
    rw [hF]
    rfl
  obtain ⟨x, hx⟩ := hdet ν 1 one_ne_zero
  have hxᵣ : x.val ∈ isotypic θ ((signPointRestriction ε d).tprod μ) := by
    rw [originalRealCompact_tensor_isotypic_eq r d δ.action τ.action]
    exact x.property
  let y : isotypic θ (α.tprod μ) :=
    ⟨L.rTensor μ x, intertwiner_mem_isotypic θ (L.rTensor μ) hxᵣ⟩
  have heval (t : ℂ) (B : symmetricMatrices (Fin r)) (u : Fin δ.dim → ℂ) :
      ev 0 (π t (L B) (j₀ u)) = ev t ((X t).action (L B) (b t u)) := by
    change ev 0 ((E t).symm ((X t).action (L B) (E t (b 0 u)))) = _
    rw [hMatch, ← he t ((E t).symm ((X t).action (L B) (b t u))), LinearEquiv.apply_symm_apply]
  have heq : (ev 0).comp (T.toLinearMap.comp (L.rTensor μ).toLinearMap) =
      zeroSignEvaluatedLowerAction δ.action S (ν + (1 : ℂ) • z) (b 1) -
        zeroSignEvaluatedLowerAction δ.action S (ν + (0 : ℂ) • z) (b 0) := by
    apply TensorProduct.ext'
    intro B u
    change ev 0 (π 1 (L B) (j₀ u) - π 0 (L B) (j₀ u)) = _
    refine (map_sub (ev 0) _ _).trans ?_
    refine (congrArg₂ Sub.sub (heval 1 B u) (heval 0 B u)).trans ?_
    simp only [LinearMap.sub_apply, zeroSignEvaluatedLowerAction_tmul]
    exact congrArg₂ Sub.sub
      (congrArg (fun H ↦ ev 1 ((X 1).action H (b 1 u))) (hl B))
      (congrArg (fun H ↦ ev 0 ((X 0).action H (b 0 u))) (hl B))
  have hval := LinearMap.congr_fun heq x.val
  have hyRange : y.val ∈ LinearMap.range (noncompact.subtype.rTensor (Fin δ.dim → ℂ)) :=
    movingSign_noncompactTensor_mem_range δ F.toLinearMap x.val
  refine ⟨j₀, T, ?_, y, hyRange, ?_⟩
  · intro Y u
    run_tac Lean.Elab.Tactic.withMainContext do
      let some (_, lhs, _) := (← Lean.Elab.Tactic.getMainTarget).eq?
        | throwError "Expected an equality"
      Lean.Elab.Tactic.closeMainGoal `rfl (← Lean.Meta.mkEqRefl lhs)
  · change ev 0 (T (L.rTensor μ x)) ≠ 0
    rw [show ev 0 (T (L.rTensor μ x)) = _ from hval]
    let evaluatedAction (ξ : Module.Dual ℂ (Fin r → ℂ)) :=
      zeroSignEvaluatedLowerAction δ.action S ξ (f ξ)
    change (evaluatedAction (ν + (1 : ℂ) • z) - evaluatedAction (ν + (0 : ℂ) • z)) x.val ≠ 0
    rw [show evaluatedAction (ν + (0 : ℂ) • z) = evaluatedAction ν from
      congrArg evaluatedAction (by simp only [zero_smul, add_zero])]
    run_tac Lean.Elab.Tactic.withMainContext do
      let witness := (← Lean.Meta.getLocalDeclFromUserName `hx).toExpr
      Lean.Elab.Tactic.closeMainGoal `exact witness

private abbrev ZeroSignRegularFlag (rank : ℕ) :=
  {a : Fin rank → ℝ // Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) a)}


/-- The normalized rank-one restriction in Knapp--Stein II, Proposition
7.5 and Section 8, on the actual minimal split flag inductions. The
stages identifications are specified by composite inducing evaluation.
The normalization is on the least absolute circle degree of the
prescribed sign character. -/
private def zeroSignKnappSteinRankOneRestriction {V : Type}
    (S : Finset (Fin r)) (rayParameter : V → Module.Dual ℂ (Fin r → ℂ))
    (F : AlgebraicKnappSteinFamily (fun v (a : ZeroSignRegularFlag r) ↦
      zeroSignFlagPrincipal a.val a.property (centralSubsetSignModule S) (rayParameter v))) : Prop :=
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
  let Z := centralSubsetSignModule S
  let I (v : V) (a : ZeroSignRegularFlag r) := zeroSignFlagPrincipal a.val a.property Z (rayParameter v)
  let ev (v : V) (a : ZeroSignRegularFlag r) :=
    (zeroSignFlagNormalizedData a.val).parameterEvaluation (P₀).preservesBracket
      (zeroSignFlagParameter a.val a.property (rayParameter v)) Z
  ∀ (v : V) (a b a' b' : ZeroSignRegularFlag r) (c : Fin r → ℝ)
    (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra r)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction r)
    (p q : Fin r ⊕ Fin r) (hpq : w a'.val p < w a'.val q) (hc : w c p = w c q)
    (hReg : F.regular v a b),
    (∀ u z, w a.val u < w a.val z ↔ w a'.val u < w a'.val z) →
    (∀ u z, w b.val u < w b.val z ↔ w b'.val u < w b'.val z) →
    (∀ u z, w c u < w c z → w a'.val u < w a'.val z ∧ w b'.val u < w b'.val z) →
    w b'.val q < w b'.val p →
    (∀ u z : Fin r ⊕ Fin r, u ≠ z → w c u = w c z → ∀ k : Fin r,
      (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id z)) →
    (0 < (w (fun k ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate (rayParameter v) k).re) q -
      w (fun k ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate (rayParameter v) k).re) p)) →
    let stageData (d : ZeroSignRegularFlag r) :=
      zeroSignStageNormalizedData c f hf (lemma47OriginalSplitParabolicLie r d.val) (zeroSignFlag_stable d.val)
    let ξ (d : ZeroSignRegularFlag r) := zeroSignFlagStageInnerCharacter d.val c f hf d.property (rayParameter v)
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let U (d : ZeroSignRegularFlag r) := ((stageData d).parameterFunctor (ξ d) hQ).obj Z
    let ε (d : ZeroSignRegularFlag r) := (stageData d).parameterEvaluation hQ (ξ d) Z
    let O := lemma47SplitNormalizedData c
    let χ := zeroSignFlagStageOuterCharacter c
    let T := (O).parameterFunctor χ (P₀).preservesBracket
    let E (d : ZeroSignRegularFlag r) := (ε d).comp ((O).parameterEvaluation (P₀).preservesBracket χ (U d))
    let J := zeroSignFlagWallRankOneLieHom c hc (fun h ↦ (ne_of_lt hpq) (congrArg (w a'.val) h))
    ∀ (e : I v a ≅ T.obj (U a')) (e' : I v b ≅ T.obj (U b')),
      (E a').comp (Representations.linearMap e.hom) = ev v a →
      (E b').comp (Representations.linearMap e'.hom) = ev v b →
      ∃ A₁ : U a' ⟶ U b',
        (∀ x ∈ ((U a').action (J RealPlane.planeH)).eigenspace
          (zeroSignWallParity S p q : ℂ), ε b' (Representations.linearMap A₁ x) = ε a' x) ∧
        F.operator v a b hReg ≫ e'.hom = e.hom ≫ T.map A₁

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The algebraic normalized Knapp--Stein family for the minimal split
symplectic inductions of one fixed coordinate-sign character. Each
parabolic and its inducing module is the original split-flag datum
used by ordinary induction. Normalization in the rank-one subgroup is
on its lowest absolute compact degree. In the forward direction the
rank-one scalar denominators have no zeros in the closed positive
half-plane. The cocycle and the regular values at parameter zero are
the algebraic specializations of Knapp--Stein II, Lemma 8.3,
Theorem 8.4 and Proposition 8.5. -/
theorem zeroSignFlag_normalized_knappStein_family
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {V : Type}
    (S : Finset (Fin r)) (rayParameter : V → Module.Dual ℂ (Fin r → ℂ))
    (hreal : ∀ v i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate (rayParameter v) i).im = 0) :
    let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
    let Flag := {a : Fin r → ℝ // Function.Injective (w a)}
    let X (v : V) (a : Flag) := zeroSignFlagPrincipal a.val a.property (centralSubsetSignModule S) (rayParameter v)
    let x (v : V) (i : Fin r) := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate (rayParameter v) i).re
    let ev (v : V) (a : Flag) :=
      (zeroSignFlagNormalizedData a.val).parameterEvaluation (P₀).preservesBracket
        (zeroSignFlagParameter a.val a.property (rayParameter v)) (centralSubsetSignModule S)
    ∃ F : AlgebraicKnappSteinFamily X,
      (∀ v a b c, F.regular v a b → F.regular v b c → F.regular v a c) ∧
      (∀ v a b, (∀ p q, w a.val p < w a.val q → w b.val q < w b.val p →
        w (x v) p ≤ w (x v) q) → F.regular v a b) ∧
      F.CompactInvariantOfCrossedParameters (fun a ↦ w a.val) (fun v ↦ w (x v)) ev ∧
      zeroSignKnappSteinRankOneRestriction S rayParameter F ∧
      -- Positive Langlands image on each summand of the zero-parameter
      -- relative induction of the sign character in the coarse Levi.
      let a : Flag := ⟨zeroPrincipalSplitGrading r, zeroPrincipalSplitGrading_signed_injective⟩
      let Z := centralSubsetSignModule S
      ∀ v b (hab : F.regular v a b) (c : Fin r → ℝ),
        (∀ p q, w c p < w c q → w a.val p < w a.val q) →
        (∀ p q, w b.val p < w b.val q ↔ w a.val q < w a.val p) →
        (∀ p q, w c p < w c q ↔ w (x v) p < w (x v) q) →
        ∀ (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
            (ZeroSignCoordinateAlgebra r))
          (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction r)
          (ψ : ℝ → ℂ),
          (∀ t, ψ (-t) = -ψ t) →
          (∀ k, rayParameter v (Pi.single k 1) = ψ (c k)) →
          let U := zeroPrincipalStageCoefficient c f hf Z
          let M := zeroPrincipalStageNormalizedData c f hf
          let ξ := zeroPrincipalStageZeroCharacter c f hf
          let hQ := zeroPrincipalStage_levi_preservesBracket c
          let outerData := lemma47SplitNormalizedData c
          let χ := zeroPrincipalStageParameter c ψ
          let G := outerData.parameterFunctor χ (P₀).preservesBracket
          ∀ (e : X v a ≅ G.obj U),
            ((M.parameterEvaluation hQ ξ Z).comp
              (outerData.parameterEvaluation (P₀).preservesBracket χ U)).comp
                (Representations.linearMap e.hom) = ev v a →
            ∀ {k : ℕ} {T : Fin k → Representations.{0} (lemma47SplitLeviPair c)}
              (B : Bicone T), (∀ t, (T t).IsIrreducible) →
              ∀ (eT : U ≅ B.pt) (t : Fin k),
                SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData r)
                  (G.map (B.ι t ≫ eT.inv) ≫ e.inv ≫ F.operator v a b hab) := by
  let Z₀ := centralSubsetSignModule S
  let D := minimalSplitSeries Z₀ (b := zeroPrincipalSplitGrading r)
    zeroPrincipalSplitGrading_signed_injective rayParameter hreal
  have hc : ∀ a : ZeroSignRegularFlag r, DiscreteSplitFibre a.val (D.coeff a).pair (D.coeff a).compact
      (D.coeff a).projection (D.coeff a).module :=
    fun a ↦ DiscreteSplitFibre.minimal a.property _
  have hd : ∀ a, (D.coeff a).Discrete := fun a ↦ SplitFibre.Discrete.direct (C := D.coeff a) (hc a)
  let R : D.NormalizedValues := Classical.choice (hIntegrals D
    (zeroSignRestriction_surjective r) hd)
  intro w Flag X x ev
  refine ⟨R.family, R.trans, R.forward, R.compactInvariant, ?_, ?_⟩
  · intro v a b a' b' c f hf p q hpq ht hreg ha hb hr hrev hs _
    intro _ _ _ _ _ _ _ _ _ _ e e' he he'
    let A := minimalWallStage a.val a'.val c f hf a'.property ha
      (fun i j hij ↦ (hr i j hij).1) Z₀ (rayParameter v)
    let B := minimalWallStage b.val b'.val c f hf b'.property hb
      (fun i j hij ↦ (hr i j hij).2) Z₀ (rayParameter v)
    have hst := R.in_stages (v := v) (a := a) (t := b) hreg c A B
      (zeroSignFlagStageOuterCharacter c) rfl e e' he he'
    have hw : RealSplitWall a.val b.val c p q :=
      RealSplitWall.of_regular a.property ((ha p q).mpr hpq) ((hb q p).mpr hrev) ht hs
    have hdeg := minimalWallStage_degree a.val a'.val c f hf a'.property ha
      (fun i j hij ↦ (hr i j hij).1) S (rayParameter v) hw
    refine ⟨hst.choose, ?_, hst.choose_spec.1⟩
    intro y hy
    let H := zeroSignFlagWallRankOneLieHom c ht hw.distinct RealPlane.planeH
    exact hst.choose_spec.2.1 hw _ hdeg y (Eq.mpr
      (congrArg (fun a : ℂ ↦ y ∈ (A.standard.action H).eigenspace a)
        (Int.cast_natCast (zeroSignWallParity S p q))) hy)
  · intro a Z v b hreg c hr hopp hpos f hf ψ hψ hu
    intro _ _ _ _ _ _ _ e he k U B hi eT t
    exact SplitFlagSeries.NormalizedValues.long_image (hSplitImage := hSplitImage) D R (hc a)
      (v := v) (a := a) (t := b) hreg hopp (minimalZeroStage c f hf hr Z)
      (minimalZeroStage_zero c f hf hr Z) hpos ψ hψ
      (fun i ↦ (hu i).symm.trans (Complex.ext rfl (hreal v i))) e he B hi eT t

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 7500000 in
theorem moving_sign_lines_compact_gallery
    (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν)
    (hreal : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (hfixed : ∀ i, let x := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
      0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x))
    {S₁ S₂ : SignDeformationRay → Representations.{0} (P₀).pairCoordinates}
    {δ : CompactType (compactSymplecticCoordinateAlgebra r)}
    (D₀ : MovingSignSelectedLong S₁ S₂ δ) :
    let Z₀ := centralSubsetSignModule S.val
    let rayParameter (v : SignDeformationRay) := ν + (v.val : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)
    let xRay (v : SignDeformationRay) (p : Fin r) :=
      (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate (rayParameter v) p).re
    let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
    let x := zeroPrincipalSplitGrading r
    let Flag := {a : Fin r → ℝ // Function.Injective (w a)}
    let first : Flag := ⟨x, zeroPrincipalSplitGrading_signed_injective⟩
    ∀ hxopp : Function.Injective (w (-x)),
    let last : Flag := ⟨-x, hxopp⟩
    let XFlag (v : SignDeformationRay) (a : Flag) := zeroSignFlagPrincipal a.val a.property Z₀ (rayParameter v)
    let evFlag (v : SignDeformationRay) (a : Flag) :=
      (zeroSignFlagNormalizedData a.val).parameterEvaluation (P₀).preservesBracket
        (zeroSignFlagParameter a.val a.property (rayParameter v)) Z₀
    let fibreHom (A B : Representations.{0} (P₀).pairCoordinates) :=
      letI := A.coaction
      letI := B.coaction
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) A.V B.V
    ∀ (KS : AlgebraicKnappSteinFamily XFlag),
    (∀ v a b c, KS.regular v a b → KS.regular v b c → KS.regular v a c) →
    (∀ v a b, (∀ p q, w a.val p < w a.val q → w b.val q < w b.val p →
      w (xRay v) p ≤ w (xRay v) q) → KS.regular v a b) →
    KS.CompactInvariantOfCrossedParameters (fun a ↦ w a.val) (fun v ↦ w (xRay v)) evFlag →
    zeroSignKnappSteinRankOneRestriction S.val rayParameter KS →
    (∀ v p q, w x p < w x q → w (xRay v) p ≤ w (xRay v) q) →
    ∀ (hLong : ∀ v, KS.regular v first last)
      (inc : ∀ v, D₀.source v ⟶ XFlag v first) (eEnd : ∀ v, D₀.target v ≅ XFlag v last),
    (∀ v, D₀.long v ≫ (eEnd v).hom = inc v ≫ KS.operator v first last (hLong v)) →
    ∀ (sq : ∀ (κ : CompactType (compactSymplecticCoordinateAlgebra r)) v,
      signMultiplicity κ (D₀.source v) ≃ₗ[ℂ] signMultiplicity κ (D₀.source v₀))
      (jFlag : ∀ v a, fibreHom (XFlag v a) (XFlag v₀ a)),
    (∀ v a, Function.Bijective (jFlag v a)) →
    (∀ v a z, evFlag v₀ a (jFlag v a z) = evFlag v a z) →
    (∀ κ v (t : signMultiplicity κ (D₀.source v)) u,
      jFlag v first (Representations.linearMap (inc v) (t u)) =
        Representations.linearMap (inc v₀) (sq κ v t u)) →
    Nonempty (∀ κ : CompactType (compactSymplecticCoordinateAlgebra r),
      ExteriorTensorDetInverseEmbedding κ → MovingSignCompactGallery D₀ κ) := by
  classical
  intro Z₀ rayParameter xRay w x Flag first hxopp last XFlag evFlag fibreHom
  intro KS hRegularComp hRegCone hKSCompact hKSWall hStartDominant hLong inc eEnd hFineLong
  intro sq jFlag hjFlag heFlag hInc
  let c := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
  have hRefine := zeroPrincipal_signed_order_refines ν hν
  have hRayReal (v : SignDeformationRay) := zeroSignRay_parameter_real ν h v.val hreal
  let d := fun k ↦ if k ∈ zeroSignRayLines ν h then (1 : ℝ) else 0
  let y := splitFlagIntermediate x d
  obtain ⟨hBlocks, hCross⟩ := zeroSignRay_intermediate_blocks ν hν ℓ h hℓ hgap hfixed
  have hx : Function.Injective (w x) := zeroPrincipalSplitGrading_signed_injective
  have hy : Function.Injective (w y) := fun a b h' ↦ hx ((hBlocks a b).mp h')
  let coroot (u : Fin r → ℝ) (p q : Fin r ⊕ Fin r) :=
    (w u q - w u p) / (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1)
  have hGapOrder (u : Fin r → ℝ) (p q : Fin r ⊕ Fin r) (hgap' : 1 < coroot u p q) :
      w u p < w u q := by
    have hd : 0 < (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1) := by
      split <;> norm_num
    exact sub_pos.mp ((mul_pos zero_lt_one hd).trans ((lt_div_iff₀ hd).mp hgap'))
  have hCompParameter (v : SignDeformationRay) (p q : Fin r ⊕ Fin r)
      (hpq : w d p < w d q) : 1 < coroot (xRay v) p q :=
    zeroSignRay_complementary_parameter_gt_one ν ℓ h v.val hℓ hgap v.property hfixed p q hpq
  have hNegWeight (p : Fin r ⊕ Fin r) : w (-x) p = -w x p := by cases p <;> rfl
  have hFineOpposite (p q : Fin r ⊕ Fin r) : w (-x) p < w (-x) q ↔ w x q < w x p := by
    rw [hNegWeight, hNegWeight, neg_lt_neg_iff]
  obtain ⟨xOpp', hOppSame, hSecondWalls⟩ := exists_fineSplitFlag_endpoint_with_single_wall y (-x) hy hxopp
  have hxOpp' := signedFlag_injective_of_same_order hxopp (fun a b ↦ (hOppSame a b).symm)
  let row (t : ℝ) := (1 - t) • y + t • xOpp'
  have hRefinements (t : Set.Ioo (0 : ℝ) 1) :=
    signedFlagWall_exists_refinements y xOpp' t.val hy t.property
  choose left right hleft hlt htr hright hLeftRegular hRightRegular hKeep using hRefinements
  choose fWall hfWall using fun t : Set.Ioo (0 : ℝ) 1 ↦ zeroSignRestriction_factors_splitCompact (row t.val)
  have hLeftWallStages (t : Set.Ioo (0 : ℝ) 1) (v : SignDeformationRay) :=
    zeroSignFlagStage_exists_iso (row (left t)) (row t.val) (fWall t) (hfWall t)
      (hLeftRegular t) (fun p q hpq ↦ (hKeep t p q hpq).1) Z₀ (rayParameter v)
  have hRightWallStages (t : Set.Ioo (0 : ℝ) 1) (v : SignDeformationRay) :=
    zeroSignFlagStage_exists_iso (row (right t)) (row t.val) (fWall t) (hfWall t)
      (hRightRegular t) (fun p q hpq ↦ (hKeep t p q hpq).2) Z₀ (rayParameter v)
  have hWallRoot (t : Set.Ioo (0 : ℝ) 1) (p q : Fin r ⊕ Fin r)
      (hpq : w (row (left t)) p < w (row (left t)) q)
      (hc : w (row t.val) p = w (row t.val) q) :
      w (row (right t)) q < w (row (right t)) p ∧ w d p < w d q := by
    have hY := (signedFlagWall_order_on_both_sides y xOpp' p q t.property (hlt t) (htr t) hc).1.mp hpq
    have ht' : 1 - t.val ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr t.property.2, sub_lt_self _ t.property.1⟩
    have hc' : w ((1 - (1 - t.val)) • xOpp' + (1 - t.val) • y) q =
        w ((1 - (1 - t.val)) • xOpp' + (1 - t.val) • y) p := by
      rw [sub_sub_cancel, add_comm]
      exact hc.symm
    have hz := signedFlagWall_crossing_oriented xOpp' y q p (1 - t.val) ht' hY hc'
    have hx' := (hFineOpposite q p).mp ((hOppSame q p).mp hz)
    exact ⟨(signedFlagWall_order_on_both_sides y xOpp' q p t.property (hlt t) (htr t) hc.symm).2.mpr hz,
      ((hCross p q hx').2).mp hY⟩
  obtain ⟨nWall, wallTimes, hWallTimes⟩ := signedFlagWall_ordered_parameters y xOpp'
  obtain ⟨chamberTime, hChamber, hChamberStart, hChamberEnd, hChamberWall⟩ :=
    signedFlagWall_chambers y xOpp' hy hxOpp' wallTimes hWallTimes
  let path (a : Fin (nWall + 1)) : Flag :=
    if a = Fin.last nWall then last else ⟨row (chamberTime a), (hChamber a).2⟩
  have hLast : path (Fin.last nWall) = last := by simp [path]
  have hPathOrder (a : Fin (nWall + 1)) (p q : Fin r ⊕ Fin r) :
      w (path a).val p < w (path a).val q ↔
        w (row (chamberTime a)) p < w (row (chamberTime a)) q := by
    by_cases ha : a = Fin.last nWall
    · subst a
      rw [hLast]
      exact (hOppSame p q).symm.trans (hChamberEnd p q).symm
    · simp only [path, if_neg ha]
  have hPathStart (p q : Fin r ⊕ Fin r) :
      w (path 0).val p < w (path 0).val q ↔ w y p < w y q :=
    (hPathOrder 0 p q).trans (hChamberStart p q)
  have hMovingRefinesStart (p q : Fin r ⊕ Fin r) (hpq : w d p < w d q) : w x p < w x q := by
    apply hRefine p q
    apply hGapOrder c p q
    simpa only [xRay, rayParameter, signDeformationOrigin, c, Complex.ofReal_zero, zero_smul, add_zero] using
      hCompParameter v₀ p q hpq
  have hMovingRefinesPath (p q : Fin r ⊕ Fin r) (hpq : w d p < w d q) :
      w (path 0).val p < w (path 0).val q :=
    (hPathStart p q).mpr (((hCross p q (hMovingRefinesStart p q hpq)).2).mpr hpq)
  let cross (a : Fin nWall) : Set.Ioo (0 : ℝ) 1 :=
    ⟨wallTimes a, ((hWallTimes _).mp ⟨a, rfl⟩).1⟩
  have hPathLeft (a : Fin nWall) (p q : Fin r ⊕ Fin r) :
      w (path a.castSucc).val p < w (path a.castSucc).val q ↔
        w (row (left (cross a))) p < w (row (left (cross a))) q := by
    refine (hPathOrder a.castSucc p q).trans ?_
    refine signedFlagWall_same_side_order y xOpp' (cross a).property
      (Or.inl ⟨(hChamberWall a).1, hlt (cross a)⟩) ?_ p q
    intro i j hij
    exact ⟨((hChamberWall a).2.2 i j hij).1, (hKeep (cross a) i j hij).1⟩
  have hPathRight (a : Fin nWall) (p q : Fin r ⊕ Fin r) :
      w (path a.succ).val p < w (path a.succ).val q ↔
        w (row (right (cross a))) p < w (row (right (cross a))) q := by
    refine (hPathOrder a.succ p q).trans ?_
    refine signedFlagWall_same_side_order y xOpp' (cross a).property
      (Or.inr ⟨(hChamberWall a).2.1, htr (cross a)⟩) ?_ p q
    intro i j hij
    exact ⟨((hChamberWall a).2.2 i j hij).2, (hKeep (cross a) i j hij).2⟩
  choose ePathLeft hePathLeft using fun (a : Fin nWall) (v : SignDeformationRay) ↦
    zeroSignFlagPrincipal_same_chamber (path a.castSucc).val (path a.castSucc).property
      (row (left (cross a))) (hLeftRegular (cross a)) (hPathLeft a) Z₀ (rayParameter v)
  choose ePathRight hePathRight using fun (a : Fin nWall) (v : SignDeformationRay) ↦
    zeroSignFlagPrincipal_same_chamber (path a.succ).val (path a.succ).property
      (row (right (cross a))) (hRightRegular (cross a)) (hPathRight a) Z₀ (rayParameter v)
  have hCrossRoot (a : Fin nWall) : ∃ p q : Fin r ⊕ Fin r,
      w (row (left (cross a))) p < w (row (left (cross a))) q ∧
        w (row (cross a).val) p = w (row (cross a).val) q := by
    have hcollision := ((hWallTimes (wallTimes a)).mp ⟨a, rfl⟩).2
    refine Exists.elim hcollision fun p hp ↦ Exists.elim hp fun q hq ↦ ?_
    have hn : p ≠ q := fun h ↦ hq.1 (congrArg (w y) h)
    exact (lt_or_gt_of_ne ((hLeftRegular (cross a)).ne hn)).elim
      (fun h ↦ ⟨p, q, h, hq.2⟩) (fun h ↦ ⟨q, p, h, hq.2.symm⟩)
  choose pWall qWall hpWall hqWall using hCrossRoot
  choose eWallLeft heWallLeft using hLeftWallStages
  choose eWallRight heWallRight using hRightWallStages
  let wall (a : Fin nWall) := row (cross a).val
  let WOut (a : Fin nWall) := lemma47SplitNormalizedData (wall a)
  let Wχ (a : Fin nWall) := zeroSignFlagStageOuterCharacter (wall a)
  let H (a : Fin nWall) := zeroPrincipalStage_levi_preservesBracket (wall a)
  let WI (a : Fin nWall) (b : Fin r → ℝ) :=
    zeroSignStageNormalizedData (wall a) (fWall (cross a)) (hfWall (cross a))
      (lemma47OriginalSplitParabolicLie r b) (zeroSignFlag_stable b)
  let Wξ (a : Fin nWall) (b : Fin r → ℝ) (hb : Function.Injective (w b)) (v : SignDeformationRay) :=
    zeroSignFlagStageInnerCharacter b (wall a) (fWall (cross a)) (hfWall (cross a)) hb (rayParameter v)
  let WL (a : Fin nWall) := row (left (cross a))
  let WR (a : Fin nWall) := row (right (cross a))
  let ULeft (a : Fin nWall) (v : SignDeformationRay) :=
    ((WI a (WL a)).parameterFunctor (Wξ a (WL a) (hLeftRegular (cross a)) v) (H a)).obj Z₀
  let URight (a : Fin nWall) (v : SignDeformationRay) :=
    ((WI a (WR a)).parameterFunctor (Wξ a (WR a) (hRightRegular (cross a)) v) (H a)).obj Z₀

  let evR (a : Fin nWall) (v : SignDeformationRay) :=
    (WI a (WR a)).parameterEvaluation (H a) (Wξ a (WR a) (hRightRegular (cross a)) v) Z₀
  let eL (a : Fin nWall) (v : SignDeformationRay) :
      XFlag v (path a.castSucc) ≅ ((WOut a).parameterFunctor (Wχ a) (P₀).preservesBracket).obj (ULeft a v) :=
    ePathLeft a v ≪≫ eWallLeft (cross a) v
  let eR (a : Fin nWall) (v : SignDeformationRay) :
      XFlag v (path a.succ) ≅ ((WOut a).parameterFunctor (Wχ a) (P₀).preservesBracket).obj (URight a v) :=
    ePathRight a v ≪≫ eWallRight (cross a) v
  have hDistinct (a : Fin nWall) : pWall a ≠ qWall a :=
    fun h ↦ (ne_of_lt (hpWall a)) (congrArg (w (WL a)) h)
  have hSupport (a : Fin nWall) (i j : Fin r ⊕ Fin r) (hij : i ≠ j)
      (he : w (wall a) i = w (wall a) j) (k : Fin r) :=
    hSecondWalls (cross a).val (pWall a) (qWall a) i j (hDistinct a) hij (hqWall a) he k
  have hSides (a : Fin nWall) := hWallRoot (cross a) (pWall a) (qWall a) (hpWall a) (hqWall a)
  have hBound (v : SignDeformationRay) (a : Fin nWall) :=
    hCompParameter v (pWall a) (qWall a) (hSides a).2

  let sp (κ : CompactType (compactSymplecticCoordinateAlgebra r)) (v : SignDeformationRay) (a : Flag) :
      signMultiplicity κ (XFlag v a) ≃ₗ[ℂ] signMultiplicity κ (XFlag v₀ a) :=
    signMultiplicityEquiv κ (X := XFlag v a) (Z := XFlag v₀ a)
      (LinearEquiv.ofBijective (@TauCeti.Comodule.Hom.toLinearMap ℂ
        (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) (XFlag v a).V (XFlag v₀ a).V
        _ _ _ _ _ _ (XFlag v a).coaction _ _ (XFlag v₀ a).coaction (jFlag v a)) (hjFlag v a))
      (@TauCeti.Comodule.Hom.map_coact ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (XFlag v a).V (XFlag v₀ a).V _ _ _ _ _ _ (XFlag v a).coaction _ _ (XFlag v₀ a).coaction
        (jFlag v a))
  let mult (κ : CompactType (compactSymplecticCoordinateAlgebra r))
      {X Y : Representations.{0} (P₀).pairCoordinates} (F : X ⟶ Y) :=
    signMultiplicityMap κ F
  have hFirst (v : SignDeformationRay) : KS.regular v first (path 0) :=
    hRegCone v _ _ (fun p q hpq _ ↦ hStartDominant v p q hpq)
  have hAdjacent (v : SignDeformationRay) (a : Fin nWall) :
      KS.regular v (path a.castSucc) (path a.succ) := by
    apply hRegCone
    intro p q hin hout
    have hl' := (hPathLeft a p q).mp hin
    have hr' := (hPathRight a q p).mp hout
    have he : w (wall a) p = w (wall a) q := by
      apply le_antisymm
      · exact le_of_not_gt (fun h ↦ (not_lt_of_gt hl') ((hKeep (cross a) q p h).1))
      · exact le_of_not_gt (fun h ↦ (not_lt_of_gt hr') ((hKeep (cross a) p q h).2))
    exact (hGapOrder (xRay v) p q (hCompParameter v p q (hWallRoot (cross a) p q hl' he).2)).le

  let B (v : SignDeformationRay) := KS.operator v first (path 0) (hFirst v)
  have hMoveEqual (v : SignDeformationRay) (p q : Fin r ⊕ Fin r)
      (hin : w first.val p < w first.val q)
      (hout : w (path 0).val q < w (path 0).val p) :
      w (xRay v) q - w (xRay v) p = w (xRay v₀) q - w (xRay v₀) p := by
    have hEq : w d p = w d q := by
      apply le_antisymm
      · exact le_of_not_gt (fun h ↦ lt_asymm hin (hMovingRefinesStart q p h))
      · exact le_of_not_gt (fun h ↦ lt_asymm hout (hMovingRefinesPath p q h))
    have hShift (t : SignDeformationRay) (k : Fin r ⊕ Fin r) :
        w (xRay t) k = w c k + t.val * w d k := by
      have hk (k : Fin r) : xRay t k = c k + t.val * d k := by
        refine (zeroSignRay_line_exponent ν h t.val k).trans ?_
        simp only [c, d, zeroSignRayLines, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp
      cases k with
      | inl k => exact hk k
      | inr k =>
        change -xRay t k = -c k + t.val * (-d k)
        exact (congrArg Neg.neg (hk k)).trans ((neg_add _ _).trans
          (congrArg (fun z ↦ -c k + z) (mul_neg t.val (d k)).symm))
    simp only [hShift, hEq, add_sub_add_right_eq_sub]
  have hMoveCompact (v : SignDeformationRay) (z : (XFlag v first).V) :
      Representations.linearMap (B v₀) (jFlag v first z) =
        jFlag v (path 0) (Representations.linearMap (B v) z) :=
    hKSCompact v v₀ first (path 0) (hFirst v) (hFirst v₀)
      (hMoveEqual v) (jFlag v first) (jFlag v (path 0)) (heFlag v first) (heFlag v (path 0)) z
  have hB (κ : CompactType (compactSymplecticCoordinateAlgebra r)) (v : SignDeformationRay) :
      (sp κ v (path 0)).toLinearMap.comp (mult κ (inc v ≫ B v)) =
        (mult κ (inc v₀ ≫ B v₀)).comp (sq κ v).toLinearMap := by
    apply LinearMap.ext
    intro t
    apply DFunLike.ext
    intro u
    have hinc := hInc κ v t u
    change jFlag v (path 0) (Representations.linearMap (B v) (Representations.linearMap (inc v) (t u))) =
      Representations.linearMap (B v₀) (Representations.linearMap (inc v₀) (sq κ v t u))
    exact (hMoveCompact v (Representations.linearMap (inc v) (t u))).symm.trans
      (congrArg (Representations.linearMap (B v₀)) hinc)
  have hForward (v : SignDeformationRay) (a b : Fin (nWall + 1)) (hab : a ≤ b) :=
    KS.regular_of_adjacent hRegularComp v path (hAdjacent v) a b hab
  have hLocal (κ : CompactType (compactSymplecticCoordinateAlgebra r))
      (hκ : ExteriorTensorDetInverseEmbedding κ) (v : SignDeformationRay) (a : Fin nWall) : Function.Injective
      (mult κ (KS.operator v (path a.castSucc) (path a.succ) (hForward v _ _ (Nat.le_succ a.val)))) := by
    let t := cross a
    let p := pWall a
    let q := qWall a
    let a' : ZeroSignRegularFlag r := ⟨WL a, hLeftRegular t⟩
    let b' : ZeroSignRegularFlag r := ⟨WR a, hRightRegular t⟩
    have hpos := sub_pos.mpr (hGapOrder (xRay v) p q (hBound v a))
    have hComparison := hKSWall v (path a.castSucc) (path a.succ) a' b' (wall a) (fWall t) (hfWall t)
      p q (hpWall a) (hqWall a) (hAdjacent v a) (hPathLeft a) (hPathRight a)
      (hKeep t) (hSides a).1 (hSupport a) hpos (eL a v) (eR a v)
      (LinearMap.ext fun z ↦
        (LinearMap.congr_fun (heWallLeft t v) (Representations.linearMap (ePathLeft a v).hom z)).trans
          (LinearMap.congr_fun (hePathLeft a v) z))
      (LinearMap.ext fun z ↦
        (LinearMap.congr_fun (heWallRight t v) (Representations.linearMap (ePathRight a v).hom z)).trans
          (LinearMap.congr_fun (hePathRight a v) z))
    refine Exists.elim hComparison fun F hF ↦ ?_
    have hνu : zeroSignWallCorootParameter p q (rayParameter v) = (coroot (xRay v) p q : ℂ) :=
      zeroSignWallCorootParameter_of_real p q (rayParameter v) (hRayReal v)
    have hn := (WOut a).parameterEvaluation_map (P₀).preservesBracket (Wχ a) (ULeft a v) F
    have hlift := congrArg Representations.linearMap hF.2
    exact zeroSignFlagStage_outerFactor_injective (WL a) (wall a) (fWall t) (hfWall t)
      (hLeftRegular t) (fun i j hij ↦ (hKeep t i j hij).1) (hpWall a) (hqWall a) (hSupport a)
      (rayParameter v) S.val (coroot (xRay v) p q) (hBound v a) hνu κ
      (exteriorTensorType_wallCircleDegree κ hκ (wall a) (hDistinct a) (hqWall a))
      F (evR a v) hF.1 (eL a v) (eR a v)
      (KS.operator v (path a.castSucc) (path a.succ) (hAdjacent v a))
      (LinearMap.ext fun z ↦
        (congrArg ((WOut a).parameterEvaluation (P₀).preservesBracket (Wχ a) (URight a v))
          (LinearMap.congr_fun hlift z)).trans
            (LinearMap.congr_fun hn (Representations.linearMap (eL a v).hom z)))
  have gallery (κ : CompactType (compactSymplecticCoordinateAlgebra r))
      (hκ : ExteriorTensorDetInverseEmbedding κ) : MovingSignCompactGallery D₀ κ := by
    let e' (v : SignDeformationRay) : D₀.target v ≅ XFlag v (path (Fin.last nWall)) :=
      eEnd v ≪≫ eqToIso (congrArg (XFlag v) hLast.symm)
    have hLong' (v : SignDeformationRay) : KS.regular v first (path (Fin.last nWall)) :=
      hLast.symm ▸ hLong v
    have he' (v : SignDeformationRay) : D₀.long v ≫ (e' v).hom =
        inc v ≫ KS.operator v first (path (Fin.last nWall)) (hLong' v) :=
      Eq.rec (motive := fun (b : Flag) (hb : last = b) ↦ ∀ hr : KS.regular v first b,
        D₀.long v ≫ (eEnd v ≪≫ eqToIso (congrArg (XFlag v) hb)).hom =
          inc v ≫ KS.operator v first b hr)
        (fun _ ↦ (congrArg (fun f ↦ D₀.long v ≫ f) (Category.comp_id (eEnd v).hom)).trans
          (hFineLong v)) hLast.symm (hLong' v)
    exact MovingSignCompactGallery.of_algebraicCocycle D₀ KS nWall path first hFirst hForward
      hLong' inc e' he' (sq κ) (fun v a ↦ sp κ v (path a)) (hB κ) (hLocal κ hκ)
  exact ⟨gallery⟩

open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 2400000 in
/-- The opposite-induction pairing for the selected summand. The compact
identifications preserve evaluation and commute with the inclusion. -/
private theorem zeroSign_conclusion_of_selected_fibre
    (hlen : r = j + b) (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ)
    (hreal : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    {Y : Representations.{0} (P₀).pairCoordinates}
    (q₀ : zeroSignOrdinaryRay S ν h 0 ⟶ Y)
    (hq₀ : Function.Surjective (Representations.linearMap q₀))
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ))))
    (hmoving : ∃ i ∈ zeroSignRayLines ν h, i ∈ S.val)
    (D : MovingSignRayIntertwiners (fun v ↦ zeroSignOrdinaryRay S ν h v.val)
      (fun v ↦ zeroSignOppositeOrdinaryRay S ν h v.val) Y q₀ δ τ)
    (E' : ∀ v, (D.selectedSource v₀).V ≃ₗ[ℂ] (D.selectedSource v).V)
    (hE' : ∀ v, (E' v).toLinearMap.rTensor (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) ∘ₗ
        (D.selectedSource v₀).coact = (D.selectedSource v).coact ∘ₗ (E' v).toLinearMap)
    (hSelected :
      let compactCoordinates := compactSymplecticCoordinateAlgebra r
      let Z := centralSubsetSignModule S.val
      let z := zeroMovingLineDirection (zeroSignRayLines ν h)
      let χ (t : ℂ) : PairCharacter (N).induction.parabolicData.parabolicPair := (N).split.character (ν + t • z)
      let X (t : ℂ) : Representations.{0} (P₀).pairCoordinates := ((N).induction.parameterFunctor (χ t) (P₀).preservesBracket).obj Z
      let ev (t : ℂ) : (X t).V →ₗ[ℂ] Z.V := (N).induction.parameterEvaluation (P₀).preservesBracket (χ t) Z
      ∀ (E : ∀ t, (X 0).V ≃ₗ[ℂ] (X t).V),
        (∀ t, (E t).toLinearMap.rTensor (ℂ ⊗[ℝ] compactCoordinates) ∘ₗ (X 0).coact =
          (X t).coact ∘ₗ (E t).toLinearMap) →
        (∀ (t : ℂ) (x : (X 0).V), ev t (E t x) = ev 0 x) →
        ∀ (v : SignDeformationRay) u, E (v.val : ℂ) ((E 0).symm (Representations.linearMap (D.inclusion v₀) u)) =
            Representations.linearMap (D.inclusion v) (E' v u)) :
      MovingSignRayConclusion (fun v ↦ zeroSignOrdinaryRay S ν h v.val)
        (fun v ↦ zeroSignOppositeOrdinaryRay S ν h v.val) Y q₀ δ τ := by
  classical
  let conclusion := MovingSignRayConclusion (fun v ↦ zeroSignOrdinaryRay S ν h v.val)
    (fun v ↦ zeroSignOppositeOrdinaryRay S ν h v.val) Y q₀ δ τ
  suffices conclusion from this
  let Z₀ := centralSubsetSignModule S.val
  have hRayReal (v : SignDeformationRay) := zeroSignRay_parameter_real ν h v.val hreal
  have hj : j ≤ m + 1 := (Nat.le_add_right j b).trans_eq hlen.symm
  have hm := zeroExterior_principalHom_finrank_eq_one (n := m) hj δ hδ S
  have hParameterAffine := zeroSignOrdinaryRay_exists_affine S ν h
  obtain ⟨E, hE, he, hAffine, hEval⟩ := hParameterAffine
  let compactCoordinates := compactSymplecticCoordinateAlgebra r
  let K := points ℝ (Spec (CommRingCat.of compactCoordinates)) ℝ
  letI : CompactSpace K := compactSpace_originalCompactRealPoints r
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let κ := CompactRealPoints.pointHom compactCoordinates
  let z := zeroMovingLineDirection (zeroSignRayLines ν h)
  let affineParameter (t : ℂ) := ν + t • z
  let χ (t : ℂ) := (N).split.character (affineParameter t)
  let X (t : ℂ) := (N).principal Z₀ (affineParameter t)
  let ev (t : ℂ) := (N).induction.parameterEvaluation (P₀).preservesBracket (χ t) Z₀
  let evOpp (v : SignDeformationRay) := (N).induction.parameterEvaluation (P₀).preservesBracket
    ((N).split.character (-affineParameter (v.val : ℂ))) Z₀
  let mK : Measure K := Measure.haar
  let bZ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ := innerₛₗ ℂ
  have hbZ : bZ.IsSymm := ⟨fun x y ↦ inner_conj_symm (𝕜 := ℂ) y x⟩
  have hpZ (x : ℂ) (hx : x ≠ 0) : 0 < (bZ x x).re :=
    (re_inner_self_pos (𝕜 := ℂ) (x := x)).mpr hx
  have hRightHaar : mK.IsMulRightInvariant := by
    let _ : SecondCountableTopology (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
      inferInstanceAs (SecondCountableTopology ((Fin r ⊕ Fin r) → (Fin r ⊕ Fin r) → ℝ))
    let _ : SecondCountableTopology (Matrix.symplecticGroup (Fin r) ℝ) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let _ : SecondCountableTopology ↥(symplecticOrthogonalSubgroup (Fin r)) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let _ : SecondCountableTopology K := (compactOriginalRealPointHomeomorph r).symm.secondCountableTopology
    exact isMulRightInvariant_haar_of_compact (K := K)
  have hPair (v : SignDeformationRay) :=
    @zeroPrincipal_exists_oppositeHaarPairing r (inferInstance : MeasurableSpace K)
      (inferInstance : BorelSpace K) (inferInstance : MeasurableMul K)
      Z₀ (affineParameter (v.val : ℂ)) (hRayReal v) mK
      (inferInstance : IsFiniteMeasure mK) (inferInstance : Measure.IsOpenPosMeasure mK)
      (inferInstance : Measure.IsMulLeftInvariant mK) hRightHaar bZ hbZ hpZ
  let π := (N).induction.parameterTransportedAction (P₀).preservesBracket Z₀ χ E
  let Δ := (π 1).toLinearMap - (π 0).toLinearMap
  have hDetectingMap :=
    zeroSignOrdinaryRay_exists_detectingTensor hlen S ν h δ τ hδ hτ hmoving E hE he
  refine Exists.elim hDetectingMap fun aDetect hAction ↦ Exists.elim hAction fun UDetect hDetection ↦ ?_
  have hDual : MovingSignDualInitial q₀ := by
    have hOppositeSelected :=
      centralDual_zeroPrincipal_prescribedQuotient Z₀ (affineParameter 0) q₀ hq₀
    exact Exists.elim hOppositeSelected fun I hI ↦
      Exists.elim hI fun q' hq ↦ ⟨I, q', hq.2.1, hq.2.2⟩
  unfold conclusion
  exact D.conclusion_of_compactHaar hDual (X 0) (fun v ↦ E (v.val : ℂ)) (fun v ↦ hE (v.val : ℂ))
    E' hE' (hSelected E hE he)
    (π 0).toLinearMap Δ (fun v Y ↦ LinearMap.ext (hAffine (v.val : ℂ) Y))
    ((N).induction.parameterMovingAction_covariant (P₀).preservesBracket Z₀ κ χ E hE)
    (ev 0) (fun v ↦ ev (v.val : ℂ)) evOpp (fun v ↦ he (v.val : ℂ))
    (zeroMovingLineEvaluation (zeroSignRayLines ν h))
    (zeroMovingLineEvaluation_conjugation (zeroSignRayLines ν h))
    (trivialLineMovingLevi (zeroSignRayLines ν h))
    (trivialLineMovingEvaluation_zero_on_derived (zeroSignRayLines ν h))
    (fun Y x ↦ (hEval 1 Y x).trans (congrArg (fun z : ℂ ↦ z • ev 0 x) (one_mul _))) mK bZ hPair
    (fun v ↦ hm (affineParameter (v.val : ℂ))) aDetect UDetect hDetection.1 hDetection.2

open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 2200000 in
/-- Evaluation determines the compact transport on the selected summand. -/
theorem zeroSign_conclusion_of_gallery
    (hlen : r = j + b) (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ)
    (hreal : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    {Y : Representations.{0} (P₀).pairCoordinates}
    (q₀ : zeroSignOrdinaryRay S ν h 0 ⟶ Y)
    (hq₀ : Function.Surjective (Representations.linearMap q₀))
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ))))
    (hmoving : ∃ i ∈ zeroSignRayLines ν h, i ∈ S.val)
    (hY : Y.IsIrreducible) (hδY : δ.Occurs Y.coaction)
    (hm₀ : letI := δ.action; letI := (zeroSignOrdinaryRay S ν h 0).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (Fin δ.dim → ℂ) (zeroSignOrdinaryRay S ν h 0).V) = 1)
    (D₀ : MovingSignSelectedLong (fun v ↦ zeroSignOrdinaryRay S ν h v.val)
      (fun v ↦ zeroSignOppositeOrdinaryRay S ν h v.val) δ)
    (gallery : ∀ κ, ExteriorTensorDetInverseEmbedding κ → MovingSignCompactGallery D₀ κ) :
    let S_pos := fun v : SignDeformationRay ↦ zeroSignOrdinaryRay S ν h v.val
    let S_neg := fun v : SignDeformationRay ↦ zeroSignOppositeOrdinaryRay S ν h v.val
    let Z₀ := centralSubsetSignModule S.val
    let rayParameter (v : SignDeformationRay) := ν + (v.val : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)
    let x := zeroPrincipalSplitGrading r
    let hx := (@zeroPrincipalSplitGrading_signed_injective r)
    let F (v : SignDeformationRay) := zeroSignFlagPrincipal x hx Z₀ (rayParameter v)
    let evFlag (v : SignDeformationRay) := (zeroSignFlagNormalizedData x).parameterEvaluation (P₀).preservesBracket
      (zeroSignFlagParameter x hx (rayParameter v)) Z₀
    let evRay (v : SignDeformationRay) := (N).induction.parameterEvaluation (P₀).preservesBracket
      ((N).split.character (rayParameter v)) Z₀
    let fibreHom (A B : Representations.{0} (P₀).pairCoordinates) :=
      letI := A.coaction
      letI := B.coaction
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) A.V B.V
    ∀ (eStart : ∀ v, S_pos v ≅ F v),
      (∀ v, (evFlag v).comp (Representations.linearMap (eStart v).hom) = evRay v) →
      ∀ (jFlag : ∀ v, fibreHom (F v) (F v₀)),
        (∀ v, Function.Bijective (jFlag v)) →
        (∀ v z, evFlag v₀ (jFlag v z) = evFlag v z) →
        ∀ (dFibre : ∀ v, fibreHom (D₀.source v₀) (D₀.source v)),
          (∀ v, Function.Bijective (dFibre v)) →
          (∀ v u, jFlag v (Representations.linearMap (D₀.inclusion v ≫ (eStart v).hom) (dFibre v u)) =
            Representations.linearMap (D₀.inclusion v₀ ≫ (eStart v₀).hom) u) →
          MovingSignRayConclusion S_pos S_neg Y q₀ δ τ := by
  classical
  intro S_pos S_neg Z₀ rayParameter x hx F evFlag evRay fibreHom
  intro eStart heInitial jFlag hjFlag heFlag dFibre hFibre hIncNaturality
  let fibreComp (A B C : Representations.{0} (P₀).pairCoordinates)
      (g : fibreHom B C) (f : fibreHom A B) : fibreHom A C :=
    letI := A.coaction
    letI := B.coaction
    letI := C.coaction
    TauCeti.Comodule.Hom.comp g f
  let eFibre (v : SignDeformationRay) : (D₀.source v₀).V ≃ₗ[ℂ] (D₀.source v).V :=
    LinearEquiv.ofBijective
      (@TauCeti.Comodule.Hom.toLinearMap ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (D₀.source v₀).V (D₀.source v).V _ _ _ _ _ _ (D₀.source v₀).coaction _ _ (D₀.source v).coaction
        (dFibre v)) (hFibre v)
  have hjSign : 0 < j := by
    obtain ⟨i, _, hi⟩ := hmoving
    exact (Finset.card_pos.mpr (show S.val.Nonempty from ⟨i, hi⟩)).trans_eq S.property
  have hδExterior : ExteriorTensorDetInverseEmbedding δ := by
    have hw : (fun i : Fin r ↦
        ((if i.val < 0 + j then 1 else if i.val < 0 + j + b then 0 else -1 : ℤ) : ℂ)) =
        fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ) := by
      funext i
      have hi : i.val < j + b := i.isLt.trans_eq hlen
      simp [hi]
    have hColumns := signLowestType_complementaryColumns (s := 0) (j := j) (k := b)
      δ (by simpa only [hw] using hδ) (by simpa using hlen)
    exact Exists.elim hColumns fun f hf ↦ ⟨_, _, f, hf.1⟩
  let D := D₀.rayIntertwiners (q := q₀) (gallery δ hδExterior)
    (gallery τ (signDetectingType_exteriorTensorEmbedding τ hτ hjSign (by simpa using hlen)))
    hq₀ hY hδY hm₀
  let E' (v : SignDeformationRay) : (D.selectedSource v₀).V ≃ₗ[ℂ] (D.selectedSource v).V :=
    eFibre v
  refine zeroSign_conclusion_of_selected_fibre hlen S ν h hreal q₀ hq₀ δ τ hδ hτ hmoving D
    E' (fun v ↦ @TauCeti.Comodule.Hom.map_coact ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
      (D₀.source v₀).V (D₀.source v).V _ _ _ _ _ _ (D₀.source v₀).coaction _ _ (D₀.source v).coaction
      (dFibre v)) ?_
  intro compactCoordinates Z z χ X ev E hE he
  have hFlagE (v : SignDeformationRay) (z : (X 0).V) :
      jFlag v (Representations.linearMap (eStart v).hom (E (v.val : ℂ) z)) =
        Representations.linearMap (eStart v₀).hom (E 0 z) := by
    let e (w : SignDeformationRay) : fibreHom (X 0) (S_pos w) :=
      @TauCeti.Comodule.Hom.mk ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (X 0).V (S_pos w).V _ _ _ _ _ _ (X 0).coaction _ _ (S_pos w).coaction
        (E (w.val : ℂ)).toLinearMap (hE (w.val : ℂ))
    let f (w : SignDeformationRay) :=
      fibreComp (X 0) (S_pos w) (F w)
        (Representations.toComoduleHom (Representations.morphism_intertwines (eStart w).hom)) (e w)
    have hEval (w : SignDeformationRay) (y : (X 0).V) :
        evFlag w (f w y) = ev 0 y :=
      (LinearMap.congr_fun (heInitial w) (E (w.val : ℂ) y)).trans (he (w.val : ℂ) y)
    have hf := (zeroSignFlagNormalizedData x).innerEvaluation_cancel_compact
      (P₀).preservesBracket (zeroSignFlagParameter x hx (rayParameter v₀)) Z₀
      (lemma47_original_parabolic_compact_tangent_span r x) (X 0).coaction
      (fibreComp (X 0) (F v) (F v₀) (jFlag v) (f v)) (f v₀) (fun y ↦
        (heFlag v (f v y)).trans ((hEval v y).trans (hEval v₀ y).symm))
    change jFlag v (f v z) = f v₀ z
    exact DFunLike.congr_fun hf z
  have hSelected (v : SignDeformationRay) (u : (D.selectedSource v₀).V) :
      E (v.val : ℂ) ((E 0).symm (Representations.linearMap (D.inclusion v₀) u)) =
        Representations.linearMap (D.inclusion v) (E' v u) := by
    apply Representations.injective_of_mono (eStart v).hom
    apply (hjFlag v).1
    let w := Representations.linearMap (D₀.inclusion v₀) u
    have hw := congrArg (Representations.linearMap (eStart v₀).hom) ((E 0).apply_symm_apply w)
    exact (hFlagE v ((E 0).symm w)).trans (hw.trans (hIncNaturality v u).symm)
  exact hSelected

end Lines

end ClassicalFPP.SectionFour
