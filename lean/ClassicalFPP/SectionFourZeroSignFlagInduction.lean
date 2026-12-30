import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.AppBuilder
import AlgebraicFPP.Symplectic.ProjectionFromPresentation
import ClassicalFPP.SectionFourZeroPrincipalHaarTrace
import ClassicalFPP.SectionFourLemma47Normalization
import ClassicalFPP.SectionFourContentStagesRelativeData
import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.CartanOrdinaryReciprocity

/-! The normalized ordinary modules of the signed minimal split flags. -/

noncomputable section

open CategoryTheory LieAlgebra Matrix Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Compact equivalence preserving the normalized inducing evaluation. -/
private abbrev ordinaryParameterCompactComparison
    {C E k l : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing k] [LieAlgebra ℂ k] [LieRing l] [LieAlgebra ℂ l]
    {M : GKCoordinates C k} [M.Presentation] {L : GKCoordinates E l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData M L)
    (hM : EnvelopingCoaction.PreservesBracket M.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (χ' : PairCharacter N.parabolicData.parabolicPair) : Prop :=
  let U := (N.parameterFunctor χ hM).obj Z
  let V := (N.parameterFunctor χ' hM).obj Z
  letI := U.coaction
  letI := V.coaction
  ∃ f : Hom ℂ C U.V V.V, Function.Bijective f ∧ ∀ x,
    N.parameterEvaluation hM χ' Z (f x) = N.parameterEvaluation hM χ Z x

/-- An isomorphism of ordinary joint modules preserving the inducing evaluation. -/
private abbrev ordinaryParameterEvaluationIso
    {C E k l : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing k] [LieAlgebra ℂ k] [LieRing l] [LieAlgebra ℂ l]
    {M : GKCoordinates C k} [M.Presentation] {L : GKCoordinates E l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData M L)
    (hM : EnvelopingCoaction.PreservesBracket M.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (N' : OrdinaryInduction.NormalizedData M L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) : Prop :=
  ∃ E : (N.parameterFunctor χ hM).obj Z ≅ (N'.parameterFunctor χ' hM).obj Z,
    (N'.parameterEvaluation hM χ' Z).comp (Representations.linearMap E.hom) =
      N.parameterEvaluation hM χ Z

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (a : Fin n → ℝ)

local notation "B" => ZeroSignCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "D" => lemma47OriginalSplitParabolicLie n a
local notation "O" => zeroSignAmbientPair n
local notation "T" => zeroSignCartanPair n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) a
local notation "e" => symplecticComplexification (I := Fin n)

private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free

theorem zeroSignFlag_stable (p : B →ₐ[ℂ] ℂ) (X : g) (hX : X ∈ D) :
    atPoint p (O).adjoint X ∈ D := by
  change (e (atPoint p (O).adjoint X)).val.BlockTriangular (fun i ↦ -w i)
  intro i j hij
  rw [zeroSignAmbient_matrix_atPoint, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hz : (e X).val i j = 0 := hX hij
  exact (congrArg (fun entry : ℂ ↦
    zeroSignPointDiagonal n p i * entry * zeroSignPointDiagonal n p j) hz).trans (by simp)

/-- The actual sign coaction on the parabolic of any signed flag. -/
def zeroSignFlagParabolicPair : GKCoordinates B D where
  inclusion := 0
  adjoint :=
    letI := (O).adjoint
    (subcomoduleOfAlgebraicPoints («B» := B) (V := g) (zeroSign_algebraicPointsSeparate n) (O).adjoint
      (D).toSubmodule (zeroSignFlag_stable a)).instComodule

local notation "Q" => zeroSignFlagParabolicPair a

theorem zeroSignFlagParabolic_adjoint :
    ((D).incl.toLinearMap.rTensor B).comp (Q).adjoint.coact =
      (O).adjoint.coact.comp (D).incl.toLinearMap :=
  letI := (O).adjoint
  (subcomoduleOfAlgebraicPoints («B» := B) (V := g) (zeroSign_algebraicPointsSeparate n) (O).adjoint
    (D).toSubmodule (zeroSignFlag_stable a)).subtype.map_coact

theorem zeroSignFlagParabolic_inclusion :
    (D).incl.comp (Q).inclusion = (O).inclusion := by
  apply LieHom.ext
  intro X
  rw [zeroSign_tangent_eq_zero X, map_zero, map_zero]

instance (priority := 100) zeroSignFlagParabolicPresentation : (Q).Presentation :=
  (zeroSignAmbientPresentation n).subalgebra (Q)
    (zeroSignFlagParabolic_inclusion a) (zeroSignFlagParabolic_adjoint a)

set_option maxHeartbeats 4000000 in
/-- For a regular flag this is its ordinary normalized inducing datum
with the original finite sign coefficient and the split spectrum in the
continuous character. -/
def zeroSignFlagNormalizedData : OrdinaryInduction.NormalizedData (P).pairCoordinates T := by
  let N := relativeDataFromPresentation (P).pairCoordinates T (O)
    (coordinatePairRestriction (P).pairCoordinates (zeroSignRestriction n)) (D) (Q)
    (zeroSignFlagParabolic_inclusion a)
    (zeroSignFlagParabolic_adjoint a) 0 (by ext X i; exact Fin.elim0 i)
    (by
      apply LinearMap.ext
      intro X
      change (0 : D →ₗ[ℂ] (Fin 0 → ℂ)).rTensor B ((Q).adjoint.coact X) =
        (T).adjoint.coact (0 : Fin 0 → ℂ)
      rw [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero])
  exact OrdinaryInduction.normalizedDataOfTraceZero N (fun X ↦ by
    rw [zeroSign_tangent_eq_zero X, map_zero N.parabolicPair.inclusion,
      map_zero N.radical.action, map_zero])

variable (ha : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) a))

include ha in
private theorem zeroSignFlag_mul_diagonal (X Y : D) (i : Fin n ⊕ Fin n) :
    ((e X.val).val * (e Y.val).val) i i = (e X.val).val i i * (e Y.val).val i i := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    have hf : w i ≠ w j := ha.ne hji.symm
    rcases lt_or_gt_of_ne hf with hij | hji'
    · have hz : (e X.val).val i j = 0 := X.property (neg_lt_neg hij)
      exact (congrArg (fun entry : ℂ ↦ entry * (e Y.val).val j i) hz).trans (zero_mul _)
    · have hz : (e Y.val).val j i = 0 := Y.property (neg_lt_neg hji')
      exact (congrArg (fun entry : ℂ ↦ (e X.val).val i j * entry) hz).trans (mul_zero _)
  · exact fun h ↦ False.elim (h (Finset.mem_univ i))

/-- Continuous parameters are evaluated on the original top diagonal,
regardless of the signed order of the flag. -/
def zeroSignFlagDiagonal : D →ₗ⁅ℂ⁆ (Fin n → ℂ) where
  toFun X i := (e X.val).val (.inl i) (.inl i)
  map_add' X Y := by funext i; change (e (X.val + Y.val)).val _ _ = _; rw [map_add]; rfl
  map_smul' c X := by funext i; change (e (c • X.val)).val _ _ = _; rw [map_smul]; rfl
  map_lie' := by
    intro X Y
    funext i
    change (e ⁅X.val, Y.val⁆).val (.inl i) (.inl i) = _
    rw [LieEquiv.map_lie]
    change ((e X.val).val * (e Y.val).val - (e Y.val).val * (e X.val).val) (.inl i) (.inl i) = _
    rw [Matrix.sub_apply, zeroSignFlag_mul_diagonal a ha, zeroSignFlag_mul_diagonal a ha]; rfl

private theorem zeroSignFlagDiagonal_atPoint (p : B →ₐ[ℂ] ℂ) (X : D) :
    zeroSignFlagDiagonal a ha (atPoint p (Q).adjoint X) = zeroSignFlagDiagonal a ha X := by
  let sourceAdjoint := (Q).adjoint
  let targetAdjoint := (O).adjoint
  let inclusionMap := (D).incl.toLinearMap
  have inclusionCompatibility := zeroSignFlagParabolic_adjoint a
  have he : (atPoint p (Q).adjoint X).val = atPoint p (O).adjoint X.val := by
    run_tac Lean.Elab.Tactic.withMainContext do
      let arguments ← #[`p, `inclusionMap, `inclusionCompatibility, `X].mapM fun name => do
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      let forward ← Lean.Meta.mkAppM
        ``ClassicalFPP.RationalComodule.atPoint_natural arguments
      let reverse ← Lean.Meta.mkEqSymm forward
      Lean.Elab.Tactic.closeMainGoal `exact reverse
  funext i
  change (e (atPoint p (Q).adjoint X).val).val (.inl i) (.inl i) =
    (e X.val).val (.inl i) (.inl i)
  have hentry := congrArg (fun ambientElement : g ↦ (e ambientElement).val (.inl i) (.inl i)) he
  have hmatrix := congrArg
    (fun matrix : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ matrix (.inl i) (.inl i))
    (zeroSignAmbient_matrix_atPoint n p X.val)
  calc
    _ = (e (atPoint p (O).adjoint X.val)).val (.inl i) (.inl i) := hentry
    _ = zeroSignPointDiagonal n p (.inl i) * (e X.val).val (.inl i) (.inl i) *
        zeroSignPointDiagonal n p (.inl i) := by
      simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using hmatrix
    _ = (zeroSignPointDiagonal n p (.inl i) * zeroSignPointDiagonal n p (.inl i)) *
        (e X.val).val (.inl i) (.inl i) := by ring
    _ = _ := by rw [zeroSignPointDiagonal_square, one_mul]

set_option maxHeartbeats 1200000 in
/-- The ordinary split character, with the same finite sign coefficient
throughout the associated parabolics. -/
def zeroSignFlagParameter (ν : Module.Dual ℂ (Fin n → ℂ)) : PairCharacter (Q) where
  value := 1
  differential :=
    { toLinearMap := ν.comp (zeroSignFlagDiagonal a ha).toLinearMap
      map_lie' := by
        intro X Y
        change ν (zeroSignFlagDiagonal a ha ⁅X, Y⁆) = _
        rw [LieHom.map_lie]
        simp [Ring.lie_def, mul_comm] }
  adjoint := by
    intro X
    apply tensor_eq_of_algebraicPoints (zeroSign_algebraicPointsSeparate n)
    intro p
    rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id,
      LinearMap.tensorComponent_tmul]
    change ν (zeroSignFlagDiagonal a ha (atPoint p (Q).adjoint X)) = p 1 • ν (zeroSignFlagDiagonal a ha X)
    rw [zeroSignFlagDiagonal_atPoint, map_one, one_smul]
  tangent := by intro signTangent; rw [zeroSign_tangent_eq_zero signTangent]; simp [tangentFunctional]

/-- Normalized algebraic ordinary induction at a regular signed flag. -/
def zeroSignFlagPrincipal (Z : Representations.{0} T) (ν : Module.Dual ℂ (Fin n → ℂ)) :
    Representations.{0} (P).pairCoordinates :=
  ((zeroSignFlagNormalizedData a).parameterFunctor (zeroSignFlagParameter a ha ν)
    (P).preservesBracket).obj Z

/-- The ordinary normalized compact fibres of a regular signed flag
are canonically identified by their evaluations in the sign coefficient. -/
theorem zeroSignFlagPrincipal_compactEquiv (Z : Representations.{0} T)
    (ν ν' : Module.Dual ℂ (Fin n → ℂ)) :
    ordinaryParameterCompactComparison (zeroSignFlagNormalizedData a) (P).preservesBracket
      (zeroSignFlagParameter a ha ν) Z (zeroSignFlagParameter a ha ν') := by
  let N := zeroSignFlagNormalizedData a
  have hspan : (D).toSubmodule ⊔ (P).k.toSubmodule = ⊤ := by
    rw [← show (P).inclusion.range = (P).k from (P).range_eq_fixed]
    exact lemma47_original_parabolic_compact_tangent_span n a
  have hzero (x : D) (hx : x.val ∈ (P).k) : x = 0 := by
    rw [← show (P).inclusion.range = (P).k from (P).range_eq_fixed] at hx
    obtain ⟨t, ht⟩ := hx
    have ht' : e x.val ∈ (compactDefiningSymplecticLieHom n).range := by
      refine ⟨t, ?_⟩
      rw [← ht]
      exact ((e).apply_symm_apply _).symm
    have hs : (e x.val).val.transpose = -(e x.val).val :=
      neg_eq_iff_eq_neg.mp ((compactDefiningSymplecticLieHom_mem_range_iff n _).mp ht')
    have hL := lemma47_parabolic_inf_compact_le_levi a
      (show e x.val ∈ lemma47SplitParabolicMatrixLie (S := ℂ) a ⊓ lemma47CompactMatrixLie from
        ⟨x.property, (mem_lemma47CompactMatrixLie _).mpr hs⟩)
    have hmatrix : (e x.val).val = (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
      ext i j
      change (e x.val).val i j = 0
      by_cases hij : i = j
      · subst j
        have hh := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ M i i) hs
        change (e x.val).val i i = -(e x.val).val i i at hh
        linear_combination hh / 2
      · exact (mem_lemma47SplitLeviMatrixLie a _).mp hL i j (ha.ne hij)
    have he : e x.val = 0 := Subtype.ext hmatrix
    apply Subtype.ext
    change x.val = (0 : g)
    exact (e).injective (he.trans (map_zero (e)).symm)
  have hinter (x : D) (hx : x.val ∈ (P).k) : x ∈ N.parabolicData.parabolicPair.inclusion.range :=
    ⟨0, (map_zero _).trans (hzero x hx).symm⟩
  have hF (χ : PairCharacter N.parabolicData.parabolicPair) (V : Type)
      [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) V) :=
    (P).ordinaryParameterEvaluation_bijective T N (compactCoordinateAlgebraicPointsSeparate n)
      hspan hinter χ Z d
  have ambientBracket := (P).preservesBracket
  let firstParameter := zeroSignFlagParameter a ha ν
  let secondParameter := zeroSignFlagParameter a ha ν'
  run_tac Lean.Elab.Tactic.withMainContext do
    let localTerm (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
    let first ← localTerm `firstParameter
    let second ← localTerm `secondParameter
    let head ← Lean.Meta.mkAppM
      ``ClassicalFPP.OrdinaryInduction.NormalizedData.exists_parameterCompactEquiv_of_fixed_fibre
      (← #[`N, `ambientBracket, `firstParameter, `Z, `secondParameter].mapM localTerm)
    let mut type ← Lean.Meta.inferType head
    let mut arguments : Array Lean.Expr := #[]
    for _ in [0:2] do
      type ← Lean.Meta.whnf type
      let .forallE _ domain body _ := type
        | throwError "Expected the trivial compact-character comparison"
      let some (_, left, _) := (← Lean.Meta.whnf domain).eq?
        | throwError "Expected equality of the compact character with one"
      let value ← Lean.Meta.mkEqRefl left
      arguments := arguments.push value
      type := body.instantiate1 value
    let reciprocal ← localTerm `hF
    let firstReciprocity ← Lean.Meta.mkAppM' reciprocal #[first]
    let secondReciprocity ← Lean.Meta.mkAppM' reciprocal #[second]
    let proof := Lean.mkAppN head (arguments ++ #[firstReciprocity, secondReciprocity])
    Lean.Elab.Tactic.closeMainGoal `exact proof


set_option maxHeartbeats 1200000 in
/-- Comparison with any presentation of the same signed flag and
diagonal inducing character. The isomorphism preserves the actual
inducing evaluation used in the normalized ordinary construction. -/
theorem zeroSignFlagPrincipal_exists_iso
    (N : OrdinaryInduction.NormalizedData (P).pairCoordinates T)
    (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    (Z : Representations.{0} T) (ν : Module.Dual ℂ (Fin n → ℂ))
    (hD : N.parabolicData.parabolic = D)
    (hr : N.parabolicData.compact.coordinate = zeroSignRestriction n)
    (h₀ : N.parabolicData.projection = 0)
    (hd : ∀ X : N.parabolicData.parabolic,
      χ.differential X = ν (fun i ↦ (e X.val).val (.inl i) (.inl i))) :
    ordinaryParameterEvaluationIso N (P).preservesBracket χ Z
      (zeroSignFlagNormalizedData a) (zeroSignFlagParameter a ha ν) := by
  let M := zeroSignFlagNormalizedData a
  have hset : ((D) : Set g) = (N.parabolicData.parabolic : Set g) :=
    congrArg (fun parabolic : LieSubalgebra ℂ g ↦ (parabolic : Set g)) hD.symm
  let p := LieEquiv.ofEq (D) N.parabolicData.parabolic hset
  have hp (X : D) : (p X).val = X.val := rfl
  have hπ (X : D) : N.parabolicData.projection (p X) = M.parabolicData.projection X := by
    rw [h₀]
    rfl
  have hhalf (X : D) : N.halfDensity.differential (p X) = M.halfDensity.differential X := by
    rw [N.halfTrace_eq_adjoint_of_projection_zero h₀, M.halfTrace_eq_adjoint_of_projection_zero rfl]
    rw [← LieAlgebra.conj_ad_apply p X, LinearMap.trace_conj']
    rfl
  have hdiff (X : D) : N.halfDensity.differential (p X) + χ.differential (p X) =
      M.halfDensity.differential X + (zeroSignFlagParameter a ha ν).differential X := by
    rw [hhalf, hd, hp]
    rfl
  have ambientBracket := (P).preservesBracket
  let parameter := zeroSignFlagParameter a ha ν
  have coordinateComparison := congrArg (fun f ↦ f.toCoalgHom.toLinearMap) hr
  have parameterTrivial : (parameter.value : B) = 1 := rfl
  run_tac Lean.Elab.Tactic.withMainContext do
    let localTerm (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
    let proof ← Lean.Meta.mkAppM
      ``ClassicalFPP.OrdinaryInduction.NormalizedData.parameterIso_of_equal_inducing_differential
      (← #[`N, `ambientBracket, `χ, `Z, `M, `parameter, `p, `hp,
        `coordinateComparison, `hπ, `hdiff, `hχ, `parameterTrivial].mapM localTerm)
    Lean.Elab.Tactic.closeMainGoal `exact proof


/-- The first chamber of the gallery is the original module of Lemma 4.4. -/
theorem zeroSignFlagPrincipal_initial_iso (Z : Representations.{0} T) (ν : Module.Dual ℂ (Fin n → ℂ)) :
    let x := zeroPrincipalSplitGrading n
    let hx : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x) :=
      zeroSplitDiagonal_injective n
    ordinaryParameterEvaluationIso (zeroOrdinaryNormalizedData n) (P).preservesBracket
      (zeroSplitParameterCharacter n ν) Z (zeroSignFlagNormalizedData x)
      (zeroSignFlagParameter x hx ν) := by
  intro x hx
  exact zeroSignFlagPrincipal_exists_iso x hx (zeroOrdinaryNormalizedData n)
    (zeroSplitParameterCharacter n ν) rfl Z ν (zeroPrincipal_parabolic_eq_splitFlag n) rfl rfl (fun _ ↦ rfl)

/-- Perturbing a chamber representative while retaining the signed
order preserves the ordinary module and the specified evaluation. -/
theorem zeroSignFlagPrincipal_same_chamber (b : Fin n → ℝ)
    (hb : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) b))
    (h : ∀ i j : Fin n ⊕ Fin n, w i < w j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) b i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) b j)
    (Z : Representations.{0} T) (ν : Module.Dual ℂ (Fin n → ℂ)) :
    ordinaryParameterEvaluationIso (zeroSignFlagNormalizedData a) (P).preservesBracket
      (zeroSignFlagParameter a ha ν) Z (zeroSignFlagNormalizedData b)
      (zeroSignFlagParameter b hb ν) := by
  have hD : lemma47OriginalSplitParabolicLie n a = lemma47OriginalSplitParabolicLie n b :=
    le_antisymm
      (fun _ hX ↦ lemma47SplitParabolic_le_of_signed_order a b (fun i j ↦ (h i j).mpr) hX)
      (fun _ hX ↦ lemma47SplitParabolic_le_of_signed_order b a (fun i j ↦ (h i j).mp) hX)
  exact zeroSignFlagPrincipal_exists_iso b hb (zeroSignFlagNormalizedData a)
    (zeroSignFlagParameter a ha ν) rfl Z ν hD rfl rfl (fun _ ↦ rfl)

end ClassicalFPP.SectionFour
