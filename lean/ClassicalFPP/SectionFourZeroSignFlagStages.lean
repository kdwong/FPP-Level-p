import ClassicalFPP.SectionFourZeroSignWallCircle
import ClassicalFPP.SectionFourSignAlgebraicRankOne
import ClassicalFPP.SectionFourSplitFlagEvaluation

/-! Ordinary induction in stages at the walls of the signed minimal flags. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (a c : Fin n → ℝ)

local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

section WallRoot

attribute [local instance] LieRing.ofAssociativeRing

local notation "Idx" => Fin n ⊕ Fin n
local notation "opp" => oppositeSignedSplitAxis
local notation "e" => symplecticComplexification (I := Fin n)

open ZeroSignWallAux

private theorem splitStage_root_projection_zero {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q) :
    lemma47OriginalSplitLeviProjection n a
      (splitStageToFine a c (zeroSignFlagStageRootVector a c hpq hc)) = 0 := by
  let E := zeroSignFlagStageRootVector a c hpq hc
  apply Subtype.ext
  apply (e).injective
  apply Subtype.ext
  ext i j
  change (e (lemma47OriginalSplitLeviProjection n a (splitStageToFine a c E)).val).val i j =
    (e 0).val i j
  rw [lemma47OriginalSplitLeviProjection_entry, map_zero]
  change (if w a i = w a j then (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)).val i j else 0) = 0
  split
  · rename_i he
    rw [wallRoot_complex_entry]
    by_contra hn
    have hw := wallRoot_nonzero_weight a (show symplecticMatrixRootVector q p i j ≠ 0 by
      intro h
      exact hn (by simp [h]))
    rw [he, sub_self] at hw
    exact (ne_of_lt hpq) (sub_eq_zero.mp hw.symm).symm
  · rfl

private theorem halfDensity_of_root_coordinate
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (b : N.parabolicData.parabolic →ₗ[ℂ] ℂ)
    (E : N.parabolicData.parabolic) (hE : N.parabolicData.projection E = 0) (hb : b E = 1)
    (hker : ∀ X, N.parabolicData.projection X = 0 → b X = 0 → X = 0)
    (H : N.parabolicData.parabolic) (d : ℂ) (had : ∀ X, b ⁅H, X⁆ = d * b X) :
    N.halfDensity.differential H = (1 / 2 : ℂ) * d := by
  let K := N.parabolicData.projection.toLinearMap.ker
  let r := b.comp K.subtype
  let E₀ : K := ⟨E, hE⟩
  have hr : Function.Bijective r := by
    constructor
    · intro X Y h
      apply sub_eq_zero.mp
      apply Subtype.ext
      exact hker (X - Y).val (X - Y).property
        (show r (X - Y) = 0 by rw [map_sub, h, sub_self])
    · intro z
      exact ⟨z • E₀, by rw [map_smul, show r E₀ = 1 from hb, smul_eq_mul, mul_one]⟩
  have hA : N.kernelAdjoint H = d • LinearMap.id := by
    apply LinearMap.ext
    intro X
    apply hr.1
    change b ⁅H, X.val⁆ = b (d • X.val)
    rw [had, map_smul, smul_eq_mul]
  have hdim : Module.finrank ℂ K = 1 :=
    (LinearEquiv.ofBijective r hr).finrank_eq.trans (Module.finrank_self ℂ)
  rw [N.halfDensity_eq_kernelTrace, hA, map_smul, LinearMap.trace_id, hdim]
  simp

set_option maxHeartbeats 600000 in
/-- At a single two-line or end wall, the relative nilradical is the
one-dimensional space of the ordinary collision root. The remaining
blocks of the fine Levi may be nonabelian. They disappear upon taking
the kernel of the fine projection. -/
theorem splitStage_halfDensity_diagonal_singleRoot
    (f₀ : C →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hf₀ : f₀.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction a)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    {p q : Idx} (hpq : w a p < w a q) (hc : w c p = w c q)
    (hroot : ∀ i j : Idx, w c i = w c j → w a i < w a j →
      (i = p ∧ j = q) ∨ (i = opp q ∧ j = opp p))
    (H : splitStageParabolic a c) (hH : (e H.val.val).val.IsDiag) :
    (splitStageNormalizedData a c f₀ hf₀ hB).halfDensity.differential H =
      (1 / 2 : ℂ) * ((e H.val.val).val q q - (e H.val.val).val p p) := by
  let d := (e H.val.val).val q q - (e H.val.val).val p p
  refine halfDensity_of_root_coordinate (splitStageNormalizedData a c f₀ hf₀ hB)
    (zeroSignFlagStageRootCoordinate a c p q) (zeroSignFlagStageRootVector a c hpq hc)
    (splitStage_root_projection_zero a c hpq hc)
    (zeroSignFlagStageRootCoordinate_root a c hpq hc) ?_ H d ?_
  · change ∀ X : splitStageParabolic a c,
      lemma47OriginalSplitLeviProjection n a (splitStageToFine a c X) = 0 →
      (e X.val.val).val q p = 0 → X = 0
    intro X hk hX
    apply Subtype.ext
    apply Subtype.ext
    apply (e).injective
    apply Subtype.ext
    ext i j
    change (e X.val.val).val i j = (e 0).val i j
    rw [map_zero]
    by_contra hne
    have hne' : (e X.val.val).val i j ≠ 0 := hne
    have hd : w a i ≠ w a j := by
      intro he
      have hentry := lemma47OriginalSplitLeviProjection_entry n a (splitStageToFine a c X) i j
      rw [if_pos he, hk] at hentry
      change (e 0).val i j = (e X.val.val).val i j at hentry
      rw [map_zero] at hentry
      exact hne' hentry.symm
    have hc' : w c i = w c j := by
      by_contra h
      exact hne' ((mem_lemma47SplitLeviMatrixLie c (e X.val.val)).mp X.val.property i j h)
    have hD : (e X.val.val).val.BlockTriangular (fun i ↦ -w a i) := X.property
    have ha' : w a j < w a i := by
      rcases lt_or_gt_of_ne hd with he | he
      · exact (hne' (hD (i := i) (j := j) (neg_lt_neg he))).elim
      · exact he
    rcases hroot j i hc'.symm ha' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne' hX
    · exact hne' (wallRoot_partner_zero (e X.val.val) q p hX)
  · change ∀ X : splitStageParabolic a c,
      (e ⁅H.val.val, X.val.val⁆).val q p = d * (e X.val.val).val q p
    intro X
    rw [LieEquiv.map_lie]
    change ((e H.val.val).val * (e X.val.val).val -
      (e X.val.val).val * (e H.val.val).val) q p = _
    conv_lhs => rw [← hH.diagonal_diag]
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    dsimp only [d, Matrix.diag]
    ring

/-- The relative coroot contribution to the normalized half-density
is one at a two-line or end wall with arbitrary spectator blocks. -/
theorem splitStage_halfDensity_coroot_singleRoot
    (f₀ : C →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hf₀ : f₀.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction a)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    {p q : Idx} (hpq : w a p < w a q) (hc : w c p = w c q)
    (hroot : ∀ i j : Idx, w c i = w c j → w a i < w a j →
      (i = p ∧ j = q) ∨ (i = opp q ∧ j = opp p)) :
    (splitStageNormalizedData a c f₀ hf₀ hB).halfDensity.differential
      (zeroSignFlagStageCoroot a c p q) = 1 := by
  let H := zeroSignFlagStageCoroot a c p q
  let v := wallCorootCoordinates p q
  have hH : (e H.val.val).val = Matrix.diagonal (fun i ↦ (w v i : ℂ)) :=
    lemma47ComplexSplitElement_matrix v
  have hn : p ≠ q := fun he ↦ (ne_of_lt hpq) (congrArg (w a) he)
  have hρ := splitStage_halfDensity_diagonal_singleRoot a c f₀ hf₀ hB hpq hc hroot H
    (by rw [hH]; exact Matrix.isDiag_diagonal _)
  have hw : w v q - w v p = 2 := wallCorootCoordinates_weight hn
  rw [hH, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub, hw] at hρ
  norm_num at hρ
  exact hρ

/-- The continuous character on the relative coroot depends only on
the signed exponent difference, with the factor of two for an end
root. -/
theorem splitStageInnerParameter_coroot_signed_difference
    (f₀ : C →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hf₀ : f₀.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction a)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = -φ x)
    (x : Fin n → ℝ) (hx : ∀ i, φ (a i) = (x i : ℂ)) (p q : Idx) :
    (splitStageInnerParameter a c f₀ hf₀ hB (zeroPrincipalStageParameter a φ)).differential
      (zeroSignFlagStageCoroot a c p q) =
      (((w x q - w x p) / (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1) : ℝ) : ℂ) := by
  let H := zeroSignFlagStageCoroot a c p q
  let v := wallCorootCoordinates p q
  let ν : Module.Dual ℂ (Fin n → ℂ) := ∑ i : Fin n, (x i : ℂ) • LinearMap.proj i
  have hν (z : Fin n → ℂ) : ν z = ∑ i, (x i : ℂ) * z i := by
    simp [ν, LinearMap.sum_apply, smul_eq_mul]
  have hνcoord (i : Fin n) : OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i = (x i : ℂ) := by
    change ν (Pi.single i 1) = _
    rw [hν, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk, Ne.symm hk]
    · simp
  have hνreal (i : Fin n) : (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0 := by
    rw [hνcoord, Complex.ofReal_im]
  have hH : (e H.val.val).val = Matrix.diagonal (fun i ↦ (w v i : ℂ)) :=
    lemma47ComplexSplitElement_matrix v
  change (zeroPrincipalStageParameter a φ).differential (splitStageToFine a c H) = _
  trans zeroSignWallCorootParameter p q ν
  swap
  · simpa only [hνcoord, Complex.ofReal_re] using zeroSignWallCorootParameter_of_real p q ν hνreal
  rw [zeroPrincipalStageParameter_differential a φ hφ]
  change (∑ i : Fin n, φ (a i) * (e H.val.val).val (.inl i) (.inl i)) = ν (fun i ↦ (v i : ℂ))
  rw [hν, hH]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diagonal_apply_eq, hx] <;> rfl

private theorem normalizedEvaluation_of_trivial_action
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (U : N.parabolicData.parabolic) (y : g) (hy : y = U.val)
    (hZ : ∀ x, Z.action (N.parabolicData.projection U) x = 0)
    (t : ℂ) (ht : N.halfDensity.differential U + χ.differential U = t) :
    let X := (N.parameterFunctor χ hP).obj Z
    let ε := N.parameterEvaluation hP χ Z
    ε.comp (X.action y) = t • ε := by
  subst y
  intro X ε
  apply LinearMap.ext
  intro x
  have h := N.parameterEvaluation_action hP χ Z U x
  rw [hZ, zero_add, ht] at h
  exact h

set_option maxHeartbeats 600000 in
/-- In the split stages induction, the normalized coroot differential
acts through the scalar continuous twist and the modular contribution.
The untwisted action of the coroot is zero when its support lies on
ordinary lines. The latter assertion is isolated as a hypothesis on
the given inducing representation. -/
theorem splitStage_upperTriangular_evaluation_singleRoot
    (f₀ : C →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hf₀ : f₀.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction a)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    {p q : Idx} (hpq : w a p < w a q) (hc : w c p = w c q)
    (hroot : ∀ i j : Idx, w c i = w c j → w a i < w a j →
      (i = p ∧ j = q) ∨ (i = opp q ∧ j = opp p))
    (φ : ℝ → ℂ) (Z : Representations.{0} (lemma47SplitLeviPair a))
    (u : ℂ) :
    let stageData := splitStageNormalizedData a c f₀ hf₀ hB
    let hQ := splitStage_levi_preservesBracket c
    let ξ := splitStageInnerParameter a c f₀ hf₀ hB (zeroPrincipalStageParameter a φ)
    let H := zeroSignFlagStageCoroot a c p q
    let X := (stageData.parameterFunctor ξ hQ).obj Z
    let ε := stageData.parameterEvaluation hQ ξ Z
    let rankOne := zeroSignFlagWallRankOneLieHom c hc (fun h ↦ (ne_of_lt hpq) (congrArg (w a) h))
    ξ.differential H = u →
    (∀ x, Z.action (stageData.parabolicData.projection H) x = 0) →
    ∀ Y : RealPlane.planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (rankOne Y)) = ((u + 1) * Y.val 0 0) • ε := by
  intro stageData hQ ξ H X ε rankOne hξ hZ Y hY
  let B₂ := TauCeti.slFinTwoBasis ℂ
  let E := zeroSignFlagStageRootVector a c hpq hc
  have hE : stageData.parabolicData.projection E = 0 :=
    splitStage_root_projection_zero a c hpq hc
  have hρ : stageData.halfDensity.differential H = 1 :=
    splitStage_halfDensity_coroot_singleRoot a c f₀ hf₀ hB hpq hc hroot
  have hρθ : stageData.halfDensity.differential E = 0 :=
    zeroSignFlagStageRoot_character_zero a c hpq hc stageData.halfDensity.differential
  have hξθ : ξ.differential E = 0 :=
    zeroSignFlagStageRoot_character_zero a c hpq hc ξ.differential
  let U := Y.val 0 1 • E + Y.val 0 0 • H
  have hdecomp : Y = Y.val 0 1 • B₂ 0 + Y.val 0 0 • B₂ 2 := by
    apply Subtype.ext
    change Y.val = Y.val 0 1 • (TauCeti.slFinTwoBasis ℂ 0).val +
      Y.val 0 0 • (TauCeti.slFinTwoBasis ℂ 2).val
    rw [TauCeti.slFinTwoBasis_apply, TauCeti.slFinTwoBasis_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hY]
  have hU : rankOne Y = U.val := by
    have hne : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
    have h₀ : rankOne (B₂ 0) = E.val := zeroSignFlagWallRankOneLieHom_basis c hc hne 0
    have h₂ : rankOne (B₂ 2) = H.val := zeroSignFlagWallRankOneLieHom_coroot a c hc hne
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, h₀, h₂] <;> rfl
  have hpr (x : Z.V) : Z.action (stageData.parabolicData.projection U) x = 0 := by
    simp only [U, map_add, map_smul, hE, smul_zero, zero_add, map_zero,
      LinearMap.add_apply, LinearMap.zero_apply, LinearMap.smul_apply, hZ]
  have hu : stageData.halfDensity.differential U + ξ.differential U = (u + 1) * Y.val 0 0 := by
    simp only [U, map_add, map_smul, hρθ, hξθ, hρ, hξ, smul_zero, zero_add, smul_eq_mul]
    ring
  exact normalizedEvaluation_of_trivial_action stageData hQ ξ Z U (rankOne Y) hU hpr
    ((u + 1) * Y.val 0 0) hu

end WallRoot

end ClassicalFPP.SectionFour
