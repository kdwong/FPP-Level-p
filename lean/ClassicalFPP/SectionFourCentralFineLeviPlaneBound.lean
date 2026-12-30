import ClassicalFPP.SectionFourCentralCartanChangeHalfDensity
import ClassicalFPP.SectionFourCentralCartanChangeCentre
import ClassicalFPP.SectionFourCentralFineLeviMatrixOrder
import ClassicalFPP.SectionFourCentralInnerFineCharacter
import ClassicalFPP.SectionFourContentTransformParameterShift
import ClassicalFPP.SectionFourMatrixParameterPermutation
import ClassicalFPP.SectionFourOriginalNativeOrderedParameter

/-! The plane bounds from the normalized character on the same native fine Levi. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem half_pos : (0 : ℝ) < 1 / 2 := by norm_num

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "hc" => central_signedContent_ne_zero s hpos μ hlen hform
local notation "Q" => originalContentParabolic n μ hμ (hc)
local notation "c" => signedContent μ
local notation "p" => (contentLevelIndexSet c (1 / 2)).card
local notation "q" => (contentLevelIndexSet c (-(1 / 2 : ℝ))).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c (1 / 2) half_pos
local notation "ord" => contentLocalNativeHeightOrder c (1 / 2) half_pos μ hμ
local notation "e" => contentLocalNativeOrderedProductLieEquiv c (1 / 2) half_pos μ hμ
local notation "r" => contentLocalNativeOrderedCartan c (1 / 2) half_pos μ hμ
local notation "i₀" => productMatrixCartanInclusion Q m (e) (r) rfl
local notation "i" => centralFineLeviMixedMatrixSection hs hpos μ hμ hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ

/-- The outer nilradical half-density has one value on the diagonal
units of the folded matrix factor, including those on negative axes. -/
private theorem nativeMatrixHalfDensity (a : Fin m) :
    (Q).rhoU ((i₀) (matrixDiagonalUnit m a)) =
      (n : ℂ) + 1 - (contentLevelDelta c (1 / 2) : ℂ) := by
  let u := (ord) a
  let k := (axes).symm (.inl u)
  have hk : |c k| = 1 / 2 := by
    rw [show k = _ from contentLocalProductAxes_inl c (1 / 2) half_pos u]
    exact (contentLocalFactorAxes c (1 / 2) half_pos u).property
  have hε : (gradingSign (c k) : ℂ) = (compactFactorSigns p q u : ℂ) := by
    have h := congrFun (contentLocalProductAxes_factor_grading c (1 / 2) half_pos) u
    change c k = compactFactorSignedLevel p q (1 / 2) u at h
    rw [h]
    cases hu : finSumFinEquiv.symm u <;>
      norm_num [compactFactorSigns, compactFactorSignedLevel, hu, gradingSign]
  have hρ := contentTransform_rhoU_level_coordinates n μ hμ id monotone_id
    (fun _ ↦ rfl) (hc) (1 / 2) half_pos k hk
  change originalNativeCompactWeightCoordinates n
    ((Q).rhoU.comp (originalNativeCartanEquiv n).toLinearMap) k = _ at hρ
  let Q' := originalAdaptedGradingParabolic n μ hμ c (hc) (originalContentGrading_adapted n μ hμ)
  have hrow : (Q).rhoU ((i₀) (matrixDiagonalUnit m a)) =
      (compactFactorSigns p q u : ℂ) * (originalNativeFullWeightBasis n).repr (Q).rhoU k :=
    originalNativeOrdered_parameter_row_coordinates c (1 / 2) half_pos μ hμ
      (hc) (originalContentGrading_adapted n μ hμ) Q'.rhoU a
  rw [hrow, originalNativeFullWeightBasis_repr_compact]
  change (compactFactorSigns p q u : ℂ) * originalNativeCompactWeightCoordinates n
    ((Q).rhoU.comp (originalNativeCartanEquiv n).toLinearMap) k = _
  have hρ' : originalNativeCompactWeightCoordinates n
      ((Q).rhoU.comp (originalNativeCartanEquiv n).toLinearMap) k =
      (gradingSign (c k) : ℂ) * ((n : ℂ) + 1 - (contentLevelDelta c (1 / 2) : ℂ)) := hρ
  rw [hρ', hε, ← mul_assoc,
    show (compactFactorSigns p q u : ℂ) * (compactFactorSigns p q u : ℂ) = 1 by
      exact_mod_cast compactFactorSigns_square p q u, one_mul]

/-- On the target of the very same inner surjection, the full central
character identifies the native and mixed rows up to permutation. The
outer half-density is preserved and is constant on the matrix factor.
Thus a bound for the restored native row bounds each prescribed plane. -/
theorem centralFineLevi_plane_bound_of_nativeParameter
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (γ : Representations.{0} J.cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ ((G).lambda - (G).rhoU))
    (ν : Module.Dual ℂ (G).splitSpace)
    (X : Representations.{0} (Q).leviPair) (x : X.V) (hx : x ≠ 0)
    (u : J.data.innerPrincipal γ ν ⟶ X) (hu : Function.Surjective (Representations.linearMap u))
    (lam : Module.Dual ℂ (Q).C.h) (hLam : (Q).HasLeviInfinitesimalCharacter X lam)
    (ℓ : ℝ) (hlow : ∀ a : Fin m, |((lam + (Q).rhoU) ((i₀) (matrixDiagonalUnit m a))).re| ≤ ℓ)
    (k : Fin (n - s)) (hk : k.val < s) :
    |(centralSignSplitCoordinate hs hpos μ hμ hlen hform ν k).re / 2| + 1 / 2 ≤ ℓ := by
  obtain ⟨π, hπ, hX⟩ := centralOriginalInnerFineQuotient_character
    hs hpos μ hμ hlen hform J γ hγ ν u hu
  obtain ⟨πM, hπM, hχ⟩ := originalNativeOrdered_selected_parameter c (1 / 2) half_pos μ hμ
    (hc) (originalContentGrading_adapted n μ hμ) X lam hLam
  have hmix := centralFineLeviNativeMatrixFactor_character hs hpos μ hμ hlen hform J X
    (J.innerFineParameter ν) π hπ hX
    (centralOriginalFineLeviCartanChange_fixes_centre hs hpos μ hμ hlen hform) πM hπM
  obtain ⟨σ, hσ⟩ := matrixShifted_parameter_permutation m _ x hx _ _ πM hπM hmix hχ
  apply centralFineLevi_plane_bound_of_restoredMatrixRow hs hpos μ hμ hlen hform J ν ℓ _ k hk
  intro a
  obtain ⟨t, rfl⟩ := σ.surjective a
  have ht : J.innerFineParameter ν ((i) (matrixDiagonalUnit m (σ t))) =
      lam ((i₀) (matrixDiagonalUnit m t)) := hσ t
  have hrest : J.innerFineParameter ν + (G).rhoU =
      (G).lambda + ν.comp (J.splitProjection.comp (G).cartan.incl.toLinearMap) := by
    unfold OrdinaryInduction.SRV.InductionGeometry.innerFineParameter
    abel
  have hρ := centralNativeFullCartanEquiv_rhoU hs hpos μ hμ hlen hform ((i₀) (matrixDiagonalUnit m (σ t)))
  change (G).rhoU ((i) (matrixDiagonalUnit m (σ t))) =
    (Q).rhoU ((i₀) (matrixDiagonalUnit m (σ t))) at hρ
  have hhalf (a : Fin m) : (Q).rhoU ((i₀) (matrixDiagonalUnit m a)) =
      (n : ℂ) + 1 - (contentLevelDelta c (1 / 2) : ℂ) := by
    apply nativeMatrixHalfDensity <;> assumption
  have hρ' := (hhalf (σ t)).trans (hhalf t).symm
  rw [← hrest, LinearMap.add_apply, ht, hρ, hρ', ← LinearMap.add_apply]
  exact hlow t


/-- The bound on the signed half-content coordinates of the restored
intrinsic parameter bounds the exponent of each of the prescribed
discrete planes. The character is that of the stated inner quotient. -/
theorem centralFineLevi_plane_bound_of_half_content
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (γ : Representations.{0} J.cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ ((G).lambda - (G).rhoU))
    (ν : Module.Dual ℂ (G).splitSpace)
    (X : Representations.{0} (Q).leviPair) (x : X.V) (hx : x ≠ 0)
    (u : J.data.innerPrincipal γ ν ⟶ X) (hu : Function.Surjective (Representations.linearMap u))
    (lam : Module.Dual ℂ (Q).C.h) (hLam : (Q).HasLeviInfinitesimalCharacter X lam)
    (ℓ : ℝ)
    (hlow : ∀ a : Fin n, |c a| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr (lam + (Q).rhoU) a).re| ≤ ℓ)
    (k : Fin (n - s)) (hk : k.val < s) :
    |(centralSignSplitCoordinate hs hpos μ hμ hlen hform ν k).re / 2| + 1 / 2 ≤ ℓ := by
  apply centralFineLevi_plane_bound_of_nativeParameter hs hpos μ hμ hlen hform
    J γ hγ ν X x hx u hu lam hLam ℓ _ k hk
  intro a
  let v := (ord) a
  let t := (axes).symm (.inl v)
  have ht : |c t| = 1 / 2 := by
    rw [show t = _ from contentLocalProductAxes_inl c (1 / 2) half_pos v]
    exact (contentLocalFactorAxes c (1 / 2) half_pos v).property
  have he : (lam + (Q).rhoU) ((i₀) (matrixDiagonalUnit m a)) =
      (compactFactorSigns p q v : ℂ) * (originalNativeFullWeightBasis n).repr (lam + (Q).rhoU) t :=
    originalNativeOrdered_parameter_row_coordinates c (1 / 2) half_pos μ hμ
      (hc) (originalContentGrading_adapted n μ hμ) (lam + (Q).rhoU) a
  let Lrest : Module.Dual ℂ (originalNativeFullCartan n) := lam + (Q).rhoU
  rw [he]
  change |((compactFactorSigns p q v : ℂ) * (originalNativeFullWeightBasis n).repr Lrest t).re| ≤ ℓ
  have hsign : (compactFactorSigns p q v : ℂ) = 1 ∨ (compactFactorSigns p q v : ℂ) = -1 := by
    cases hv : finSumFinEquiv.symm v with
    | inl a => left; norm_num [compactFactorSigns, compactFactorSignedLevel, hv]
    | inr a => right; norm_num [compactFactorSigns, compactFactorSignedLevel, hv]
  rcases hsign with hsign | hsign
  · simpa only [hsign, one_mul] using (show |((originalNativeFullWeightBasis n).repr Lrest t).re| ≤ ℓ from hlow t ht)
  · simpa only [hsign, neg_one_mul, Complex.neg_re, abs_neg] using
      (show |((originalNativeFullWeightBasis n).repr Lrest t).re| ≤ ℓ from hlow t ht)


end ClassicalFPP.SectionFour
