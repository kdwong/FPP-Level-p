import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInnerMatrixHeight
import ClassicalFPP.OrdinaryInnerMatrixFactorCharacter
import ClassicalFPP.OrdinaryInnerHalfDensity
import ClassicalFPP.SectionFourCentralCartanChangeLevi
import ClassicalFPP.SectionFourMatrixCharacterReindex
import ClassicalFPP.SectionFourOriginalNativeParameterCoordinates
import ClassicalFPP.SectionFourOrdinaryFactorExponents

/-! The actual folded diagonal and height order on the central plane factor. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem unpermute_factor_character {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Matrix (Fin d) (Fin d) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
      (Matrix (Fin d) (Fin d) ℂ)) →ₐ[ℂ] ℂ)
    (σ : Equiv.Perm (Fin d))
    (hχ : HasInfinitesimalCharacter (ρ.comp (Matrix.reindexLieEquiv σ).toLieHom) χ) :
    HasInfinitesimalCharacter ρ χ := by
  have h := matrix_hasInfinitesimalCharacter_reindex _ _ hχ σ.symm
  have e : (ρ.comp (Matrix.reindexLieEquiv σ).toLieHom).comp
      (Matrix.reindexLieEquiv σ.symm).toLieHom = ρ :=
    LieHom.ext fun A ↦ congrArg ρ ((Matrix.reindexLieEquiv σ).apply_symm_apply A)
  exact e ▸ h

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem half_pos : (0 : ℝ) < 1 / 2 := by norm_num

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "γ" => signedContent μ
local notation "p" => (contentLevelIndexSet γ (1 / 2)).card
local notation "q" => (contentLevelIndexSet γ (-(1 / 2 : ℝ))).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes γ (1 / 2) half_pos
local notation "S" => originalRotationLeviLie (contentLocalComplementSet γ (1 / 2)).card
  (γ ∘ (axes).symm ∘ Sum.inr)
local notation "ord" => contentLocalNativeHeightOrder γ (1 / 2) half_pos μ hμ
local notation "φ" => centralNativeFullCartanEquiv s hs
local notation "E" => centralOriginalFineLeviCartanChange hs hpos μ hμ hlen hform
local notation "e₀" => contentLocalNativeOrderedProductLieEquiv γ (1 / 2) half_pos μ hμ
local notation "r₀" => contentLocalNativeOrderedCartan γ (1 / 2) half_pos μ hμ
local notation "j₀" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "jμ" => LieSubalgebra.inclusion (G).cartan_le_levi
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "M" => Matrix (Fin m) (Fin m) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "f" => LieHom.inl ℂ M S

/-- The diagonal section in the mixed Cartan is the transport of the
section of the same native matrix factor, including its scalar line. -/
def centralFineLeviMixedMatrixSection : matrixDiagonalLie m →ₗ⁅ℂ⁆ (G).cartan :=
  (φ).toLieHom.comp (productMatrixCartanInclusion Q m (e₀) (r₀) rfl)

/-- The actual matrix factor at content one half, expressed in the
mixed Cartan realization of the original fine Levi. -/
def centralFineLeviMixedMatrixFactor :
    (Matrix (Fin m) (Fin m) ℂ × S) ≃ₗ⁅ℂ⁆ (Q).l := (e₀).trans (E)

/-- The projection of the mixed Cartan to that same diagonal matrix factor. -/
def centralFineLeviMixedMatrixCartan : (G).cartan →ₗ⁅ℂ⁆ matrixDiagonalLie m :=
  (r₀).comp (φ).symm.toLieHom

local notation "e" => centralFineLeviMixedMatrixFactor hs hpos μ hμ hlen hform
local notation "r" => centralFineLeviMixedMatrixCartan hs hpos μ hμ hlen hform
local notation "sec" => centralFineLeviMixedMatrixSection hs hpos μ hμ hlen hform

theorem centralFineLeviMixedMatrixSection_square :
    (jμ).comp (sec) = ((e).toLieHom.comp (f)).comp (matrixDiagonalLie m).incl := by
  apply LieHom.ext
  intro H
  let H₀ := productMatrixCartanInclusion Q m (e₀) (r₀) rfl H
  have h₀ : (j₀) H₀ = (e₀) (H.val, 0) :=
    DFunLike.congr_fun (productMatrixCartanInclusion_square Q m (e₀) (r₀) rfl) H
  have h := DFunLike.congr_fun
    (centralOriginalFineLeviCartanChange_cartan hs hpos μ hμ hlen hform) H₀
  change (E) ((j₀) H₀) = (jμ) ((φ) H₀) at h
  change (jμ) ((φ) H₀) = (E) ((e₀) (H.val, 0))
  exact h.symm.trans (congrArg (E) h₀)

/-- A diagonal unit of the mixed matrix factor is supported on the
corresponding original axis, with the sign of its content. -/
theorem centralFineLeviMixedMatrixSection_coordinates (a : Fin m) :
    centralCommonCartanCoordinates s hs ((sec) (matrixDiagonalUnit m a)) =
      Pi.single ((axes).symm (.inl ((ord) a))) (((compactFactorSigns p q ((ord) a) : ℝ) : ℂ)) := by
  let H₀ := productMatrixCartanInclusion Q m (e₀) (r₀) rfl (matrixDiagonalUnit m a)
  have hn : originalNativeFullCartanCoordinates n H₀ = _ :=
    originalNativeOrderedCartanSection_coordinates γ (1 / 2) half_pos μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform) (originalContentGrading_adapted n μ hμ) a
  have he := centralNativeFullCartanEquiv_coordinates s hs H₀
  rw [← hn]
  funext k
  change centralCommonCartanCoordinates s hs ((φ) H₀) k = _
  rw [centralCommonCartanCoordinates_apply]
  exact congrArg (fun X : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ X.val (.inl k) (.inl k)) he

/-- An absolute bound on the restored matrix row bounds the continuous
exponent of every prescribed discrete plane. The two axes of each plane
occur in this same matrix factor. -/
theorem centralFineLevi_plane_bound_of_restoredMatrixRow
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (ℓ : ℝ)
    (hrow : ∀ a : Fin m, |(((G).lambda + ν.comp
      (J.splitProjection.comp (G).cartan.incl.toLinearMap)) ((sec) (matrixDiagonalUnit m a))).re| ≤ ℓ)
    (k : Fin (n - s)) (hk : k.val < s) :
    |(centralSignSplitCoordinate hs hpos μ hμ hlen hform ν k).re / 2| + 1 / 2 ≤ ℓ := by
  let Λ := (G).lambda + ν.comp (J.splitProjection.comp (G).cartan.incl.toLinearMap)
  let z := centralCommonCartanCoordinates s hs
  have haxis (l : Fin n) (hl : |γ l| = 1 / 2) : |(Λ (z.symm (Pi.single l 1))).re| ≤ ℓ := by
    obtain ⟨j, rfl⟩ := (axes).symm.surjective l
    cases j with
    | inr j => exact ((contentLocalProductAxes_complement γ (1 / 2) half_pos j) hl).elim
    | inl j =>
      let a := (ord).symm j
      let ε := compactFactorSigns p q j
      have hε : |ε| = 1 := by
        have he := compactFactorSigns_square p q j
        rw [← abs_mul_abs_self] at he
        nlinarith [abs_nonneg ε]
      have he := centralFineLeviMixedMatrixSection_coordinates hs hpos μ hμ hlen hform a
      change z ((sec) (matrixDiagonalUnit m a)) = _ at he
      rw [show (ord) a = j from (ord).apply_symm_apply j] at he
      have hH : (sec) (matrixDiagonalUnit m a) = (ε : ℂ) • (z.symm (Pi.single ((axes).symm (.inl j)) 1)) := by
        apply z.injective
        rw [he, map_smul, z.apply_symm_apply]
        ext l
        by_cases hl : l = (axes).symm (.inl j) <;> simp [hl, ε]
      have h := hrow a
      change |(Λ ((sec) (matrixDiagonalUnit m a))).re| ≤ ℓ at h
      rwa [hH, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, abs_mul, hε, one_mul] at h
  let a := centralSplitAxisRepresentative s k
  let t := (centralSignSplitCoordinate hs hpos μ hμ hlen hform ν k).re / 2
  have ha : a.val < s := hk
  have hc : γ a = 1 / 2 := by rw [central_normal_signedContent μ hlen hform, if_pos ha]
  have hcr : γ a.rev = -(1 / 2 : ℝ) := by
    rw [central_normal_signedContent μ hlen hform]
    have hrev : n - s ≤ a.rev.val := by simp only [Fin.val_rev]; omega
    rw [if_neg (by omega), if_neg (by omega)]
    norm_num
  have hp := haxis a (by rw [hc]; norm_num)
  have hm := haxis a.rev (by rw [hcr]; norm_num)
  obtain ⟨h₁, h₂⟩ := (centralOrdinaryPlane_parameter_coordinates hs hpos μ hμ hlen hform J ν k hk).2
  change (Λ (z.symm (Pi.single a 1))).re = t + 1 / 2 at h₁
  change (Λ (z.symm (Pi.single a.rev 1))).re = t - 1 / 2 at h₂
  rw [h₁] at hp
  rw [h₂] at hm
  change |t| + 1 / 2 ≤ ℓ
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact (le_abs_self (t + 1 / 2)).trans hp
  · rw [abs_of_nonpos ht]
    linarith [neg_le_abs (t - 1 / 2)]

theorem centralFineLeviMixedMatrixCartan_projection (H : (G).cartan) :
    ((e).symm ((jμ) H)).1 = (r H).val := by
  have h := DFunLike.congr_fun
    (centralOriginalFineLeviCartanChange_cartan hs hpos μ hμ hlen hform) ((φ).symm H)
  change E (j₀ ((φ).symm H)) = jμ (φ ((φ).symm H)) at h
  rw [(φ).apply_symm_apply] at h
  change ((e₀).symm ((E).symm (jμ H))).1 = (r₀ ((φ).symm H)).val
  rw [← h, (E).symm_apply_apply]
  rfl

/-- The entries of the actual matrix Cartan are the signed mixed
coordinates on the axes at content one half. -/
theorem centralFineLeviMixedMatrixCartan_diagonal (H : (G).cartan) :
    (r H).val = Matrix.diagonal (fun i : Fin m ↦
      ((compactFactorSigns p q (ord i) : ℝ) : ℂ) *
        centralCommonCartanCoordinates s hs H ((axes).symm (.inl (ord i)))) := by
  let H₀ := (φ).symm H
  have he := centralNativeFullCartanEquiv_coordinates s hs H₀
  have hH : φ H₀ = H := (φ).apply_symm_apply H
  rw [hH] at he
  have hcoord (k : Fin n) :
      originalNativeFullCartanCoordinates n H₀ k =
        centralCommonCartanCoordinates s hs H k := by
    rw [centralCommonCartanCoordinates_apply]
    exact (congrArg (fun X : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ X.val (.inl k) (.inl k)) he).symm
  change contentLocalNativeOrderedProjection γ (1 / 2) half_pos μ hμ
    ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n γ)) H₀) = _
  rw [contentLocalNativeOrderedProjection_eq, contentLocalNativeFactorProjection_fullCartan]
  ext i k
  change Matrix.diagonal (fun a : Fin m ↦ ((compactFactorSigns p q a : ℝ) : ℂ) *
    originalNativeFullCartanCoordinates n H₀ ((axes).symm (.inl a))) (ord i) (ord k) =
    Matrix.diagonal _ i k
  by_cases hik : i = k
  · subst k
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hcoord]
  · rw [Matrix.diagonal_apply_ne _ (fun h ↦ hik ((ord).injective h)),
      Matrix.diagonal_apply_ne _ hik]

/-- The actual ordinary grading in the plane factor has real, distinct
heights, and one can order the same matrix axes increasingly. -/
theorem centralFineLeviMixedMatrixOrder_exists
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) :
    ∃ v : Fin m → ℝ, ∃ σ : Equiv.Perm (Fin m), StrictMono (v ∘ σ) ∧
      (r J.ordinaryGrading).val = Matrix.diagonal (fun i ↦ (v i : ℂ)) := by
  obtain ⟨x, hx⟩ := centralOrdinaryGrading_exists_realSplit hs hpos μ hμ hlen hform J
  let v : Fin m → ℝ := fun i ↦
    compactFactorSigns p q (ord i) * x.val ((axes).symm (.inl (ord i)))
  have hcoord (k : Fin n) :
      centralCommonCartanCoordinates s hs J.ordinaryGrading k = (x.val k : ℂ) := by
    rw [centralCommonCartanCoordinates_apply, hx, centralCommonCoordinates_realSplit,
      Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
  have hY : (r J.ordinaryGrading).val = Matrix.diagonal (fun i ↦ (v i : ℂ)) := by
    rw [centralFineLeviMixedMatrixCartan_diagonal hs hpos μ hμ hlen hform]
    congr 1
    funext i
    rw [hcoord, show (v i : ℂ) = _ from Complex.ofReal_mul _ _]
  have hv := J.innerMatrixFactor_height_injective m (e) (r)
    (centralFineLeviMixedMatrixCartan_projection hs hpos μ hμ hlen hform) v hY
  obtain ⟨σ, hσ⟩ := exists_heightOrderPermutation v hv
  exact ⟨v, σ, hσ, hY⟩

/-- The character on the original matrix factor is obtained from the
unshifted inner parameter on the mixed diagonal section. The inner
half-density cancels the half-sum after ordering by the ordinary grading.
Permuting the shifted row and undoing the Cartan change preserve the
character on the entire original matrix enveloping centre. -/
theorem centralFineLeviNativeMatrixFactor_character
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (X : Representations.{0} (Q).leviPair) (ψ : Module.Dual ℂ (G).cartan)
    (π : Subalgebra.center ℂ (U (Q).l) →ₐ[ℂ] U (G).cartan)
    (hπ : ∀ z, z.val - TauCeti.UniversalEnvelopingAlgebra.map ℂ (jμ) (π z) ∈
      J.innerRadicalRightIdeal)
    (hX : HasInfinitesimalCharacter X.action ((cartanEnvelopingEvaluation
      (ψ + (1 / 2 : ℂ) • ∑ β ∈ J.innerRadicalRoots, β.1.toLinear)).comp π))
    (hcentre : ∀ z : Subalgebra.center ℂ (U (Q).l),
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (E).toLieHom z.val = z.val)
    (πM : Subalgebra.center ℂ (U M) →ₐ[ℂ] U (matrixDiagonalLie m))
    (hπM : IsMatrixLowerCartanProjection m πM) :
    HasInfinitesimalCharacter (X.action.comp ((e₀).toLieHom.comp (f)))
      (matrixShiftedCartanCharacter m πM (fun a ↦ ψ ((sec) (matrixDiagonalUnit m a)))) := by
  obtain ⟨v, σ, hv, hY⟩ := centralFineLeviMixedMatrixOrder_exists hs hpos μ hμ hlen hform J
  let L : M ≃ₗ⁅ℂ⁆ M := Matrix.reindexLieEquiv σ
  let Dσ := matrixDiagonalReindexLieEquiv m σ
  let Pσ : (M × S) ≃ₗ⁅ℂ⁆ (M × S) :=
    { __ := L.toLinearEquiv.prodCongr (LinearEquiv.refl ℂ S)
      map_lie' := fun {A B} ↦ Prod.ext (L.map_lie A.1 B.1) rfl }
  let eσ := Pσ.trans (e)
  let rσ := Dσ.symm.toLieHom.comp (r)
  let iσ := (sec).comp Dσ.toLieHom
  have hrσ (H : (G).cartan) : (eσ.symm ((jμ) H)).1 = (rσ H).val := by
    change L.symm (((e).symm ((jμ) H)).1) = L.symm (r H).val
    exact congrArg L.symm (centralFineLeviMixedMatrixCartan_projection hs hpos μ hμ hlen hform H)
  have hYσ : (rσ J.ordinaryGrading).val = Matrix.diagonal (fun a ↦ (v (σ a) : ℂ)) := by
    change L.symm (r J.ordinaryGrading).val = _
    rw [hY]
    ext a b
    change Matrix.diagonal (fun i : Fin m ↦ (v i : ℂ)) (σ a) (σ b) =
      Matrix.diagonal (fun i : Fin m ↦ (v (σ i) : ℂ)) a b
    by_cases hab : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ (fun h ↦ hab (σ.injective h)), Matrix.diagonal_apply_ne _ hab]
  have hiσ : (jμ).comp iσ = (eσ.toLieHom.comp (f)).comp (matrixDiagonalLie m).incl := by
    apply LieHom.ext
    intro H
    exact DFunLike.congr_fun
      (centralFineLeviMixedMatrixSection_square hs hpos μ hμ hlen hform) (Dσ H)
  obtain ⟨hNi, hNr⟩ := J.innerRadical_matrixFactor_positive m eσ rσ hrσ (v ∘ σ) hv hYσ
  let η := ψ + (1 / 2 : ℂ) • ∑ β ∈ J.innerRadicalRoots, β.1.toLinear
  have hsigma := J.innerCartanCharacter_matrixFactor m eσ iσ hiσ hNi πM hπM π hπ X η hX
  let row := fun a ↦ ψ ((sec) (matrixDiagonalUnit m a))
  have hunit (a : Fin m) : Dσ (matrixDiagonalUnit m a) = matrixDiagonalUnit m (σ a) := by
    apply Subtype.ext
    change L (matrixDiagonalUnit m a).val = (matrixDiagonalUnit m (σ a)).val
    simp only [matrixDiagonalUnit_coe, L, Matrix.reindexLieEquiv_apply, Matrix.reindex_apply,
      Matrix.submatrix_single_equiv, Equiv.symm_symm]
  have hrow : (fun a ↦ η (iσ (matrixDiagonalUnit m a))) =
      fun a ↦ (row ∘ σ) a - matrixStandardRho m a := by
    funext a
    have hh := J.innerHalfDensity_matrixFactor m eσ iσ hiσ hNi hNr (matrixDiagonalUnit m a)
    rw [J.inner_halfDensity_cartan, matrixRowWeight_diagonalUnit] at hh
    change (1 / 2 : ℂ) * (∑ β ∈ J.innerRadicalRoots,
      (β.1.toLinear : Module.Dual ℂ (G).cartan) (iσ (matrixDiagonalUnit m a))) =
        -matrixStandardRho m a at hh
    simp only [η, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    rw [hh]
    change ψ ((sec) (Dσ (matrixDiagonalUnit m a))) + -matrixStandardRho m a = _
    simp only [hunit, row, Function.comp_apply, sub_eq_add_neg]
  rw [hrow] at hsigma
  change HasInfinitesimalCharacter (X.action.comp (eσ.toLieHom.comp (f)))
    (matrixShiftedCartanCharacter m πM (row ∘ σ)) at hsigma
  rw [← matrixShiftedCartanCharacter_permutation m πM hπM row σ] at hsigma
  have hmix := unpermute_factor_character
    ((X.action.comp (E).toLieHom).comp ((e₀).toLieHom.comp (f)))
    (matrixShiftedCartanCharacter m πM row) σ hsigma
  let χ := (cartanEnvelopingEvaluation η).comp π
  have hE : χ.comp (envelopingCenterMapOfLieEquiv (E)) = χ := by
    ext z
    exact congrArg χ (Subtype.ext (hcentre z))
  -- Both restrictions have the same centre action because the change of
  -- Cartan fixes the complete centre of the original fine Levi.
  have hχ := hX.comp_lieEquiv (E)
  change HasInfinitesimalCharacter (X.action.comp (E).toLieHom)
    (χ.comp (envelopingCenterMapOfLieEquiv (E))) at hχ
  rw [hE] at hχ
  have h₁ := parabolicProductFirst_hasInfinitesimalCharacter Q m (e₀) _ χ hχ
  have h₂ := parabolicProductFirst_hasInfinitesimalCharacter Q m (e₀) _ χ hX
  intro z w
  exact (h₂ z w).trans ((h₁ z w).symm.trans (hmix z w))

end ClassicalFPP.SectionFour
