import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCoarseAmbientBlockSpectrum
import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum

/-! The ambient absolute spectral gap on the actual selected unitary factor. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- An absolute gap about the central translation gives the signed gap
required by the unitary boundary theorems. -/
theorem unitary_translated_avoidsGap_of_absolute_spectrum {p q : ℕ}
    (d : UnitaryBlockDatum p q) (δ : ℝ) {ℓ h : ℝ}
    (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ ∨ h ≤ |x - δ|) :
    d.AvoidsGap (ℓ + δ) (h + δ) := by
  refine ⟨by linarith, fun x hx ↦ ?_⟩
  rcases hgap x hx with hx | hx
  · exact Or.inl (by have := (abs_le.mp hx).2; linarith)
  · by_cases hs : 0 ≤ x - δ
    · rw [abs_of_nonneg hs] at hx
      exact Or.inr (by linarith)
    · rw [abs_of_neg (lt_of_not_ge hs)] at hx
      exact Or.inl (by linarith)

/-- Signed coefficients of modulus one preserve the ambient absolute gap. -/
theorem unitary_spectrum_gap_of_signed_row {n m p q : ℕ}
    (d : UnitaryBlockDatum p q) (a : Fin m → ℝ)
    (ha : (List.ofFn a).Perm d.signedCoordinateList)
    (param : Fin n → ℂ) (index : Fin m → Fin n) (sign : Fin m → ℝ)
    (hsign : ∀ i, sign i * sign i = 1) (δ : ℝ)
    (hrow : ∀ i, (sign i : ℂ) * param (index i) = ((a i - δ : ℝ) : ℂ))
    {ℓ h : ℝ} (hgap : ∀ j, |(param j).re| ≤ ℓ ∨ h ≤ |(param j).re|) :
    ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ ∨ h ≤ |x - δ| := by
  intro x hx
  have hx' := ha.mem_iff.mpr ((UnitaryBlockDatum.mem_signedCoordinateList_iff d x).mpr hx)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx'
  have hr := congrArg Complex.re (hrow i)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  have hs : |sign i| = 1 := by
    calc
      _ = Real.sqrt (sign i * sign i) := by rw [← sq, Real.sqrt_sq_eq_abs]
      _ = 1 := by rw [hsign]; norm_num
  have he : |a i - δ| = |(param (index i)).re| := by rw [← hr, abs_mul, hs, one_mul]
  rw [he]
  exact hgap (index i)

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n) (coarseContentParabolic n μ hμ hc))
  (X : HC.{0} (splitSymplecticPresentation n).pair) (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "s" => signContentGrading (signedContent μ)
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "Z" => I.selectedLevi h23
local notation "Ψ" => (Z).parameter + (Q).rhoU
local notation "b" => originalNativeFullWeightBasis n
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "P₁" => originalGradedLeviPair m (s ∘ (axes).symm ∘ Sum.inl)
local notation "order" => contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ

/-- The actual factor of the same selected original representation
inherits the ambient absolute gap after the derived central translation. -/
theorem coarseSelectedFactor_absolute_spectral_gap
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : CoarseSelectedLeviFactors n μ hμ hc C X I h23)
    (F : UnitarySignatureContext (P₁) (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (hγ : F.conjugation = originalGradedLeviPairConjugation m (s ∘ (axes).symm ∘ Sum.inl))
    (hF : (contentLocalNativeUnitaryMatrixCoordinates s 1 zero_lt_one F hγ).RealizesBlockData)
    (d : UnitaryBlockDatum (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (hd : d.IsValid) (e : F.representation d ≅ S.Y)
    {ℓ h : ℝ} (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|) :
    ∀ x ∈ d.spectrum, |x - coarseUnitaryDelta s| ≤ ℓ ∨
      h ≤ |x - coarseUnitaryDelta s| := by
  letI : Nontrivial X.obj.V := hX.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  have hchar : (Q).C.centralCharacter (Ψ) = (Q).C.centralCharacter Λ := by
    ext z
    exact smul_left_injective ℂ hv (((Z).character_shift z v).symm.trans (hχ z v))
  have hspectrum := (originalNative_centralCharacter_real_absoluteSpectrum n μ hμ (Ψ) Λ hchar hΛ).2
  have hparam (i : Fin n) : |((b).repr (Ψ) i).re| ≤ ℓ ∨ h ≤ |((b).repr (Ψ) i).re| := by
    have hi : |((b).repr (Ψ) i).re| ∈ coordinateAbsoluteRealSpectrum (b) (Ψ) :=
      Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [hspectrum] at hi
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
    exact hj ▸ hgap j
  obtain ⟨a, ha, π, hπ⟩ := coarseSelectedFactor_signed_ambient_spectrum μ hμ hc C X I h23 S F hγ hF d hd e
  exact unitary_spectrum_gap_of_signed_row d a ha ((b).repr (Ψ))
    (fun i ↦ (axes).symm (.inl ((order) (π i))))
    (fun i ↦ compactFactorSigns p q ((order) (π i)))
    (fun i ↦ compactFactorSigns_square p q ((order) (π i))) (coarseUnitaryDelta s) hπ hparam

end ClassicalFPP.SectionFour
