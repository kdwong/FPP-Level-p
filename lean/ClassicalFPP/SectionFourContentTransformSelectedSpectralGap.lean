import ClassicalFPP.SectionFourAdaptedNativeBlockSpectrum
import ClassicalFPP.SectionFourContentTransformParameterShift
import ClassicalFPP.SectionFourContentTransformFactors
import ClassicalFPP.SectionFourContentTransformAmbientSpectrum
import ClassicalFPP.SectionFourCoarseSelectedSpectralGap

/-! The ambient spectral gap on an actual chosen transformed-content factor. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "t" => c ∘ (axes).symm ∘ Sum.inl
local notation "P₁" => originalGradedLeviPair m (t)
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "order" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "b" => originalNativeFullWeightBasis n
local notation "δ" => contentLevelDelta c a

/-- The actual twisted factor's signed block coordinates are the signed
ambient parameter coordinates plus the proved exterior-level translation. -/
theorem contentTransformFactor_signed_ambient_spectrum
    (Z : GKModule (Q).leviPair) (lam : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z lam)
    (Y : GKModule.{0} (P₁)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Y.V ⊗[ℂ] W →ₗ[ℂ] (pairCharacterTwist χ Z).V) (hT : Function.Injective T)
    (hLie : ∀ (x : originalRotationLeviLie m (t)) (y : Y.V) (w : W),
      T (Y.action x y ⊗ₜ[ℂ] w) =
        (pairCharacterTwist χ Z).action (contentLeviProductLieJoin c (axes) (x, 0))
          (T (y ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) (y : Y.V) (hy : y ≠ 0)
    (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = originalGradedLeviPairConjugation m (t))
    (hU : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (e : U.representation d ≅ Y) :
    ∃ row : Fin m → ℝ, (List.ofFn row).Perm d.signedCoordinateList ∧
      ∃ π : Equiv.Perm (Fin m), ∀ i,
        (compactFactorSigns p q ((order) (π i)) : ℂ) *
          (b).repr (lam + (Q).rhoU) ((axes).symm (.inl ((order) (π i)))) =
            ((row i - δ : ℝ) : ℂ) := by
  have htw := pairCharacterTwist_hasLeviInfinitesimalCharacter (Q) (χ) Z lam hZ
  obtain ⟨row, hrow, π, hπ⟩ := originalAdaptedNativeFactor_selected_block_spectrum c a ha μ hμ hs
    (originalContentTransform_adapted n μ hμ F hmono hodd)
    (pairCharacterTwist χ Z) _ htw Y T hT hLie w hw y hy U hγ hU d hd e
  refine ⟨row, hrow, π, fun i ↦ ?_⟩
  have hi := (contentTransformFullParameter_matrix_row n μ hμ F hmono hodd hs a ha lam (π i)).symm.trans (hπ i)
  push_cast
  exact eq_sub_of_add_eq hi

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalSymplecticCartanPair n) V)
  (I : BottomLayerInput (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs) X)
  (h23 : Theorem23Statement (originalSymplecticCartanPair n))
local notation "Z" => I.selectedLevi h23
local notation "Ψ" => (Z).parameter + (Q).rhoU
local notation "Factors" => ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs (C) X I h23 a ha

/-- The actual selected twisted factor has real infinitesimal character
before any choice of unitary block datum. The row is given in the native
height order; its central character acts through the standard matrix
coordinates of the original factor. -/
theorem contentTransformSelectedFactor_real_matrix_character
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : X.HasInfinitesimalCharacter ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : Factors) :
    ∃ (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie m))
      (row : Fin m → ℝ),
      IsMatrixLowerCartanProjection m π ∧
      HasInfinitesimalCharacter (S.Y.action.comp (contentLocalNativeFactorLieEquiv c a ha).symm.toLieHom)
        (matrixShiftedCartanCharacter m π (fun i ↦ (row i : ℂ))) ∧
      ∀ i, (row i : ℂ) = (compactFactorSigns p q (order i) : ℂ) *
        (b).repr (Ψ) ((axes).symm (.inl (order i))) + (δ : ℂ) := by
  let Z₁ := pairCharacterTwist χ (Z).inducing
  let hsep : ∀ (i : Fin m) (j : Fin (contentLocalComplementSet c a).card),
      c ((axes).symm (.inl i)) ≠ c ((axes).symm (.inr j)) :=
    fun i j hij ↦ contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs hij)
  let φ := compactLeviProductComplexHopfEquiv c (axes) hsep
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule
    («C» := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    («D» := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra m (t) ⊗[ℝ]
      compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card
        (c ∘ (axes).symm ∘ Sum.inr))) φ.toBialgHom.toCoalgHom
    Z₁.coaction
  let lam := (Z).parameter + pairCharacterCartanShift (Q) (χ)
  let E := contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
  let C₁ := contentLocalNativeOrderedCartan c a ha μ hμ
  let Λ₁ := productMatrixParameterRow (Q) m E C₁ rfl lam
  have hZ := pairCharacterTwist_hasLeviInfinitesimalCharacter (Q) (χ)
    (Z).inducing (Z).parameter (Z).character
  obtain ⟨π, hπ, hchar⟩ := originalNativeOrdered_selected_parameter c a ha μ hμ hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) Z₁ lam hZ
  let d := S.Y.action.comp (contentLocalNativeOrderedFactorLieEquiv c a ha μ hμ).symm.toLieHom
  letI : Nontrivial S.W.V := S.W_irreducible.1
  obtain ⟨w, hw⟩ := exists_ne (0 : S.W.V)
  have hY : HasInfinitesimalCharacter d (matrixShiftedCartanCharacter m π Λ₁) := by
    apply tensorFactor_hasInfinitesimalCharacter d
      (Z₁.action.comp (E.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) _)))
      S.E.toLinearMap S.E_bijective.1 ?_ w hw _ hchar
    intro A u v
    let x := (contentLocalNativeOrderedFactorLieEquiv c a ha μ hμ).symm A
    have hE : E (A, 0) = contentLeviProductLieJoin c axes (x, 0) := by
      change contentLeviProductLieJoin c axes
        ((contentLocalNativeFactorLieEquiv c a ha).symm (Matrix.reindexLieEquiv (order) A), 0) = _
      simp [x, contentLocalNativeOrderedFactorLieEquiv, LieEquiv.symm_trans]
    have he := S.E_lie x 0 u v
    change (S.E.toLinearMap (S.Y.action x u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] S.W.action 0 v) : Z₁.V) =
      Z₁.action (contentLeviProductLieJoin c axes (x, 0))
        (S.E.toLinearMap (u ⊗ₜ[ℂ] v)) at he
    simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] at he
    simp only [d, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieHom.inl_apply, hE]
    change S.E.toLinearMap (S.Y.action x u ⊗ₜ[ℂ] v) =
      Z₁.action (contentLeviProductLieJoin c axes (x, 0))
        (S.E.toLinearMap (u ⊗ₜ[ℂ] v))
    exact he
  have hΨ := (contentTransform_selected_real_absoluteSpectrum n μ hμ F hmono hodd hs
    X I h23 I.irreducible Λ hχ hΛ).1
  have hrow (i : Fin m) : Λ₁ i = (compactFactorSigns p q (order i) : ℂ) *
      (b).repr (Ψ) ((axes).symm (.inl (order i))) + (δ : ℂ) :=
    contentTransformFullParameter_matrix_row n μ hμ F hmono hodd hs a ha (Z).parameter i
  have him (i : Fin m) : (Λ₁ i).im = 0 := by
    rw [hrow, Complex.add_im, Complex.mul_im]
    simp [hΨ]
  let row := fun i ↦ (Λ₁ i).re
  have hreal (i : Fin m) : (row i : ℂ) = Λ₁ i := by
    apply Complex.ext
    · simp [row]
    · simp [him]
  refine ⟨π, row, hπ, ?_, fun i ↦ (hreal i).trans (hrow i)⟩
  have hstandard := matrix_hasInfinitesimalCharacter_reindex d _ hY (order).symm
  have hd : d.comp (Matrix.reindexLieEquiv (order).symm).toLieHom =
      S.Y.action.comp (contentLocalNativeFactorLieEquiv c a ha).symm.toLieHom := by
    ext A u
    change S.Y.action ((contentLocalNativeOrderedFactorLieEquiv c a ha μ hμ).symm
      (Matrix.reindexLieEquiv (order).symm A)) u =
        S.Y.action ((contentLocalNativeFactorLieEquiv c a ha).symm A) u
    simp [contentLocalNativeOrderedFactorLieEquiv, LieEquiv.symm_trans]
  rw [hd] at hstandard
  simpa only [hreal] using hstandard

/-- The genuine selected tensor isomorphism discharges every tensor
action and translated-character condition in the parameter comparison. -/
theorem contentTransformSelectedFactor_signed_ambient_spectrum
    (S : Factors) (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = originalGradedLeviPairConjugation m (t))
    (hU : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (e : U.representation d ≅ S.Y) :
    ∃ row : Fin m → ℝ, (List.ofFn row).Perm d.signedCoordinateList ∧
      ∃ π : Equiv.Perm (Fin m), ∀ i,
        (compactFactorSigns p q ((order) (π i)) : ℂ) *
          (b).repr (Ψ) ((axes).symm (.inl ((order) (π i)))) = ((row i - δ : ℝ) : ℂ) := by
  let hsep : ∀ (i : Fin m) (j : Fin (contentLocalComplementSet c a).card),
      c ((axes).symm (.inl i)) ≠ c ((axes).symm (.inr j)) :=
    fun i j hij ↦ contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs hij)
  let φ := compactLeviProductComplexHopfEquiv c (axes) hsep
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule
    («C» := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    («D» := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra m (t) ⊗[ℝ]
      compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card
        (c ∘ (axes).symm ∘ Sum.inr))) φ.toBialgHom.toCoalgHom
    (pairCharacterTwist χ (Z).inducing).coaction
  letI : Nontrivial S.Y.V := S.Y_irreducible.1
  letI : Nontrivial S.W.V := S.W_irreducible.1
  obtain ⟨y, hy⟩ := exists_ne (0 : S.Y.V)
  obtain ⟨w, hw⟩ := exists_ne (0 : S.W.V)
  have hLie (x : originalRotationLeviLie m (t)) (y : S.Y.V) (w : S.W.V) :
      S.E (S.Y.action x y ⊗ₜ[ℂ] w) =
        (pairCharacterTwist χ (Z).inducing).action (contentLeviProductLieJoin c (axes) (x, 0))
          (S.E (y ⊗ₜ[ℂ] w)) := by
    have he := S.E_lie x 0 y w
    change S.E (S.Y.action x y ⊗ₜ[ℂ] w + y ⊗ₜ[ℂ] S.W.action 0 w) =
      (pairCharacterTwist χ (Z).inducing).action (contentLeviProductLieJoin c (axes) (x, 0))
        (S.E (y ⊗ₜ[ℂ] w)) at he
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using he
  exact contentTransformFactor_signed_ambient_spectrum n μ hμ F hmono hodd hs a ha
    (Z).inducing (Z).parameter (Z).character S.Y S.E.toLinearMap S.E_bijective.1
    hLie w hw y hy U hγ hU d hd e

/-- The actual chosen factor of the same selected original module
inherits every absolute ambient gap about its exact central translation. -/
theorem contentTransformSelectedFactor_absolute_spectral_gap
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : X.HasInfinitesimalCharacter ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : Factors) (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = originalGradedLeviPairConjugation m (t))
    (hU : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (e : U.representation d ≅ S.Y)
    {ℓ h : ℝ} (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|) :
    ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ ∨ h ≤ |x - δ| := by
  have hspectrum := (contentTransform_selected_real_absoluteSpectrum n μ hμ F hmono hodd hs
    X I h23 I.irreducible Λ hχ hΛ).2
  have hparam (i : Fin n) : |((b).repr (Ψ) i).re| ≤ ℓ ∨ h ≤ |((b).repr (Ψ) i).re| := by
    have hi : |((b).repr (Ψ) i).re| ∈ coordinateAbsoluteRealSpectrum (b) (Ψ) :=
      Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [hspectrum] at hi
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
    exact hj ▸ hgap j
  obtain ⟨row, hrow, π, hπ⟩ := contentTransformSelectedFactor_signed_ambient_spectrum
    n μ hμ F hmono hodd hs a ha X I h23 S U hγ hU d hd e
  exact unitary_spectrum_gap_of_signed_row d row hrow ((b).repr (Ψ))
    (fun i ↦ (axes).symm (.inl ((order) (π i))))
    (fun i ↦ compactFactorSigns p q ((order) (π i)))
    (fun i ↦ compactFactorSigns_square p q ((order) (π i))) (δ) hπ hparam

/-- The signed unitary gap is translated by the actual chosen-level
constant, with no assumed local parameter identification. -/
theorem contentTransformSelectedFactor_avoidsGap
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : X.HasInfinitesimalCharacter ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((b).repr Λ i).im = 0)
    (S : Factors) (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = originalGradedLeviPairConjugation m (t))
    (hU : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (e : U.representation d ≅ S.Y)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((b).repr Λ i).re| ≤ ℓ ∨ h ≤ |((b).repr Λ i).re|) :
    d.AvoidsGap (ℓ + δ) (h + δ) :=
  unitary_translated_avoidsGap_of_absolute_spectrum d (δ) hℓ hwidth
    (contentTransformSelectedFactor_absolute_spectral_gap n μ hμ F hmono hodd hs a ha
      X I h23 Λ hχ hΛ S U hγ hU d hd e hgap)

end ClassicalFPP.SectionFour
