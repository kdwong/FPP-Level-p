import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCoarseFullParameterShift
import ClassicalFPP.SectionFourOriginalNativeBlockSpectrum
import ClassicalFPP.SectionFourCoarseFactors

/-! The actual unitary block spectrum after removing the common central translation. -/

noncomputable section
open Langlands.HarishChandra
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

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "s" => signContentGrading (signedContent μ)
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "t" => s ∘ (axes).symm ∘ Sum.inl
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "P₁" => originalGradedLeviPair m (t)
local notation "χ" => coarseDeterminantCharacter n (signedContent μ)
local notation "order" => contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ

/-- The full signed spectrum of the actual unitary factor, translated by
the exact common constant, is the corresponding signed ambient parameter
row. The actual pair-character shift and Cartan coordinates are derived. -/
theorem coarseFactor_signed_ambient_spectrum
    (Z : Representations (Q).leviPair) (lam : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z lam)
    (Y : Representations.{0} (P₁)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Y.V ⊗[ℂ] W →ₗ[ℂ] (pairCharacterTwist χ Z).V) (hT : Function.Injective T)
    (hLie : ∀ (x : originalRotationLeviLie m (t)) (y : Y.V) (w : W),
      T (Y.action x y ⊗ₜ[ℂ] w) =
        (pairCharacterTwist χ Z).action (contentLeviProductLieJoin s (axes) (x, 0))
          (T (y ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) (y : Y.V) (hy : y ≠ 0)
    (F : UnitarySignatureContext (P₁) (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (hγ : F.conjugation = originalGradedLeviPairConjugation m (t))
    (hF : (contentLocalNativeUnitaryMatrixCoordinates s 1 zero_lt_one F hγ).RealizesBlockData)
    (d : UnitaryBlockDatum (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (hd : d.IsValid) (e : F.representation d ≅ Y) :
    ∃ a : Fin m → ℝ, (List.ofFn a).Perm d.signedCoordinateList ∧
      ∃ π : Equiv.Perm (Fin m), ∀ i,
        ((compactFactorSigns p q ((order) (π i)) : ℝ) : ℂ) *
          (originalNativeFullWeightBasis n).repr (lam + (Q).rhoU)
            ((axes).symm (.inl ((order) (π i)))) =
              ((a i - coarseUnitaryDelta s : ℝ) : ℂ) := by
  have htw := pairCharacterTwist_hasLeviInfinitesimalCharacter (Q) (χ) Z lam hZ
  obtain ⟨a, ha, π, hπ⟩ := originalNativeFactor_selected_block_spectrum μ hμ hc
    (pairCharacterTwist χ Z) _ htw Y T hT hLie w hw y hy F hγ hF d hd e
  refine ⟨a, ha, π, fun i ↦ ?_⟩
  have hi := (coarseFullParameter_matrix_row n μ hμ hc lam (π i)).symm.trans (hπ i)
  push_cast
  exact eq_sub_of_add_eq hi

variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (coarseContentParabolic n μ hμ hc))
  (X : HC.{0} (splitSymplecticPresentation n).pair) (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "Z" => I.selectedLevi h23

/-- The parameter comparison for the actual selected Levi and its
constructed tensor factors. No tensor intertwining or shifted-character
premise is retained. -/
theorem coarseSelectedFactor_signed_ambient_spectrum
    (S : CoarseSelectedLeviFactors n μ hμ hc C X I h23)
    (F : UnitarySignatureContext (P₁) (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (hγ : F.conjugation = originalGradedLeviPairConjugation m (t))
    (hF : (contentLocalNativeUnitaryMatrixCoordinates s 1 zero_lt_one F hγ).RealizesBlockData)
    (d : UnitaryBlockDatum (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (hd : d.IsValid) (e : F.representation d ≅ S.Y) :
    ∃ a : Fin m → ℝ, (List.ofFn a).Perm d.signedCoordinateList ∧
      ∃ π : Equiv.Perm (Fin m), ∀ i,
        ((compactFactorSigns p q ((order) (π i)) : ℝ) : ℂ) *
          (originalNativeFullWeightBasis n).repr ((Z).parameter + (Q).rhoU)
            ((axes).symm (.inl ((order) (π i)))) =
              ((a i - coarseUnitaryDelta s : ℝ) : ℂ) := by
  let hsep : ∀ (i : Fin m) (j : Fin (contentLocalComplementSet s 1).card),
      s ((axes).symm (.inl i)) ≠ s ((axes).symm (.inr j)) :=
    fun i j hij ↦ contentLocalProductAxes_abs_disjoint s 1 zero_lt_one i j (congrArg abs hij)
  let φ := compactLeviProductComplexHopfEquiv s (axes) hsep
  let B₀ := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra m (t) ⊗[ℝ]
    compactLeviCoordinateAlgebra (contentLocalComplementSet s 1).card
      (s ∘ (axes).symm ∘ Sum.inr))
  let Z₀ := pairCharacterTwist χ (Z).inducing
  letI : TauCeti.Comodule ℂ B₀ (S.Y.V ⊗[ℂ] S.W.V) :=
    productRationalTensor S.Y.coaction S.W.coaction
  let d₀ := corestrictRationalComodule
    («C» := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s)
    («D» := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra m (t) ⊗[ℝ]
      compactLeviCoordinateAlgebra (contentLocalComplementSet s 1).card
        (s ∘ (axes).symm ∘ Sum.inr))) φ.toBialgHom.toCoalgHom Z₀.coaction
  letI : TauCeti.Comodule ℂ B₀ Z₀.V := d₀
  letI : Nontrivial S.Y.V := S.Y_irreducible.1
  letI : Nontrivial S.W.V := S.W_irreducible.1
  obtain ⟨y, hy⟩ := exists_ne (0 : S.Y.V)
  obtain ⟨w, hw⟩ := exists_ne (0 : S.W.V)
  have hLie (x : originalRotationLeviLie m (t)) (y : S.Y.V) (w : S.W.V) :
      S.E (S.Y.action x y ⊗ₜ[ℂ] w) =
        (pairCharacterTwist χ (Z).inducing).action (contentLeviProductLieJoin s (axes) (x, 0))
          (S.E (y ⊗ₜ[ℂ] w)) := by
    have he := S.E_lie x 0 y w
    change S.E (S.Y.action x y ⊗ₜ[ℂ] w + y ⊗ₜ[ℂ] S.W.action 0 w) =
      (pairCharacterTwist χ (Z).inducing).action (contentLeviProductLieJoin s (axes) (x, 0))
        (S.E (y ⊗ₜ[ℂ] w)) at he
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using he
  let E₀ : TauCeti.Comodule.Hom ℂ B₀ (S.Y.V ⊗[ℂ] S.W.V) Z₀.V := S.E
  exact coarseFactor_signed_ambient_spectrum μ hμ hc (Z).inducing (Z).parameter (Z).character
    S.Y E₀.toLinearMap S.E_bijective.1 hLie w hw y hy F hγ hF d hd e

end ClassicalFPP.SectionFour
