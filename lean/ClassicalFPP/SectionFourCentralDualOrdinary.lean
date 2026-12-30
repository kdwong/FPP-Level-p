import AlgebraicFPP.Symplectic.DualOrdinaryTransport

/-! The split parabolic and the mixed frame under sign reversal. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance dualOrdinaryRealKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance dualOrdinaryComplexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {r : ℕ}
local notation "A" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
local notation "P₀" => originalSymplecticCartanPair r
local notation "P" => (P₀).pairCoordinates
local notation "Φ" => centralDualCompactCoordinate r
local notation "J" => centralDualLie r
local notation "F" => centralDualFunctor r

section SplitLines

local notation "Q" => zeroSplitParabolic r
local notation "N" => zeroOrdinaryNormalizedData r
local notation "σ" => zeroSignRestriction r
local notation "γ" => zeroSignCartanPair r
local notation "B" => ZeroSignCoordinateAlgebra r

private theorem centralDual_splitParabolic_mem {z : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ}
    (hz : z ∈ Q) : J z ∈ Q := by
  rw [zeroSplitParabolic_mem r] at hz ⊢
  rw [centralDualLie_matrix, centralDualMatrix_blocks]
  intro i j hij
  have h := hz i j hij
  cases i <;> cases j
  · exact h
  · exact (congrArg Neg.neg h).trans neg_zero
  · exact (congrArg Neg.neg h).trans neg_zero
  · exact h

/-- The real sign involution preserves the original minimal split
parabolic and all its finite compact inducing characters. -/
def centralDual_splitParabolicEquiv : Q ≃ₗ⁅ℂ⁆ Q where
  toFun x := ⟨J x.val, centralDual_splitParabolic_mem x.property⟩
  invFun x := ⟨J x.val, centralDual_splitParabolic_mem x.property⟩
  left_inv x := Subtype.ext (centralDualLie_involutive r x.val)
  right_inv x := Subtype.ext (centralDualLie_involutive r x.val)
  map_add' x y := Subtype.ext (map_add J x.val y.val)
  map_smul' z x := Subtype.ext (map_smul J z x.val)
  map_lie' {x y} := Subtype.ext (LieEquiv.map_lie J x.val y.val)

private theorem centralDual_zeroSignRestriction :
    (σ).comp (Φ).toBialgHom = σ := by
  have h : (σ).toAlgHom.comp (Φ).toAlgEquiv.toAlgHom = (σ).toAlgHom := by
    apply compactComplexCoordinate_ext r
    change ((compactComplexDefiningMatrix r).map Φ).map (σ) =
      (compactComplexDefiningMatrix r).map (σ)
    rw [centralDualCompactCoordinate_matrix, centralDualMatrix_map]
    change centralDualMatrix r ((compactComplexDefiningMatrix r).map (zeroSignRestrictionAlgHom r)) =
      (compactComplexDefiningMatrix r).map (zeroSignRestrictionAlgHom r)
    rw [zeroSignRestrictionAlgHom_matrix, zeroSignMatrix_diagonal, centralDualMatrix_diagonal]
  exact DFunLike.ext _ _ (AlgHom.congr_fun h)

theorem centralDual_splitProjection (x : Q) :
    zeroSplitProjection r (centralDual_splitParabolicEquiv x) = zeroSplitProjection r x := by
  funext i
  change (symplecticComplexification (J x.val)).val (.inl i) (.inl i) =
    (symplecticComplexification x.val).val (.inl i) (.inl i)
  rw [centralDualLie_matrix, centralDualMatrix_blocks] <;> rfl

/-- On the line-only principal series the ordinary split character,
compact signs, and half-density are all retained. This assertion
compares the original principal series at the very same parameter. -/
theorem centralDual_zeroPrincipal_prescribedQuotient (Z : Representations.{0} (γ))
    (ν : Module.Dual ℂ (Fin r → ℂ)) :
    OrdinaryTransportQuotient P (Φ).toBialgHom (J).toLieHom
      (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
      (P₀).preservesBracket (N) (N) (zeroSplitParameterCharacter r ν) (zeroSplitParameterCharacter r ν) Z := by
  exact ordinary_preserved_character P (Φ).toBialgHom (J)
    (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (compactCoordinateAlgebraicPointsSeparate r)
    (centralDualCompactCoordinate_involutive r) (centralDualLie_involutive r) (P₀).preservesBracket
    (N) (zeroSplitParameterCharacter r ν) Z centralDual_splitParabolicEquiv (fun _ ↦ rfl)
    (centralDual_zeroSignRestriction (r := r)) (fun _ ↦ rfl)
    (fun x ↦ congrArg ν (centralDual_splitProjection x))

end SplitLines

section MixedFrame

/-- In the mixed frame use the same dual orientation followed by the
inner automorphism of the central compact point. This representative
fixes the actual mixed split Cartan pointwise. -/
def centralDualMixedLie (r : ℕ) :
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) ≃ₗ⁅ℂ⁆
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  (centralDualLie r).trans (complexificationLieEquiv (originalSymplecticCartanPair r).theta)

theorem centralDualMixedLie_split (s : ℕ) (hs : 2 * s ≤ r) (d : centralSplitFunctions s hs) :
    centralDualMixedLie r ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) =
      (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d := by
  let X := centralRealSplitLinear s hs d
  have hdual : centralDualRealLie r X = -X := by
    apply Subtype.ext
    rw [centralDualRealLie_matrix]
    change centralDualMatrix r
      (RealMixedCartan.splitElement (centralPairedMatrix s hs) (Matrix.diagonal d.val)) = _
    rw [centralDualMatrix_blocks]
    let T := Matrix.diagonal d.val * centralPairedMatrix s hs
    change Matrix.fromBlocks 0 (-T) (-T) 0 = -Matrix.fromBlocks 0 T T 0
    rw [Matrix.fromBlocks_neg, neg_zero]
  have hθ : (originalSymplecticCartanPair r).theta X = -X := by
    apply Subtype.ext
    change -(centralRealSplitLinear s hs d).val.transpose = -(centralRealSplitLinear s hs d).val
    rw [centralRealSplitLinear_transpose s hs d]
  change centralDualMixedLie r ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] X
  rw [centralDualMixedLie, LieEquiv.trans_apply, centralDualLie, complexificationLieEquiv_tmul,
    hdual, complexificationLieEquiv_tmul, map_neg, hθ, neg_neg]

theorem centralDualMixedLie_eq_compactAdjoint (z : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    centralDualMixedLie r z =
      atPoint (originalCartanCompactPoint r).ofConv (P).adjoint (centralDualLie r z) :=
  (originalCartanCompactPoint_adjoint r (centralDualLie r z)).symm

theorem centralDualMixed_frame_matrix (s : ℕ) (hs : 2 * s ≤ r) :
    ((centralRealCartanChange s hs)⁻¹).val *
      (Matrix.J (Fin r) ℝ * symplecticSignMatrix (Fin r) ℝ) *
        (centralRealCartanChange s hs).val =
      Matrix.fromBlocks (centralPairedMatrix s hs) 0 0 (-(centralPairedMatrix s hs)) := by
  rw [centralRealCartanChange, RealMixedCartan.element_inverse]
  change RealMixedCartan.reverse (centralPairedMatrix s hs) *
    (Matrix.J (Fin r) ℝ * symplecticSignMatrix (Fin r) ℝ) *
      RealMixedCartan.change (centralPairedMatrix s hs) = _
  let M := centralPairedMatrix s hs
  have hM : M * M = 1 := centralPairedMatrix_square s hs
  have hJ : Matrix.J (Fin r) ℝ * symplecticSignMatrix (Fin r) ℝ =
      RealMixedCartan.splitElement M M := by
    simp only [Matrix.J, symplecticSignMatrix, RealMixedCartan.splitElement, hM,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, neg_zero, neg_neg, zero_add, add_zero]
  rw [hJ, ← RealMixedCartan.conjugate_split M M hM rfl, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, RealMixedCartan.reverse_mul_change M hM, Matrix.one_mul,
    Matrix.mul_assoc, RealMixedCartan.reverse_mul_change M hM, Matrix.mul_one] <;> rfl

/-- The representative fixing the mixed split torus preserves the
parabolic of every actual real mixed split grading. -/
def centralDualMixedParabolicEquiv (s : ℕ) (hs : 2 * s ≤ r) (d : centralSplitFunctions s hs) :
    nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) ≃ₗ⁅ℂ⁆
      nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) :=
  (centralDualMixedLie r).ofSubalgebras
    (nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d))
    (nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)) (by
    rw [map_nonnegativeAdjoint_eq, centralDualMixedLie_split])

end MixedFrame

end ClassicalFPP.SectionFour
