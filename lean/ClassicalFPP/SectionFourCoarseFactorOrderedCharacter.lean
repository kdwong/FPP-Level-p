import ClassicalFPP.SectionFourCoarseFactorParabolic
import ClassicalFPP.SectionFourNativeFactorCartanOrder
import ClassicalFPP.SectionFourWholeMatrixParameterSeparation

/-! Exact derived characters and parameter separation for the actual coarse unitary factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "s" => signContentGrading (signedContent μ)
local notation "m" => (contentLevelIndexSet s 1).card + (contentLevelIndexSet s (-1)).card
local notation "Q" => coarseContentFactorParabolic μ hμ hc
local notation "e" => contentLocalNativeOrderedFactorLieEquiv s 1 zero_lt_one μ hμ
local notation "r" => contentLocalNativeOrderedFactorCartanEquiv s 1 zero_lt_one μ hμ
local notation "v" => contentLocalNativePositiveHeight s 1 zero_lt_one μ ∘
  contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ
local notation "U" => UniversalEnvelopingAlgebra ℂ

include hμ hc

private theorem coarseFactor_square :
    (matrixDiagonalLie m).incl.comp (r).toLieHom =
      (e).toLieHom.comp (LieSubalgebra.inclusion (Q).cartan_le_levi) :=
  contentLocalNativeOrderedFactorCartan_square s 1 zero_lt_one μ hμ

private theorem coarseFactor_positiveElement :
    ((r) (Q).C.positiveElement).val = Matrix.diagonal (fun i ↦ ((v) i : ℂ)) :=
  contentLocalNativeOrderedFactorCartan_positiveElement s 1 zero_lt_one μ hμ

/-- Every lower matrix root vector belongs to the actual positive local Levi. -/
theorem coarseContentFactor_ordered_lower_positive (x : matrixLowerStrictLie m) :
    (e).symm x.val ∈ (Q).leviPositiveRootSubalgebra := by
  exact productMatrix_lowerSection_positive (Q) m (lieEquivProdBot (e).symm)
    (r).toLieHom (coarseFactor_square μ hμ hc) (v)
    (contentLocalNativeHeightOrder_strictMono s 1 zero_lt_one μ hμ)
    (coarseFactor_positiveElement μ hμ hc) x

/-- The actual positive local Levi maps into the standard lower matrix algebra. -/
theorem coarseContentFactor_ordered_positive_lower (x : (Q).leviPositiveRootSubalgebra) :
    (e) (x : (Q).l) ∈ matrixLowerStrictLie m := by
  have hH : (e) ((LieSubalgebra.inclusion (Q).cartan_le_levi) (Q).C.positiveElement) =
      Matrix.diagonal (fun i ↦ ((v) i : ℂ)) := by
    exact (DFunLike.congr_fun (coarseFactor_square μ hμ hc) (Q).C.positiveElement).symm.trans
      (coarseFactor_positiveElement μ hμ hc)
  have h := leviPositive_projection_matrixHeight (Q) m (v) (e).toLieHom hH x
  intro i j hij
  exact h i j (not_lt_of_ge
    ((contentLocalNativeHeightOrder_strictMono s 1 zero_lt_one μ hμ).monotone hij))

/-- Ordinary matrix infinitesimal characters restrict to the derived
Harish--Chandra character of the actual coarse unitary factor itself. -/
theorem coarseContentFactor_matrix_derivedCharacter_and_center
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (Λ : Fin m → ℂ)
    (π : Subalgebra.center ℂ (U (Matrix (Fin m) (Fin m) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie m))
    (hπ : IsMatrixLowerCartanProjection m π)
    (hχ : HasInfinitesimalCharacter d
      ((matrixCartanEvaluation m (fun i ↦ Λ i - matrixStandardRho m i)).comp π)) :
    HasInfinitesimalCharacter
      ((d.comp (e).toLieHom).comp (Q).leviDerived.incl)
      ((Q).leviDerivedPositiveCartan.centralCharacter
        (((matrixRowWeight m Λ).comp (r).toLinearMap).comp
          (Q).leviDerivedCartanInclusion.toLinearMap)) ∧
    ∀ (x : (Q).leviCenter) (w : V), (d.comp (e).toLieHom) (x : (Q).l) w =
      (matrixRowWeight m Λ) ((r) ((Q).leviCenterCartanInclusion x)) • w := by
  exact wholeMatrix_derivedCharacter_and_center (Q) m (e) (r)
    (coarseFactor_square μ hμ hc) (coarseContentFactor_ordered_lower_positive μ hμ hc)
    (coarseContentFactor_ordered_positive_lower μ hμ hc) d Λ π hπ hχ

/-- The shifted infinitesimal parameter of a nonzero actual coarse
unitary factor is determined up to an unsigned permutation. -/
theorem coarseContentFactor_matrix_parameter_permutation
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (w : V) (hw : w ≠ 0)
    (Λ Μ : Fin m → ℂ)
    (π : Subalgebra.center ℂ (U (Matrix (Fin m) (Fin m) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie m))
    (hπ : IsMatrixLowerCartanProjection m π)
    (hΛ : HasInfinitesimalCharacter d
      ((matrixCartanEvaluation m (fun i ↦ Λ i - matrixStandardRho m i)).comp π))
    (hΜ : HasInfinitesimalCharacter d
      ((matrixCartanEvaluation m (fun i ↦ Μ i - matrixStandardRho m i)).comp π)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, Λ (σ i) = Μ i := by
  exact wholeMatrix_parameter_permutation (Q) m (e) (r) (coarseFactor_square μ hμ hc)
    (coarseContentFactor_ordered_lower_positive μ hμ hc)
    (coarseContentFactor_ordered_positive_lower μ hμ hc) d w hw Λ Μ π hπ hΛ hΜ

end ClassicalFPP.SectionFour
