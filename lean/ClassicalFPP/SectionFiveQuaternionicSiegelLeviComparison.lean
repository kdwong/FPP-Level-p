import ClassicalFPP.SectionFiveQuaternionicSiegelParabolic
import ClassicalFPP.SectionFiveQuaternionicSiegelComplexification
import ClassicalFPP.ParabolicLeviReductive

/-! Identification of the actual constant-grade Levi with the unitary Siegel Lie algebra. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem grading_lie_eq_zero_iff_blocks
    {I : Type*} [Fintype I] [LinearOrder I] (Y : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    ⁅symplecticBlockGrading I, Y⁆ = 0 ↔ Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 := by
  rw [← symplecticBlockGrading_fixed_iff]
  have hs : symplecticBlockGrading I * symplecticBlockGrading I = 1 := by
    simp [symplecticBlockGrading, Matrix.fromBlocks_multiply]
  change symplecticBlockGrading I * Y - Y * symplecticBlockGrading I = 0 ↔ _
  constructor
  · intro h
    rw [sub_eq_zero.mp h, Matrix.mul_assoc, hs, Matrix.mul_one]
  · intro h
    apply sub_eq_zero.mpr
    have he := congrArg (fun Z ↦ Z * symplecticBlockGrading I) h
    simpa only [Matrix.mul_assoc, hs, Matrix.mul_one] using he

variable (p q : ℕ)
private local instance siegelLeviComparisonOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "l₀" => quaternionicSiegelRealLie ε hε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "S" => quaternionicSiegelComplexification ε hε
local notation "f" => complexificationLieHom (l₀).incl
local notation "H" => quaternionicSiegelGrading p q
local notation "Coord" => quaternionicSiegelCompactLeviCoordinateAlgebra p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing Coord := inferInstance
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The original constant grading is the standard symplectic block grading. -/
theorem quaternionicSiegelGrading_matrix :
    ((E) (H).val).val = symplecticBlockGrading Idx := by
  change ((E) (quaternionicDiagonalGrading ε hε (fun _ ↦ 1))).val = _
  rw [quaternionicDiagonalGrading_matrix]
  change symplecticLeviMatrix (Matrix.diagonal (fun _ : Idx ↦ (1 : ℂ))) = _
  simp only [symplecticLeviMatrix, Matrix.diagonal_one, Matrix.transpose_one,
    symplecticBlockGrading]

/-- Complexifying the inclusion of the original real unitary Siegel algebra is injective. -/
theorem quaternionicSiegelLieInclusion_injective : Function.Injective f := by
  intro x y h
  apply (S).injective
  have hm := (quaternionicSiegelComplexification_matrix ε hε x).symm.trans
    ((congrArg (E) h).trans (quaternionicSiegelComplexification_matrix ε hε y))
  exact congrArg (fun Z : LieAlgebra.Symplectic.sp Idx ℂ ↦ Z.val.toBlocks₁₁) hm

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀

/-- Membership in the actual Siegel Levi is precisely vanishing of the off-diagonal blocks. -/
theorem quaternionicSiegelProperParabolic_mem_levi_iff (X : G) :
    X ∈ (Q).l ↔ ((E) X).val.toBlocks₁₂ = 0 ∧ ((E) X).val.toBlocks₂₁ = 0 := by
  rw [(Q).mem_levi_iff_grading_lie_eq_zero]
  have hb : ⁅(H).val, X⁆ = 0 ↔
      ⁅symplecticBlockGrading Idx, ((E) X).val⁆ = 0 := by
    constructor
    · intro hz
      have he := congrArg (E) hz
      rw [(E).map_lie, map_zero] at he
      have hv := congrArg Subtype.val he
      change ⁅((E) (H).val).val, ((E) X).val⁆ = 0 at hv
      rwa [quaternionicSiegelGrading_matrix] at hv
    · intro hz
      apply (E).injective
      apply Subtype.ext
      change ((E) ⁅(H).val, X⁆).val = ((E) 0).val
      rw [(E).map_lie, map_zero]
      change ⁅((E) (H).val).val, ((E) X).val⁆ = 0
      rwa [quaternionicSiegelGrading_matrix]
  exact hb.trans (grading_lie_eq_zero_iff_blocks _)

/-- The complexified original real Siegel algebra has exactly the Levi of the rational parabolic as image. -/
theorem quaternionicSiegelLieInclusion_range : (f).range = (Q).l := by
  ext X
  constructor
  · rintro ⟨z, rfl⟩
    apply (quaternionicSiegelProperParabolic_mem_levi_iff p q α β hα hβ i₀ _).mpr
    have hm := quaternionicSiegelComplexification_matrix ε hε z
    exact ⟨congrArg (fun Z : LieAlgebra.Symplectic.sp Idx ℂ ↦ Z.val.toBlocks₁₂) hm,
      congrArg (fun Z : LieAlgebra.Symplectic.sp Idx ℂ ↦ Z.val.toBlocks₂₁) hm⟩
  · intro hX
    have hb := (quaternionicSiegelProperParabolic_mem_levi_iff p q α β hα hβ i₀ X).mp hX
    refine ⟨(S).symm (((E) X).val.toBlocks₁₁), ?_⟩
    apply (E).injective
    exact (quaternionicSiegelComplexification_matrix ε hε _).trans
      ((congrArg symplecticLevi ((S).apply_symm_apply _)).trans
        (symplectic_compact_eq_Levi ((E) X) hb).symm)

/-- The full actual Levi is the complexification of the original unitary real Siegel algebra. -/
def quaternionicSiegelLeviLieEquiv : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (Q).l :=
  ((f).equivRangeOfInjective (quaternionicSiegelLieInclusion_injective p q)).trans
    (LieEquiv.ofEq (f).range (Q).l
      (congrArg SetLike.coe (quaternionicSiegelLieInclusion_range p q α β hα hβ i₀)))

theorem quaternionicSiegelLeviLieEquiv_inclusion (z : ℂ ⊗[ℝ] l₀) :
    ((quaternionicSiegelLeviLieEquiv p q α β hα hβ i₀ z : (Q).l) : G) = (f) z := rfl

end ClassicalFPP.SectionFive
