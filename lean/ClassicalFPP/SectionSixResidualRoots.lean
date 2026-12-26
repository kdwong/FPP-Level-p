import ClassicalFPP.SectionSixResidualCoordinates

/-! Cartan elements and root vectors under the residual orthogonal inclusion. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]
  (opp : J → J) (ho : Function.Involutive opp)
  (g : J → ℝ) (hg : ∀ i, g (opp i) = -g i)

local notation "Z" => OrthogonalZeroIndex g
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "LZ" => skewAdjointMatricesLieSubalgebra
  (orthogonalPairingMatrix (orthogonalZeroOpposite opp g hg))
local notation "G" => orthogonalRealGradingElement opp ho g hg
local notation "R" => orthogonalResidualLevi opp ho g hg

def orthogonalResidualInclusion : LZ →ₗ⁅ℂ⁆ L :=
  (gradingCentralizer G).incl.comp
    ((R).incl.comp (orthogonalResidualLieEquiv opp ho g hg).symm.toLieHom)

theorem orthogonalResidualInclusion_apply (A : LZ) (i j : Z) :
    (orthogonalResidualInclusion opp ho g hg A).val i.val j.val = A.val i j :=
  orthogonalResidualLieEquiv_symm_apply opp ho g hg A i j

theorem orthogonalResidualInclusion_off_zero (A : LZ) (i j : J)
    (hij : g i ≠ 0 ∨ g j ≠ 0) :
    (orthogonalResidualInclusion opp ho g hg A).val i j = 0 :=
  ((orthogonalResidualLieEquiv opp ho g hg).symm A).property i j hij

theorem orthogonalResidualInclusion_rootVector (i j : Z) :
    orthogonalResidualInclusion opp ho g hg
      (orthogonalPairingRootVector (orthogonalZeroOpposite opp g hg)
        (orthogonalZeroOpposite_involutive opp ho g hg) i j) =
      orthogonalPairingRootVector opp ho i.val j.val := by
  apply Subtype.ext
  ext a b
  by_cases ha : g a = 0
  · by_cases hb : g b = 0
    · rw [orthogonalResidualInclusion_apply opp ho g hg _ (⟨a, ha⟩ : Z) (⟨b, hb⟩ : Z)]
      change (Matrix.single i j (1 : ℂ) -
        Matrix.single (orthogonalZeroOpposite opp g hg j) (orthogonalZeroOpposite opp g hg i) 1 : Matrix Z Z ℂ)
          (⟨a, ha⟩ : Z) (⟨b, hb⟩ : Z) =
        (Matrix.single i.val j.val (1 : ℂ) - Matrix.single (opp j.val) (opp i.val) 1 : Matrix J J ℂ) a b
      simp [Matrix.single, orthogonalZeroOpposite, Subtype.ext_iff]
    · rw [orthogonalResidualInclusion_off_zero opp ho g hg _ a b (Or.inr hb)]
      change 0 = (Matrix.single i.val j.val (1 : ℂ) - Matrix.single (opp j.val) (opp i.val) 1 : Matrix J J ℂ) a b
      have hbj : b ≠ j.val := by intro he; exact hb (he.symm ▸ j.property)
      have hbo : b ≠ opp i.val := by intro he; apply hb; rw [he, hg, i.property, neg_zero]
      simp [Matrix.single, hbj, Ne.symm hbj, hbo, Ne.symm hbo]
  · rw [orthogonalResidualInclusion_off_zero opp ho g hg _ a b (Or.inl ha)]
    change 0 = (Matrix.single i.val j.val (1 : ℂ) - Matrix.single (opp j.val) (opp i.val) 1 : Matrix J J ℂ) a b
    have hai : a ≠ i.val := by intro he; exact ha (he.symm ▸ i.property)
    have hao : a ≠ opp j.val := by intro he; apply ha; rw [he, hg, j.property, neg_zero]
    simp [Matrix.single, hai, Ne.symm hai, hao, Ne.symm hao]

def zeroExtendDiagonal (a : Z → ℂ) (i : J) : ℂ :=
  if hi : g i = 0 then a ⟨i, hi⟩ else 0

theorem zeroExtendDiagonal_antisymmetric (a : Z → ℂ)
    (ha : ∀ i, a (orthogonalZeroOpposite opp g hg i) = -a i) :
    ∀ i, zeroExtendDiagonal g a (opp i) = -zeroExtendDiagonal g a i := by
  intro i
  by_cases hi : g i = 0
  · have hop : g (opp i) = 0 := by rw [hg, hi, neg_zero]
    simpa only [zeroExtendDiagonal, dif_pos hi, dif_pos hop, orthogonalZeroOpposite] using
      ha (⟨i, hi⟩ : Z)
  · have hop : g (opp i) ≠ 0 := by rw [hg, neg_ne_zero]; exact hi
    simp only [zeroExtendDiagonal, dif_neg hi, dif_neg hop, neg_zero]

theorem orthogonalResidualInclusion_diagonal (a : Z → ℂ)
    (ha : ∀ i, a (orthogonalZeroOpposite opp g hg i) = -a i) :
    orthogonalResidualInclusion opp ho g hg
      (orthogonalPairingDiagonal (orthogonalZeroOpposite opp g hg)
        (orthogonalZeroOpposite_involutive opp ho g hg) a ha) =
      orthogonalPairingDiagonal opp ho (zeroExtendDiagonal g a)
        (zeroExtendDiagonal_antisymmetric opp g hg a ha) := by
  apply Subtype.ext
  ext i j
  by_cases hi : g i = 0
  · by_cases hj : g j = 0
    · rw [orthogonalResidualInclusion_apply opp ho g hg _ (⟨i, hi⟩ : Z) (⟨j, hj⟩ : Z)]
      change (Matrix.diagonal a) (⟨i, hi⟩ : Z) (⟨j, hj⟩ : Z) =
        (Matrix.diagonal (zeroExtendDiagonal g a)) i j
      by_cases hij : i = j
      · subst j
        simp [zeroExtendDiagonal, hi]
      · have hij' : (⟨i, hi⟩ : Z) ≠ (⟨j, hj⟩ : Z) := fun h ↦ hij (congrArg Subtype.val h)
        rw [Matrix.diagonal_apply_ne _ hij', Matrix.diagonal_apply_ne _ hij]
    · rw [orthogonalResidualInclusion_off_zero opp ho g hg _ i j (Or.inr hj)]
      change 0 = (Matrix.diagonal (zeroExtendDiagonal g a)) i j
      have hij : i ≠ j := by intro he; exact hj (he ▸ hi)
      rw [Matrix.diagonal_apply_ne _ hij]
  · rw [orthogonalResidualInclusion_off_zero opp ho g hg _ i j (Or.inl hi)]
    change 0 = (Matrix.diagonal (zeroExtendDiagonal g a)) i j
    by_cases hij : i = j
    · subst j
      simp [zeroExtendDiagonal, hi]
    · rw [Matrix.diagonal_apply_ne _ hij]

end ClassicalFPP.SectionSix
