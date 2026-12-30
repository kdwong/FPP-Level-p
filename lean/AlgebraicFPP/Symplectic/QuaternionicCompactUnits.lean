import AlgebraicFPP.Symplectic.RowSlots
import ClassicalFPP.SectionFiveQuaternionicWeightCoordinates

/-! The compact part of a positive matrix block consists of the
entries preserving the two quaternionic rows. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

theorem compact_between_rows (Y : (P).k) (i k : I) (h : Rows.side i ≠ Rows.side k) :
    ((E) Y.val).val.toBlocks₁₁ i k = 0 := by
  rw [originalQuaternionicCompactLieEquiv_matrix]
  cases i <;> cases k
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

private theorem signs_same (i k : I) (h : Rows.side i = Rows.side k) :
    (ε) i = (ε) k := by
  cases i <;> cases k
  · rfl
  · cases h
  · cases h
  · rfl

private theorem unit_fixed (i k : I) (h : Rows.side i = Rows.side k) :
    symplecticLevi (single i k 1) ∈ (quaternionicCompactBlockLieHom (Fin p) (Fin q)).range := by
  rw [quaternionicCompactBlockLieHom_range_iff,quaternionicSignatureForm_complex]
  have he : ((ε) i : ℂ) * ((ε) k : ℂ) = 1 := by
    rw [signs_same i k h]
    exact_mod_cast (hε k)
  ext (u | u) (v | v) <;> rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  · change (↑((ε) u) : ℂ) * single i k (1 : ℂ) u v * ↑((ε) v) =
      single i k (1 : ℂ) u v
    by_cases hu : i = u <;> by_cases hv : k = v
    · subst u; subst v; simpa [single_apply] using he
    all_goals simp_all [single_apply, eq_comm]
  · change (↑((ε) u) : ℂ) * 0 * ↑((ε) v) = 0
    rw [mul_zero,zero_mul]
  · change (↑((ε) u) : ℂ) * 0 * ↑((ε) v) = 0
    rw [mul_zero,zero_mul]
  · change (↑((ε) u) : ℂ) * -single i k (1 : ℂ) v u * ↑((ε) v) =
      -single i k (1 : ℂ) v u
    by_cases hv : i = v <;> by_cases hu : k = u
    · subst u; subst v
      simp [single_apply,mul_comm ((ε) k : ℂ),he]
    all_goals simp_all [single_apply, eq_comm]

theorem unit_compact (Y : G) (i k : I) (h : Rows.side i = Rows.side k)
    (hY : (E) Y = symplecticLevi (single i k 1)) : Y ∈ (P).k := by
  obtain ⟨A,hA⟩ := unit_fixed i k h
  let Z := (originalQuaternionicCompactLieEquiv p q).symm A
  have he : (E) Z.val = (E) Y := by
    rw [originalQuaternionicCompactLieEquiv_matrix,hY]
    unfold Z
    rw [LieEquiv.apply_symm_apply]
    exact hA
  exact (E).injective he ▸ Z.property

end ClassicalFPP.SectionFive.Contents
