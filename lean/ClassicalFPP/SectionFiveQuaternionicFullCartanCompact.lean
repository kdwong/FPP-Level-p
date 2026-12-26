import ClassicalFPP.SectionFiveQuaternionicFullCartan
import ClassicalFPP.SectionFiveQuaternionicContentFullCartan
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.SectionFourOriginalCartanPair

/-! The full diagonal Cartan lies in the original complexified compact algebra. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
  ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ g₀ :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) :=
  isKilling_complexification

theorem quaternionicFullCartan_le_compact :
    quaternionicFullCartan ε hε ≤ (P).k := by
  intro X hX
  apply (complexified_fixed_iff _ (quaternionicSymplecticCartan_involutive ε hε) X).mpr
  apply (E).injective
  apply Subtype.ext
  have hdiag : ((E) X).val.IsDiag :=
    (minusculeCartan_mem_iff ((E) X)).mp hX
  change ((E) (complexificationLieEquiv (quaternionicSymplecticCartan ε hε) X)).val =
    ((E) X).val
  rw [quaternionicSymplecticComplexification_theta ε hε X,
    quaternionicSignatureForm_complex]
  let d : (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q) → ℂ :=
    Sum.elim (fun i ↦ (ε i : ℂ)) (fun i ↦ (ε i : ℂ))
  change Matrix.diagonal d * ((E) X).val * Matrix.diagonal d = ((E) X).val
  rw [← Matrix.IsDiag.diagonal_diag hdiag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hd : d i * d i = 1 := by
    cases i with
    | inl i =>
      change (ε i : ℂ) * (ε i : ℂ) = 1
      exact_mod_cast hε i
    | inr i =>
      change (ε i : ℂ) * (ε i : ℂ) = 1
      exact_mod_cast hε i
  calc
    d i * ((E) X).val.diag i * d i = (d i * d i) * ((E) X).val.diag i := by ring
    _ = ((E) X).val.diag i := by rw [hd, one_mul]

theorem quaternionicContentGrading_mem_compact
    (α : Weight p) (β : Weight q) :
    quaternionicContentGrading α β ∈ (P).k :=
  quaternionicFullCartan_le_compact p q
    (quaternionicContentGrading_mem_fullCartan α β)

end ClassicalFPP.SectionFive
