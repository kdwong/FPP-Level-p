import AlgebraicFPP.Symplectic.QuaternionicPair
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData

/-! For a definite quaternionic form the entire complexified Lie algebra is compact. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 810000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "T" => originalQuaternionicCompactCartan p q
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "Idx" => Fin p ⊕ Fin q
local notation "D" => originalQuaternionicCompactWeightData p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

local notation "J" => (doubledRealForm (diagonal ε)).map (algebraMap ℝ ℂ)

private theorem signature_scalar (h : p = 0 ∨ q = 0) : (J) = 1 ∨ (J) = -1 := by
  rcases h with hp|hq
  · have he (i : Idx) : (ε) i = -1 := by
      cases i with
      | inl i => subst p; exact i.elim0
      | inr j => rfl
    right
    ext (i|i) (j|j) <;>
      simp [doubledRealForm,fromBlocks,diagonal_apply,he,one_apply] <;> split_ifs <;> simp
  have he (i : Idx) : (ε) i = 1 := by
    cases i with
    | inl i => rfl
    | inr j => subst q; exact j.elim0
  left
  ext (i|i) (j|j) <;>
    simp [doubledRealForm,fromBlocks,diagonal_apply,he,one_apply] <;> split_ifs <;> simp

theorem quaternionic_definite_compact (h : p = 0 ∨ q = 0) : (P).k = ⊤ := by
  have fixed (X : quaternionicSymplecticRealLie ε) : X ∈ (P).kReal := by
    apply (mem_fixedLieSubalgebra _ _).mpr
    apply Subtype.ext
    apply Subtype.ext
    change (quaternionicSymplecticCartan ε hε X).val.val = X.val.val
    rw [quaternionicSymplecticCartan_matrix]
    rcases signature_scalar p q h with e|e <;> rw [e] <;> simp
  apply top_unique
  intro Z _
  exact (mem_complexifiedLieSubalgebra_iff _ _).mpr ⟨fixed _, fixed _⟩

end ClassicalFPP.SectionFive
