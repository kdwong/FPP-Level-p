import AlgebraicFPP.RealPartLie

/-! Descent of a conjugation-stable Lie subalgebra. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open scoped ComplexConjugate
variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
  (S : LieSubalgebra ℂ (ℂ ⊗[ℝ] g))
local notation "σ" => complexificationConjugation g
local notation "𝔤" => ℂ ⊗[ℝ] g

local notation "f" => complexificationLieHom (LieSubalgebra.incl (realPart S))

variable [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hS : ∀ x ∈ S, complexificationConjugation g x ∈ S)

include hS in
theorem realPartMap_surjective : Function.Surjective (realPartMap S) := by
  intro z
  let x := z.val
  have hx : x ∈ S := z.property
  have h₁ : σ (x + σ x) = x + σ x := by
    rw [map_add,complexificationConjugation_involutive,add_comm]
  have h₂ : σ (Complex.I • (x - σ x)) = Complex.I • (x - σ x) := by
    rw [complexificationConjugation_smul,Complex.conj_I,map_sub,complexificationConjugation_involutive,
      neg_smul,← smul_neg,neg_sub]
  obtain ⟨a,ha⟩ := ABPTV.exists_real_lie_element _ h₁
  obtain ⟨b,hb⟩ := ABPTV.exists_real_lie_element _ h₂
  have aS : a ∈ realPart S := by
    change (1:ℂ) ⊗ₜ[ℝ] a ∈ S
    rw [ha]
    exact S.add_mem hx (hS _ hx)
  have bS : b ∈ realPart S := by
    change (1:ℂ) ⊗ₜ[ℝ] b ∈ S
    rw [hb]
    exact S.smul_mem _ (S.sub_mem hx (hS _ hx))
  let u := (1:ℂ) ⊗ₜ[ℝ] (⟨a,aS⟩ : realPart S)
  let v := (1:ℂ) ⊗ₜ[ℝ] (⟨b,bS⟩ : realPart S)
  have hu : (f) u = x + σ x := (realPart_tmul _ _ _).trans ha
  have hv : (f) v = Complex.I • (x - σ x) := (realPart_tmul _ _ _).trans hb
  refine ⟨(2:ℂ)⁻¹ • (u - Complex.I • v),Subtype.ext ?_⟩
  change (f) ((2:ℂ)⁻¹ • (u - Complex.I • v)) = x
  rw [map_smul,map_sub,map_smul,hu,hv,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
  rw [show x + σ x + (x - σ x) = (2:ℂ) • x by rw [two_smul]; abel]
  exact inv_smul_smul₀ (by norm_num) x

/-- Complexification recovers every real summand. -/
def realPartEquiv : (ℂ ⊗[ℝ] realPart S) ≃ₗ⁅ℂ⁆ S :=
  LieEquiv.ofBijective (realPartMap S) ⟨realPartMap_injective S,realPartMap_surjective S hS⟩

end ClassicalFPP.CompactFactor
