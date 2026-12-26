import ClassicalFPP.SectionSevenRealExterior

/-! The vector action of the lifted positive general linear group
on the two totally isotropic subspaces. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix

variable (n : ℕ)
local notation "Q" => splitForm n
local notation "ι₀" => CliffordAlgebra.ι (spinPolarizationForm n)
local notation "ιᵣ" => CliffordAlgebra.ι (Q)

theorem contraction_transpose (B : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    spinPolarizationContraction n (B.transpose.mulVec w) =
      (spinPolarizationContraction n w).comp (Matrix.toLin' B) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, Matrix.toLin'_apply, spinPolarizationContraction_apply,
    spinPolarizationContraction_apply, Matrix.mulVec_transpose]
  exact (Matrix.dotProduct_mulVec w B x).symm

theorem realExterior_intertwines (A : GLPos (Fin n) ℝ) (v w : Fin n → ℝ) :
    realExterior n A * ιᵣ (isotropicCoordinates v w) =
      ιᵣ (isotropicCoordinates (A.val.val.mulVec v) (A.val.inv.transpose.mulVec w)) *
        realExterior n A := by
  let B := positiveMatrix n A
  let z := determinantRoot n A
  let a := fun i ↦ (v i : ℂ)
  let b := fun i ↦ (w i : ℂ)
  have hv : (fun i ↦ (A.val.val.mulVec v i : ℂ)) = B.val.mulVec a := by
    funext i
    change ((∑ j, A.val.val i j * v j : ℝ) : ℂ) = ∑ j, (A.val.val i j : ℂ) * (v j : ℂ)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have hw : (fun i ↦ (A.val.inv.transpose.mulVec w i : ℂ)) = B.inv.transpose.mulVec b := by
    funext i
    change ((∑ j, A.val.inv j i * w j : ℝ) : ℂ) = ∑ j, (A.val.inv j i : ℂ) * (w j : ℂ)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply splitEmbedding_injective n
  rw [map_mul, map_mul, realExterior_embedding, splitEmbedding_ι, splitEmbedding_ι, hv, hw]
  have h (x y : Fin n → ℂ) : ι₀ (x,y) = ι₀ (x,0) + ι₀ (0,y) := by
    rw [← map_add]
    simp
  rw [h a b, h (B.val.mulVec a) (B.inv.transpose.mulVec b), mul_add, add_mul]
  exact congrArg₂ (· + ·) (polarizedCliffordLift_creation n B z a)
    (polarizedCliffordLift_annihilator n B z b _ (contraction_transpose n B.inv b))

def realExteriorUnit : GLPos (Fin n) ℝ →* (CliffordAlgebra (Q))ˣ :=
  MonoidHom.toHomUnits (realExterior n)

open scoped Pointwise in
theorem realExterior_normalizes (A : GLPos (Fin n) ℝ) :
    ConjAct.toConjAct (realExteriorUnit n A) • LinearMap.range ιᵣ = LinearMap.range ιᵣ := by
  have hf (B : GLPos (Fin n) ℝ) :
      ConjAct.toConjAct (realExteriorUnit n B) • LinearMap.range ιᵣ ≤ LinearMap.range ιᵣ := by
    intro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hx
    obtain ⟨v, w, rfl⟩ := isotropic_full t
    refine ⟨isotropicCoordinates (B.val.val.mulVec v) (B.val.inv.transpose.mulVec w), ?_⟩
    change _ = realExterior n B * ιᵣ (isotropicCoordinates v w) * realExterior n B⁻¹
    rw [realExterior_intertwines, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  apply le_antisymm (hf A)
  have hi := hf A⁻¹
  rw [map_inv, map_inv] at hi
  intro y hy
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨_, hi (Submodule.smul_mem_pointwise_smul _ _ _ hy), smul_inv_smul _ _⟩

end ClassicalFPP.SectionSeven
