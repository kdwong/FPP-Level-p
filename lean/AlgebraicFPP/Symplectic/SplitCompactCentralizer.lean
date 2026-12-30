import ClassicalFPP.SectionFourOriginalContentGrading
import ClassicalFPP.SectionFourOriginalCartanPoint

/-! The complexified maximal compact algebra is the centralizer
of the constant rotation in the original full Cartan. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open ClassicalFPP.SectionSix

theorem split_compact_centralizer (n : ℕ)
    (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    Y ∈ (originalSymplecticCartanPair n).k ↔ ⁅originalNativeParameterElement n 1,Y⁆ = 0 := by
  let J₀ := Matrix.J (Fin n) ℂ
  have hJ : (weightedRotation (1 : Fin n → ℝ)).map (algebraMap ℝ ℂ) = J₀ := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [J₀,Matrix.J,weightedRotation,Matrix.fromBlocks,Matrix.diagonal_apply,
        Matrix.one_apply,hij]
  rw [originalNativeParameterElement_centralizer,mem_originalRotationLeviLie_matrix,hJ,
    cartan_compact_iff_theta_fixed]
  let X := (symplecticComplexification Y).val
  have hθ : (symplecticComplexification
      (complexificationLieEquiv (originalSymplecticCartanPair n).theta Y)).val =
        J₀ * X * (-J₀) :=
    (symplecticComplexification_theta (originalSymplecticCartanPair n).theta
      (fun _ ↦ rfl) Y).trans (symplecticNegativeTranspose_eq_J_conjugation _)
  have h₁ : (-J₀) * J₀ = 1 := by rw [Matrix.neg_mul,Matrix.J_squared,neg_neg]
  have h₂ : J₀ * (-J₀) = 1 := by rw [Matrix.mul_neg,Matrix.J_squared,neg_neg]
  constructor
  · intro h
    rw [h] at hθ
    have he : X = J₀ * X * (-J₀) := hθ
    change J₀ * X = X * J₀
    exact (show J₀ * X = J₀ * X * (-J₀) * J₀ by
      rw [Matrix.mul_assoc,h₁,Matrix.mul_one]).trans (congrArg (fun z ↦ z * J₀) he.symm)
  intro h
  apply (symplecticComplexification (I := Fin n)).injective
  apply Subtype.ext
  refine hθ.trans ?_
  change J₀ * X * (-J₀) = X
  rw [h.eq,Matrix.mul_assoc,h₂,Matrix.mul_one]

end ClassicalFPP.SectionFour
