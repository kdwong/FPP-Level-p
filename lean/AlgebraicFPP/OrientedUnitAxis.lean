import AlgebraicFPP.OrientedPlaneSupport
import AlgebraicFPP.IsotropicNormalization

/-! Restriction of a single Cartan axis to the unitary component. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  (R : GradedRows α β ε δ t z p q)
  {H : Type} [AddCommGroup H] [Module ℂ H] (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (T : H)
local notation "d₀" => (dC) (fun k ↦ e k T)

variable [FiniteDimensional ℂ H]
local notation "A₀" => planeAxes (s.basis e)
local notation "d₁" i:arg => (dC) (fun k ↦ e k ((A₀) i))


open IsotropicRescaling
local notation "j₁" => s.unitaryAxis R
local notation "i₁" i:arg => R.inclusion (finSumFinEquiv.symm i)

theorem PlaneSigns.unitary_axis_single
    (w : Idx → ℂˣ) (hj : Function.Injective (j₁)) (i : Fin (p+q)) :
    (matrixLie w (Matrix.diagonal (d₁ (i₁ i)))).submatrix (j₁) (j₁) = Matrix.single i i 1 := by
  rw [matrixLie_diagonal]
  ext k l
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.single_apply,hj.eq_iff,
    s.unitaryAxis_eval R e,planeAxes_coordinate,R.inclusion.injective.eq_iff,
    (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin (p+q)).symm.injective.eq_iff]
  by_cases hk : k = i
  · subst k
    simp [eq_comm]
  simp [hk,Ne.symm hk]

end ClassicalFPP.SectionSix
