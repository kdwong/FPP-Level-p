import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWeightSeparation

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Evaluation of a torus element from its coordinates along the circles. -/
theorem weight_of_axes {n : ℕ} {V l : Type} [AddCommGroup V] [Module ℂ V]
    [LieRing l] [LieAlgebra ℂ l]
    (ρ : l →ₗ⁅ℂ⁆ End ℂ V) (T : Fin n → l)
    (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ V) {d : Fin n → ℕ}
    (he : ∀ u i, ρ (T i) (e u) = frequency d u i • e u)
    (q : Fin n → ℂ) (H : l) (hH : H = ∑ i, q i • T i)
    (s : PlaneSigns n) (b : Fin n → ℕ) :
    ρ H (e (s,b)) = (∑ i, (q i * s.val i) * ((d i : ℂ) + 2*b i)) • e (s,b) := by
  rw [hH,map_sum,LinearMap.sum_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,he,smul_smul]
  simp only [frequency,mul_assoc]

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
