import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRootSteps

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Evaluation of the two root operators in the normalized principal
series induced from opposite signs with equal exponents. After removal
of the scalar character the diagonal acts by one at the identity, and
the upper triangular root acts by zero. -/
theorem evaluate_at_limit (f : V →ₗ[ℂ] W) (H E F : End ℂ V)
    (ha : ∀ v, f (E v + F v) = f v) (hu : ∀ v, f (E v - F v - H v) = 0)
    {v : V} {z : ℂ} (hv : H v = z • v) :
    (2 : ℂ) • f (E v) = (1 + z) • f v ∧ (2 : ℂ) • f (F v) = (1 - z) • f v := by
  have hp := ha v
  have hn := hu v
  rw [map_add] at hp
  rw [map_sub,map_sub,hv,map_smul] at hn
  have eq := sub_eq_zero.mp hn
  constructor
  · rw [two_smul ℂ,add_smul,one_smul,← eq,← hp]
    abel
  · rw [two_smul ℂ,sub_smul,one_smul,← eq,← hp]
    abel

/-- The two apparent transitions between the two limits of discrete
series vanish. The argument uses only the weight decomposition and
the value of a section at the identity. -/
theorem limit_no_crossing
    (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ V)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (H : Fin n → End ℂ V)
    (he : ∀ u i, H i (e u) = frequency d u i • e u)
    {i : Fin n} {E F : End ℂ V} (hE : RootStep H i 1 E) (hF : RootStep H i (-1) F)
    (f : V →ₗ[ℂ] W) (hf : ∀ u, f (e u) ≠ 0)
    (ha : ∀ v, f (E v + F v) = f v) (hu : ∀ v, f (E v - F v - H i v) = 0) :
    (∀ u, frequency d u i = -1 → E (e u) = 0) ∧
    (∀ u, frequency d u i = 1 → F (e u) = 0) := by
  constructor
  · intro u hw
    apply evaluation_injective_on_weight e H (frequency d) he (frequency_injective hd) f hf (hE.weight (he u))
    have h := (evaluate_at_limit f (H i) E F ha hu (he u i)).1
    rw [hw,add_neg_cancel,zero_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  · intro u hw
    apply evaluation_injective_on_weight e H (frequency d) he (frequency_injective hd) f hf (hF.weight (he u))
    have h := (evaluate_at_limit f (H i) E F ha hu (he u i)).2
    rw [hw,sub_self,zero_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
