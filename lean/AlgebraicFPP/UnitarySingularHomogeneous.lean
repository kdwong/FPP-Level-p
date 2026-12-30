import AlgebraicFPP.UnitaryAdjacentProjection
import AlgebraicFPP.UnitarySingularStability

/-! Evaluation of the three homogeneous actions at the singular weight. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySingular
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I]
namespace Adjacent
variable (A : Adjacent I J)
namespace Corner

variable {A} (P : A.Corner)
  {l V : Type} [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V] [Module ℂ V]
  (j : l →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective j) (ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : l) (hH : j H = P.H) (w : I → ℂ) (f : V →ₗ[ℂ] ℂ)
  (hf : ∀ x, A.Upper (j x) → ∀ v, f (ρ x v) = (∑ i, w i * j x i i) * f v)

include hi hH hf in
/-- In degree minus one, the adjusted diagonal cancels the
evaluation of the projection at weight $w_{\rm first}$. -/
theorem homogeneous (X : l) (hx : A.Supported (j X)) (t : ℂ)
    (ht : t = -1 ∨ t = 0 ∨ t = 1) (hg : ⁅P.H,j X⁆ = t • j X)
    (hl : t = -1 → P.H * j X = 0 ∧ j X * P.H = j X) :
    ∀ v, v ∈ upperSpace (ρ H) f (w A.first) → ρ X v ∈ upperSpace (ρ H) f (w A.first) := by
  obtain ⟨r,hr⟩ := P.adjust hx
  have hu : A.Upper (j (X + r • H)) := by rw [map_add,map_smul,hH]; exact hr
  have he (a : ℂ) (v : V) (hv : ρ H v = a • v) :
      f (ρ X v) + r * (a * f v) =
        (∑ i, w i * (j X + r • P.H) i i) * f v := by
    have e := hf _ hu v
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hv,
      smul_eq_mul,hH] at e
    exact e
  apply preserves_upper ht
  · rw [← LieHom.map_lie,← map_smul]
    apply congrArg ρ
    apply hi
    rw [LieHom.map_lie,hH,map_smul,hg]
  · intro a v hv hz
    simpa only [hz,mul_zero,add_zero] using he a v hv
  intro ht' v hv
  obtain ⟨h₁,h₂⟩ := hl ht'
  have h₃ : P.H * (j X + r • P.H) = r • P.H := by
    rw [mul_add,h₁,mul_smul_comm,P.square,zero_add]
  have h₄ : (j X + r • P.H) * P.H = j X + r • P.H := by
    rw [add_mul,h₂,smul_mul_assoc,P.square]
  have e := he _ v hv
  rw [P.adjusted_trace hr h₃ h₄ w] at e
  linear_combination e

end Corner
end Adjacent

end UnitarySingular

end ClassicalFPP
