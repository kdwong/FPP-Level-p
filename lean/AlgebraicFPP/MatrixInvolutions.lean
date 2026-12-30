import SharedGK.Modules.Basic

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

local notation "V" => Matrix I I ℂ

/-- Conjugation interchanging the paired coordinates, with the indicated
signs on the basis vectors. -/
def pairedConj (r : I → I) (e : I → ℂ) : (V) →ₗ⋆[ℂ] (V) where
  toFun Y := fun i j ↦ e i * e j * star (Y (r i) (r j))
  map_add' := by
    intro Y Z
    ext i j
    simp only [Matrix.add_apply,star_add,mul_add]
  map_smul' := by
    intro a Y
    ext i j
    simp only [RingHom.id_apply,Matrix.smul_apply,smul_eq_mul,star_mul,starRingEnd_apply]
    ring

theorem pairedConj_involutive (r : I → I) (e : I → ℂ) (hr : Function.Involutive r)
    (he : ∀ i, star (e i) = e i)
    (he₂ : ∀ i j, e i * e j * (e (r i) * e (r j)) = 1) :
    Function.Involutive (pairedConj r e) := by
  intro Y
  ext i j
  change e i * e j * star (e (r i) * e (r j) * star (Y (r (r i)) (r (r j)))) = Y i j
  simp only [star_mul,star_star,he,hr i,hr j]
  conv_rhs => rw [← one_mul (Y i j),← he₂ i j]
  ring

theorem pairedConj_trace (r : I → I) (e : I → ℂ) (hr : Function.Involutive r)
    (he : ∀ i, e i * e i = 1) (Y : V) :
    (pairedConj r e Y).trace = star Y.trace := by
  change (∑ i, e i * e i * star (Y (r i) (r i))) = star (∑ i, Y i i)
  simp only [he,one_mul,star_sum]
  exact Equiv.sum_comp (show I ≃ I from ⟨r,r,hr,hr⟩) (fun i ↦ star (Y i i))

end Complexification
end ClassicalFPP.ABPTV
