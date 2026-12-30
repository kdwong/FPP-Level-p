import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenWordAction

/-! Projection of the dual action along an orthogonal subrepresentation. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven
variable {H K U W I : Type} [Group H] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [Fintype I] (b : Basis I ℂ U)
  {ρ : Representation ℂ H U} {σ : Representation ℂ K W} {π : H →* K}
  (j : IntertwiningMap ρ (σ.comp π))

/-- Identify a functional on the subrepresentation with its coordinate
vector in the specified orthonormal basis. -/
def transposeCoordinates : Dual ℂ W →ₗ[ℂ] U where
  toFun f := ∑ i, f (j (b i)) • b i
  map_add' f g := by simp only [LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

theorem transposeCoordinates_apply (f : Dual ℂ W) (i : I) :
    b.coord i (transposeCoordinates b j f) = f (j (b i)) := by
  change b.coord i (∑ k, f (j (b k)) • b k) = _
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk,hk.symm]
  · simp

/-- In an orthonormal basis the matrix of the inverse action is the
transpose matrix. Consequently the coordinate projection intertwines
the contragredient action with the original orthogonal action. -/
def orthogonalProjection
    (ho : ∀ g i k, b.coord k (ρ g (b i)) = b.coord i (ρ g⁻¹ (b k))) :
    IntertwiningMap (σ.dual.comp π) ρ := by
  refine ⟨transposeCoordinates b j,fun g ↦ LinearMap.ext fun f ↦ ?_⟩
  change transposeCoordinates b j (σ.dual (π g) f) = ρ g (transposeCoordinates b j f)
  apply b.repr.injective
  apply Finsupp.ext
  intro k
  change b.coord k (transposeCoordinates b j (σ.dual (π g) f)) =
    b.coord k (ρ g (transposeCoordinates b j f))
  rw [transposeCoordinates_apply]
  change f (σ (π g)⁻¹ (j (b k))) = b.coord k (ρ g (∑ i, f (j (b i)) • b i))
  rw [← map_inv]
  have hj : j (ρ g⁻¹ (b k)) = σ (π g⁻¹) (j (b k)) :=
    j.isIntertwining _ _ _ _
  rw [← hj, ← b.sum_repr (ρ g⁻¹ (b k)), map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,map_smul,ho,smul_eq_mul,smul_eq_mul,mul_comm] <;> rfl

end ClassicalFPP.SectionSeven
