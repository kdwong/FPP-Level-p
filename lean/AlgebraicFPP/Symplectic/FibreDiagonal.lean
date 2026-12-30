import AlgebraicFPP.Symplectic.FibreSelection

/-! Diagonal matrices under extension from complete fibres. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} {w : I → ℝ} {u : J → ℝ}
namespace Selection
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (a : Selection w u)

/-- Extension of a diagonal matrix by zero subtracts precisely the
diagonal matrix supported on the omitted axes. -/
theorem extend_diagonal (v : I → ℝ)
    (hs : ∀ i ∈ Set.range a.axis, v i = 0) (ht : ∀ i ∉ Set.range a.axis, v i = w i) :
    extend a.equiv (Matrix.diagonal fun k ↦ (u k : ℂ)) =
      (Matrix.diagonal fun i ↦ (w i : ℂ)) - Matrix.diagonal fun i ↦ (v i : ℂ) := by
  let X := Matrix.diagonal fun k ↦ (u k : ℂ)
  ext i j
  rw [Matrix.sub_apply]
  by_cases hi : a.indicator i = 1
  · by_cases hj : a.indicator j = 1
    · obtain ⟨k,rfl⟩ := (a.indicator_one _).mp hi
      obtain ⟨l,rfl⟩ := (a.indicator_one _).mp hj
      rw [a.extended_entry]
      by_cases he : k = l
      · subst l
        simp only [Matrix.diagonal_apply_eq,a.weight,hs _ ⟨k,rfl⟩,Complex.ofReal_zero,sub_zero]
      · rw [Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ (a.inj.ne he),
          Matrix.diagonal_apply_ne _ (a.inj.ne he),sub_zero]
    · have he : i ≠ j := fun e ↦ hj (e ▸ hi)
      rw [(extend_inside a.equiv X).2 j hj i,
        Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ he,sub_zero]
  · rw [(extend_inside a.equiv X).1 i hi j]
    by_cases he : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,ht i
        (fun h ↦ hi ((a.indicator_one _).mpr h)),sub_self]
    · rw [Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ he,sub_zero]

end Selection
end ClassicalFPP.PolarRestriction.Fibre
