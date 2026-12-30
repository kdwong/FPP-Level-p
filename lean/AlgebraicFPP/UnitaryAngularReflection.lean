import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.UnitaryWallReflection

/-! The normalized sign change on the two angular lines. -/
noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

/-- The restriction of a normalized sign change to the two angular
lines in the ordered basis of the positive and negative orientations.
The raising coefficient is $x$ on the source and $-x$ on the target. -/
def angularReflection : WallReflection where
  n := 2
  A _ := diagonal ![(1 : ℂ),-1]
  plus := ![1,0]
  minus := ![0,1]
  normalized := by
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,diagonal_apply]
  inward := by
    intro x _
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,diagonal_apply]
  continuous := continuousWithinAt_const

/-- Either of the two basis vectors may be sent to any specified
vector of a complex vector space. -/
theorem angularReflection_vector {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : UnitaryBlockShape) (v : V) :
    ∃ f : (Fin angularReflection.n → ℂ) →ₗ[ℂ] V, f (angularReflection.vector σ) = v := by
  let l : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) + (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
  refine ⟨l.smulRight v,?_⟩
  have h : l (angularReflection.vector σ) = 1 := by
    by_cases e : σ = .parallelogramPlus <;>
      simp [WallReflection.vector,e,angularReflection,l]
  exact (congrArg (fun z : ℂ ↦ z • v) h).trans (one_smul ℂ v)

end UnitaryBlockDatum

end ClassicalFPP
