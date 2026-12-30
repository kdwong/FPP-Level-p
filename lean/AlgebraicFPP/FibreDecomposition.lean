import AlgebraicFPP.Symplectic.FibreRealization

/-! Reconstruction of a matrix Levi from its eigenspace summands. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre.Realization
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {w : I → ℝ} {x y : ℝ}
  {L : Type} [LieRing L] [LieAlgebra ℂ L] (D : Realization L w)
  (e : J ≃ {i // w i = x}) (f : K ≃ {i // w i = y})

theorem project_other (hne : x ≠ y) (U : Matrix K K ℂ) :
    D.project e (D.inclusion f U) = 0 := by
  change restrict e (D.matrix (D.inclusion f U)) = 0
  rw [D.matrix_inclusion]
  ext i j
  exact (extend_inside f U).1 (e i).val (fun h ↦ hne ((e i).property.symm.trans h)) _

theorem distinct_commute (hne : x ≠ y) (U : Matrix J J ℂ) (V : Matrix K K ℂ) :
    ⁅D.inclusion e U,D.inclusion f V⁆ = 0 :=
  D.commuting e U _ (D.project_other e f hne V)

variable {κ : Type} [Fintype κ] {a : κ → ℝ}
  {T : κ → Type} [∀ k, Fintype (T k)] (b : ∀ k, T k ≃ {i // w i = a k})

theorem project_detects (hw : ∀ i, ∃ k, w i = a k) (X : L)
    (h : ∀ k, D.project (b k) X = 0) : X = 0 := by
  apply D.inj
  rw [map_zero]
  ext i j
  by_cases he : w i = w j
  · obtain ⟨k,hk⟩ := hw i
    exact zero_at (b k) (h k) hk (he.symm.trans hk)
  exact D.support X i j he

/-- The projections to the eigenspaces sum to the identity after
reinsertion into the original Lie algebra. -/
theorem sum_inclusion (ha : Function.Injective a) (hw : ∀ i, ∃ k, w i = a k)
    (X : L) : ∑ k, D.inclusion (b k) (D.project (b k) X) = X := by
  classical
  apply sub_eq_zero.mp
  refine D.project_detects b hw _ fun k ↦ ?_
  rw [map_sub,map_sum,Finset.sum_eq_single k,D.project_inclusion,sub_self]
  · intro j _ hj
    exact D.project_other (b k) (b j) (fun h ↦ hj (ha h.symm)) _
  · simp

end PolarRestriction.Fibre.Realization

end ClassicalFPP
