import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.SectionFiveExchangeCasimirTrace

/-! Reordering the two symplectic planes in the exchange representation. -/

noncomputable section
open LieAlgebra LieModule Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "p₂" => exchangeNoncompact (Fin 2)

theorem exchangePlanePerm_cases (π : Equiv.Perm (Fin 2)) :
    π = Equiv.refl (Fin 2) ∨ π = Equiv.swap (0 : Fin 2) 1 := by
  have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by omega
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · left
    exact Equiv.ext fun i ↦ by fin_cases i <;> simp [h₀, h₁]
  · right
    exact Equiv.ext fun i ↦ by fin_cases i <;> simp [h₀, h₁]

/-- Simultaneous relabelling of both signs of each symplectic plane
preserves symplectic self-adjointness and the zero trace condition. -/
def exchangePlaneReorder (π : Equiv.Perm (Fin 2)) : p₂ →ₗ[ℂ] p₂ where
  toFun Y := ⟨symplecticCoordinateReindex π Y.val, by
    constructor
    · have h := (mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) Y.val).mp Y.property.1
      change Y.val.transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * Y.val at h
      apply (mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) _).mpr
      have h' := congrArg (symplecticCoordinateReindex π) h
      rw [map_mul, map_mul, symplecticCoordinateReindex_J] at h'
      exact h'
    · have htr : Y.val.trace = 0 := Y.property.2
      exact (Equiv.sum_comp (Equiv.sumCongr π π).symm (fun i ↦ Y.val i i)).trans htr⟩
  map_add' Y Z := Subtype.ext (map_add (symplecticCoordinateReindex π) Y.val Z.val)
  map_smul' c Y := Subtype.ext (map_smul (symplecticCoordinateReindex π) c Y.val)

theorem exchangePlaneReorder_lie (π : Equiv.Perm (Fin 2)) (X : exchangeLie) (Y : p₂) :
    exchangePlaneReorder π ⁅X, Y⁆ =
      ⁅symplecticCoordinateLieEquiv π X, exchangePlaneReorder π Y⁆ := by
  apply Subtype.ext
  change symplecticCoordinateReindex π (X.val * Y.val - Y.val * X.val) =
    symplecticCoordinateReindex π X.val * symplecticCoordinateReindex π Y.val -
    symplecticCoordinateReindex π Y.val * symplecticCoordinateReindex π X.val
  rw [map_sub, map_mul, map_mul]

/-- Interchanging the planes negates the first partial trace, since the
two partial traces sum to the trace of the whole matrix. -/
theorem exchangePlaneReorder_trace (π : Equiv.Perm (Fin 2)) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ Y : p₂,
      exchangeFirstPlaneTrace (exchangePlaneReorder π Y).val = ε • exchangeFirstPlaneTrace Y.val := by
  rcases exchangePlanePerm_cases π with rfl | rfl
  · exact ⟨1, one_ne_zero, fun Y ↦ (one_smul ℂ (exchangeFirstPlaneTrace Y.val)).symm⟩
  · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun Y ↦ ?_⟩
    rw [neg_one_smul]
    change Y.val (.inl 1) (.inl 1) + Y.val (.inr 1) (.inr 1) =
      -(Y.val (.inl 0) (.inl 0) + Y.val (.inr 0) (.inr 0))
    have htr : Y.val.trace = 0 := Y.property.2
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at htr
    apply eq_neg_of_add_eq_zero_right
    rw [add_add_add_comm]
    exact htr

end ClassicalFPP.SectionFive
