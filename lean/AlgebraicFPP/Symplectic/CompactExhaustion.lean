import AlgebraicFPP.Symplectic.RowExhaustion
import AlgebraicFPP.Symplectic.PieriProductFactors
import AlgebraicFPP.Symplectic.PieriRows
import AlgebraicFPP.Symplectic.UnitaryHighestUnique

/-! Exhaustion of the compact types of a unitary group by pairs of dominant rows. -/

noncomputable section
open WithConv ClassicalFPP.UnitaryPieri ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {p q : ℕ}

namespace UnitaryPieri

theorem tensor_vector_ne_zero {m n : ℕ} {x : Fin m → ℂ} {y : Fin n → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  let L := (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj i : (Fin m → ℂ) →ₗ[ℂ] ℂ)
      (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ))
  intro h
  have ht := congrArg L h
  rw [map_zero,LinearMap.comp_apply,TensorProduct.map_tmul] at ht
  exact mul_ne_zero (show x i ≠ 0 from hi) (show y j ≠ 0 from hj) ht

theorem Factors.of_highest_rows {C : UnitaryCompactCoordinates A p q} {τ : CompactType A}
    (D : Factors C τ) {a : Fin p → ℤ} {b : Fin q → ℤ} (ha : RowHighest D.left a)
    (hb : RowHighest D.right b) : C.HasHighestWeight τ (rows a b) := by
  obtain ⟨x,hx,dx,ux⟩ := ha
  obtain ⟨y,hy,dy,uy⟩ := hb
  have act_k (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) := D.action (C.points k).1 (C.points k).2 x y
  simp only [Prod.mk.eta, C.points.symm_apply_apply] at act_k
  refine ⟨a,b,fun _ ↦ rfl,fun _ ↦ rfl,D.equiv (x ⊗ₜ[ℂ] y),?_,?_,?_⟩
  · exact fun h ↦ tensor_vector_ne_zero hx hy (D.equiv.injective (h.trans (map_zero D.equiv).symm))
  · intro k t s ht hs
    rw [act_k, dx _ t ht, dy _ s hs, TensorProduct.smul_tmul_smul, map_smul]
  intro k ht hs
  rw [act_k, ux _ ht, uy _ hs]

end UnitaryPieri

/-- Each simple rational compact module has a dominant integral highest
weight in the prescribed two general linear coordinates. -/
theorem UnitaryCompactCoordinates.highest_exists (C : UnitaryCompactCoordinates A p q)
    (τ : CompactType A) :
    ∃ μ : UnitaryWeight p q, μ.IsDominantIntegral ∧ C.HasHighestWeight τ μ := by
  obtain ⟨D⟩ := factors_exist C τ
  obtain ⟨a,ha,hx⟩ := row_exists D.left
  obtain ⟨b,hb,hy⟩ := row_exists D.right
  exact ⟨rows a b,dominant_rows ha hb,D.of_highest_rows hx hy⟩

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {F : UnitarySignatureContext P p q}

theorem UnitaryMatrixCoordinates.hasCompactTypes_of_rows (C : UnitaryMatrixCoordinates F)
    (h : ∀ μ hμ, C.compact.HasHighestWeight (F.compactType μ hμ) μ) :
    C.HasStandardCompactTypes := by
  refine ⟨h,?_⟩
  intro τ
  obtain ⟨μ,hμ,hτ⟩ := C.compact.highest_exists τ
  exact ⟨μ,hμ,C.compact.highest_unique _ _ μ hτ (h μ hμ)⟩

end ClassicalFPP
