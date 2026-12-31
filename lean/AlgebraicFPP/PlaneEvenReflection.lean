import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvenCoroot
import AlgebraicFPP.PlaneRowSpaces

/-! Weyl reflection of the doubled weights of the even compact factor. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven
open SectionSix RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing


variable {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (E : Basis (Fin r ⊕ Fin b) ℂ V)


  (o : PlaneSigns r b 0 1)


variable {M : Type} [AddCommGroup M] [Module ℂ M]
open TwoRows

theorem reflect_occurs (d : V →ₗ[ℂ] End ℂ M) {w : Fin r → ℤ}
    (hw : occurs (fun i ↦ d (E (.inl i))) w) {i j : Fin r} (hij : i < j)
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    {γ : Dual ℂ V} (hγ : γ = E.dualBasis (.inl i) - (s:ℂ) • E.dualBasis (.inl j))
    {Y : V} (hy : Y = E (.inl i) - (s:ℂ) • E (.inl j))
    (U : (End ℂ M)ˣ) (hU : ∀ H, d (H - γ H • Y) * (U : End ℂ M) = (U : End ℂ M) * d H) :
    occurs (fun k ↦ d (E (.inl k))) (reflectPair i j s w) := by
  obtain ⟨x,hx,he⟩ := hw
  let v := (↑U⁻¹ : End ℂ M) x
  have hu : (U : End ℂ M) v = x := by
    change ((U : End ℂ M) * ↑U⁻¹) x = x
    rw [Units.mul_inv];rfl
  have inj : Function.Injective (U : End ℂ M) := by
    exact Function.LeftInverse.injective (g := (↑U⁻¹ : End ℂ M)) fun y ↦ by
      change (↑U⁻¹ * (U : End ℂ M)) y = y
      rw [Units.inv_mul];rfl
  refine ⟨v,fun h ↦ hx (hu.symm.trans (by rw [h,map_zero])),fun k ↦ ?_⟩
  apply inj
  change (↑U * d (E (.inl k))) v = (U : End ℂ M) ((reflectPair i j s w k : ℂ) • v)
  rw [←hU,End.mul_apply,map_smul,hu,hγ,hy,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,map_sub,map_smul,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,he k,he i,he j]
  by_cases hi : k = i
  · subst k
    simp [reflectPair,hij.ne',smul_smul]
  by_cases hj : k = j
  · subst k
    rcases hs with rfl|rfl <;> simp [reflectPair,hij.ne,hij.ne'] <;> abel
  simp [reflectPair,hi,hj,Ne.symm hi,Ne.symm hj]

end ClassicalFPP.SectionSeven
