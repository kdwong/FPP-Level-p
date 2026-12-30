import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic

/-! Linear algebra on the Cartan of a direct product. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionThree.CompactFactors

variable {I J E F L U W V : Type*} [Fintype I] [Fintype J]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  (b : Module.Basis I ℂ E) (c : Module.Basis J ℂ F) (e : J → I)
  (t : E →ₗ[ℂ] L) (s : F →ₗ[ℂ] U) (i : L →ₗ[ℂ] U) (j : L →ₗ[ℂ] W)

/-- The Cartan projection of any element is the sum of its retained
coordinates. This sum has a lift with zero complementary projection. -/
theorem project_basis (he : Function.Injective e)
    (hret : ∀ k, i (t (b (e k))) = s (c k))
    (hother : ∀ k, j (t (b (e k))) = 0)
    (hext : ∀ k ∉ Set.range e, i (t (b k)) = 0)
    (H : E) (H₁ : F) (hh : ∀ k, b.repr H (e k) = c.repr H₁ k) :
    i (t H) = s H₁ ∧ ∃ T, i (t T) = i (t H) ∧ j (t T) = 0 := by
  let T := ∑ k, c.repr H₁ k • b (e k)
  have h₁ : i (t T) = s H₁ := by
    simp only [T,map_sum,map_smul,hret]
    exact (show (∑ k, c.repr H₁ k • s (c k)) = s H₁ from by
      simpa only [map_sum,map_smul] using congrArg s (c.sum_repr H₁))
  have h₂ : i (t T) = i (t H) := by
    conv => rhs; rw [← b.sum_repr H]
    simp only [T,map_sum,map_smul]
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro k hk
      rw [hext k hk,smul_zero]
    · intro k
      rw [hh k]
  exact ⟨h₂.symm.trans h₁,T,h₂,by simp [T,hother]⟩

/-- Two linear maps on a Cartan coincide if their values agree
both on the retained axes and on the complementary axes. -/
theorem replace_character (D : E →ₗ[ℂ] V) (v : V) (ξ η : Module.Dual ℂ E)
    (ν : Module.Dual ℂ F) (hr : ∀ k, η (b (e k)) = ν (c k))
    (hs : ∀ k ∉ Set.range e, (η - ξ) (b k) = 0)
    (hret : ∀ k, D (b (e k)) = (ν (c k) + 0) • v)
    (hext : ∀ k ∉ Set.range e, D (b k) = (0 + ξ (b k)) • v) :
    ∀ H, D H = η H • v := by
  have h : D = (LinearMap.toSpanSingleton ℂ V v).comp η := by
    apply b.ext
    intro k
    change D (b k) = η (b k) • v
    by_cases h : k ∈ Set.range e
    · obtain ⟨a,rfl⟩ := h
      rw [hret,hr,add_zero]
    · have hz : η (b k) = ξ (b k) := sub_eq_zero.mp (hs k h)
      rw [hext k h,hz,zero_add]
  exact fun H ↦ LinearMap.congr_fun h H

end ClassicalFPP.SectionThree.CompactFactors
