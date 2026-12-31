import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenSpinCost

/-! Comparison of the two squared norms when a weight changes only on one factor. -/
noncomputable section
open Module
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ClassicalFPP.SectionSeven

variable {I J V W : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (e : Basis I ℂ V) (f : Basis J ℂ W) (j : J ↪ I)

theorem factor_norm_le (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W)
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hb : ∀ i k, B (e i) (e k) = if i = k then d else 0)
    (hc : ∀ i k, C (f i) (f k) = if i = k then t else 0)
    (a b : V) (u v : W)
    (ha : ∀ i, (e.repr a i).im = 0) (hv : ∀ i, (f.repr v i).im = 0)
    (hu : ∀ i, e.repr a (j i) = f.repr u i)
    (hw : ∀ i, e.repr b (j i) = f.repr v i)
    (hz : ∀ k, k ∉ Set.range j → e.repr b k = e.repr a k)
    (h : B a a ≤ B b b) : C u u ≤ C v v := by
  have hr (k : I) : (e.repr b k).im = 0 := by
    by_cases hk : k ∈ Set.range j
    · obtain ⟨i,rfl⟩ := hk
      rw [hw,hv]
    rw [hz _ hk,ha]
  have hm (i : J) : (f.repr u i).im = 0 := by rw [← hu,ha]
  have he :
      (∑ i : J, ((f.repr v i).re ^ 2 - (f.repr u i).re ^ 2)) =
        ∑ k : I, ((e.repr b k).re ^ 2 - (e.repr a k).re ^ 2) := by
    refine Fintype.sum_of_injective j j.injective _ _ ?_ ?_
    · intro k hk
      rw [hz k hk,sub_self]
    intro i
    rw [hw,hu]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at he
  rw [diagonal_norm e B hb a ha,diagonal_norm e B hb b hr,mul_le_mul_iff_right₀ hd] at h
  rw [diagonal_norm f C hc u hm,diagonal_norm f C hc v hv,mul_le_mul_iff_right₀ ht,
    ← sub_nonneg,he]
  exact sub_nonneg.mpr h

#print axioms factor_norm_le
end ClassicalFPP.SectionSeven
