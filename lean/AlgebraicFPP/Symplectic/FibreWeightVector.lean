import AlgebraicFPP.Symplectic.FibreRealization
import AlgebraicFPP.Symplectic.WeightedTrace
import AlgebraicFPP.Symplectic.PolarRotation

/-! A scalar vector for all matrices supported on prescribed pairs of axes. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre.Realization
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing


variable {I L V : Type*} [Fintype I] [DecidableEq I] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] {w : I → ℝ}
  (D : Realization L w) (s : I → Bool) (W : I → ℂ)
  (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

theorem eigen_of_units
    (hd : ∀ i Y, D.matrix Y = single i i 1 → ρ Y v = W i • v)
    (ho : ∀ i j, i ≠ j → s i = s j → ∀ Y, D.matrix Y = single i j 1 → ρ Y v = 0)
    (X : L) (hx : ∀ i j, s i ≠ s j → D.matrix X i j = 0) :
    ρ X v = weightedTrace W (D.matrix X) • v := by
  have aux (i j : I) : ∃ Y : L,
      D.matrix Y = D.matrix X i j • single i j 1 ∧
      ρ Y v = weightedTrace W (D.matrix Y) • v := by
    by_cases hz : D.matrix X i j = 0
    · exact ⟨0,by rw [map_zero,hz,zero_smul],by simp⟩
    have hw : w i = w j := Classical.byContradiction fun h ↦ hz (D.support X i j h)
    have hs : s i = s j := Classical.byContradiction fun h ↦ hz (hx i j h)
    have hu : Supported w (single i j 1) := by
      intro a b hab
      by_cases ha : i = a
      · subst a
        have hb : j ≠ b := fun h ↦ hab (hw.trans (congrArg w h))
        simp [single_apply,hb]
      · simp [single_apply,ha]
    obtain ⟨Y,hy⟩ := D.onto _ hu
    refine ⟨D.matrix X i j • Y,by rw [map_smul,hy],?_⟩
    rw [map_smul,LinearMap.smul_apply,map_smul,map_smul,hy,weightedTrace_single,
      smul_eq_mul,mul_smul]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,hd i Y hy]
    rw [if_neg h,ho i j h hs Y hy,zero_smul]
  choose Y hy hv using aux
  have he : X = ∑ i, ∑ j, Y i j := by
    apply D.inj
    simp only [map_sum,hy]
    exact matrix_expansion (D.matrix X)
  rw [he]
  simp only [map_sum,LinearMap.sum_apply,hv,Finset.sum_smul]

end ClassicalFPP.PolarRestriction.Fibre.Realization
