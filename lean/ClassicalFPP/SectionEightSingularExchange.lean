import ClassicalFPP.SectionEightFourCoordinateExample
import ClassicalFPP.SectionEightSimple

/-! The singular exchange in the SO*(8) example after Lemma 8.1. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ClassicalFPP.SectionEight

/-- At a difference of two the exchange kills precisely the
difference of the two area forms. -/
theorem PlaneOperators.pair_wall {n : ℕ} {c : ℝ} (F : PlaneOperators n c)
    (i : Fin n) (f : Fin (n+1) → ℝ) :
    F.pair i 2 f = 0 ↔ ∃ z : ℝ, f = z • (plane i.castSucc - plane i.succ) := by
  constructor
  · intro hf
    rw [F.pair_eq i 2 (by norm_num)] at hf
    have he : f + pairReflection i f =
        (2:ℝ) • RankOneTransition.operator (pairReflection i) 2 2 f := by
      simp only [RankOneTransition.operator,LinearMap.add_apply,LinearMap.smul_apply,
        LinearMap.sub_apply,LinearMap.id_apply]
      module
    rw [hf,smul_zero] at he
    exact ⟨_, pair_anti i f (eq_neg_of_add_eq_zero_right he)⟩
  rintro ⟨z,rfl⟩
  have h := F.pair_diff i 2 (by norm_num)
  rw [map_smul] at h
  rw [show (4:ℝ) - 2*2 = 0 by norm_num,zero_smul] at h
  rw [map_smul,(smul_eq_zero.mp h).resolve_left (by norm_num),smul_zero]

namespace FourCoordinateExample

/-- The exchange inside the moving factor has a fixed kernel. The
exchange with the opposite sign belongs to the complementary operator
and is injective throughout the deformation. -/
theorem exchanges {c : ℝ} (F : PlaneOperators 1 c) (v : ℝ) (hv : 0 ≤ v) :
    let y := ray (n := 1) x Set.univ v
    y 0 - y 1 = 2 ∧ transitionRatio 2 (y 0 - y 1) = 0 ∧
      (∀ f, F.pair 0 (y 0 - y 1) f = 0 ↔ ∃ z : ℝ, f = z • (plane 0 - plane 1)) ∧
      y 0 + y 1 = 5 + 2*v ∧ Function.Injective (F.pair 0 (y 0 + y 1)) := by
  intro y
  have hd : y 0 - y 1 = 2 := by norm_num [y,ray,speed,x] <;> ring
  have hs : y 0 + y 1 = 5 + 2*v := by norm_num [y,ray,speed,x] <;> ring
  have hl : 2 < y 0 + y 1 := by linarith
  refine ⟨hd,by rw [hd]; norm_num [transitionRatio],?_,hs,?_⟩
  · intro f
    rw [hd]
    exact F.pair_wall 0 f
  rw [F.pair_eq _ _ (by linarith)]
  exact RankOneTransition.injective (pairReflection_twice _) (by norm_num) hl

end FourCoordinateExample

end ClassicalFPP.SectionEight
