import ClassicalFPP.SectionNineEuclidean
import ClassicalFPP.SectionEightSimple

/-! Adjointness of the plane operators including the singular end. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine Signed RankOneTransition
variable {n : ℕ} {c : ℝ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n

theorem plane_eval (i : I) (w : I → ℝ) : euclidean n (plane i) w = w i := by
  simp [euclidean_apply,plane]

namespace PlaneOperators
variable (F : PlaneOperators n c)

/-- At the single exceptional point c = u = 0 the differential equation
vanishes. The compact rank-one action preserves the active line. -/
def PreservesEndLine : Prop :=
  c = 0 → ∃ a : ℝ, F.last 0 (plane l) = a • plane l

theorem pair_adjoint (i : E) (u : ℝ) (hu : 0 ≤ u) (v w : I → ℝ) :
    euclidean n (F.pair i u v) w = euclidean n v (F.pair i u w) := by
  rw [F.pair_eq i u hu]
  exact RankOneTransition.selfAdjoint _ (fun f g ↦ euclidean_swap i f g) 2 u v w

theorem last_line (hc : 0 ≤ c) (h₀ : F.PreservesEndLine) (u : ℝ) (hu : 0 ≤ u) :
    ∃ a : ℝ, F.last u (plane l) = a • plane l := by
  rcases eq_or_ne (c+u) 0 with h|h
  · have he : u = 0 := by linarith
    rw [he]
    exact h₀ (by linarith)
  refine ⟨(c-u)/(c+u),smul_right_injective (I → ℝ) h ?_⟩
  dsimp only
  rw [← map_smul,F.last_diff u hu,smul_smul,mul_div_cancel₀ _ h]

theorem last_adjoint (hc : 0 ≤ c) (h₀ : F.PreservesEndLine)
    (u : ℝ) (hu : 0 ≤ u) (v w : I → ℝ) :
    euclidean n (F.last u v) w = euclidean n v (F.last u w) := by
  obtain ⟨a,ha⟩ := F.last_line hc h₀ u hu
  have he (f : I → ℝ) : F.last u f = f - f l • plane l + f l • a • plane l := by
    have h := F.last_fixed u hu (f - f l • plane l) (by simp [plane])
    rw [map_sub,map_smul,ha] at h
    exact sub_eq_iff_eq_add.mp h
  rw [he,he,euclidean_symm v]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,plane_eval,euclidean_symm w v]
  ring

end PlaneOperators
end ClassicalFPP.SectionEight
