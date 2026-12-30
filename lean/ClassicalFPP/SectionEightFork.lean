import ClassicalFPP.SectionEightProjection

/-! The signed last coordinate of the type D Weyl chamber. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Sites

variable {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (σ : ℝ)

/-- Change the sign of the least coordinate if $σ=-1$. -/
def fork (q : ι → ℝ) (i : ι) : ℝ := if (e i).val = 0 then σ * q i else q i

variable {e σ}

theorem fork_fork (hσ : σ = 1 ∨ σ = -1) (q : ι → ℝ) :
    fork e σ (fork e σ q) = q := by
  funext i
  unfold fork
  rcases hσ with rfl|rfl <;> split <;> simp

theorem chamber_fork (hσ : σ = 1 ∨ σ = -1) {q : ι → ℝ} (h : Chamber e q) :
    Chamber e (fork e σ q) := by
  intro i j hij
  have hj : (e j).val ≠ 0 := by have : (e i).val < (e j).val := hij; omega
  have := h i j hij
  simp only [fork,if_neg hj]
  split
  · rcases hσ with rfl|rfl <;> simp <;> tauto
  exact this

theorem fork_sq (hσ : σ = 1 ∨ σ = -1) (x y : ι → ℝ) (i : ι) :
    (fork e σ x i - fork e σ y i)^2 = (x i - y i)^2 := by
  unfold fork
  split
  · rcases hσ with rfl|rfl <;> ring
  rfl

variable [Fintype ι]

theorem projects_fork (hσ : σ = 1 ∨ σ = -1) {x y : ι → ℝ} (hy : Projects e x y) :
    Projects e (fork e σ x) (fork e σ y) := by
  refine ⟨chamber_fork hσ hy.1, fun q hq ↦ ?_⟩
  have he := hy.2 _ (chamber_fork hσ hq)
  simp only [fork_sq hσ]
  refine he.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← fork_sq (e := e) hσ (fork e σ q) x i, fork_fork hσ]

omit [Fintype ι] in
theorem fork_raw (S : Sites ι) (i : ι) :
    fork e σ (S.raw e) i =
      fork e σ (fun j ↦ (S.radius j : ℝ) / 2) i - (e i).val := by
  unfold fork raw
  split
  · rename_i h
    simp [h]
  rfl

theorem Ordered.fork_projects {S : Sites ι} (h : S.Ordered e) (hσ : σ = 1 ∨ σ = -1) (p : ι → ℝ) :
    Projects e (fun i ↦ fork e σ (fun j ↦ (S.radius j : ℝ) / 2) i - (e i).val) p ↔
      p = fork e σ S.content := by
  have hraw : (fun i ↦ fork e σ (fun j ↦ (S.radius j : ℝ) / 2) i - (e i).val) =
      fork e σ (S.raw e) := funext fun _ ↦ (fork_raw S _).symm
  rw [hraw]
  constructor
  · intro hp
    have hp' := projects_fork hσ hp
    rw [fork_fork hσ] at hp'
    have he := (h.projects_iff _).mp hp'
    rw [← he, fork_fork hσ]
  rintro rfl
  exact projects_fork hσ h.projects

end ClassicalFPP.SectionEight.Sites
