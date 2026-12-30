import ClassicalFPP.SectionEightMoving
import SharedGK.Modules.Basic

/-! Recovering a decreasing nonnegative list of plane exponents from
the absolute infinitesimal character, with multiplicities. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionEight
namespace Exponents
open Finset
variable {r : ℕ}

/-- The sum of a test function over the two positions of each plane. -/
def planeSum (x : Fin r → ℝ) (f : ℝ → ℕ) : ℕ :=
  ∑ i, (f (x i + 1/2) + f |x i - 1/2|)

private theorem first_le {x y : Fin (r+1) → ℝ}
    (hy : Antitone y) (hyn : ∀ i, 0 ≤ y i)
    (he : ∀ f, planeSum x f = planeSum y f) : x 0 ≤ y 0 := by
  by_contra! h
  let f := fun a : ℝ ↦ if a = x 0 + 1/2 then (1:ℕ) else 0
  have hz : planeSum y f = 0 := by
    apply sum_eq_zero
    intro i _
    have h₁ : y i + 1/2 < x 0 + 1/2 := by linarith [hy (Fin.zero_le i)]
    have h₂ : |y i - 1/2| < x 0 + 1/2 :=
      abs_lt.mpr ⟨by linarith [hyn 0,hyn i],by linarith⟩
    simp only [f,if_neg h₁.ne,if_neg h₂.ne,zero_add]
  have hp : 0 < planeSum x f := by
    rw [planeSum,Fin.sum_univ_succ]
    have hf : f (x 0 + 1/2) = 1 := if_pos rfl
    rw [hf]
    omega
  rw [he f,hz] at hp
  exact (lt_irrefl 0) hp

theorem eq_of_planeSum {x y : Fin r → ℝ}
    (hx : Antitone x) (hxn : ∀ i, 0 ≤ x i)
    (hy : Antitone y) (hyn : ∀ i, 0 ≤ y i)
    (he : ∀ f, planeSum x f = planeSum y f) : x = y := by
  induction r with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    have h₀ : x 0 = y 0 :=
      le_antisymm (first_le hy hyn he) (first_le hx hxn fun f ↦ (he f).symm)
    have ht : (fun i : Fin r ↦ x i.succ) = (fun i : Fin r ↦ y i.succ) := by
      apply ih (fun i j hij ↦ hx ((Fin.succ_le_succ_iff.mpr hij))) (fun i ↦ hxn i.succ)
        (fun i j hij ↦ hy ((Fin.succ_le_succ_iff.mpr hij))) (fun i ↦ hyn i.succ)
      intro f
      have h := he f
      rw [planeSum,planeSum,Fin.sum_univ_succ,Fin.sum_univ_succ,h₀] at h
      exact Nat.add_left_cancel h
    funext i
    exact Fin.cases (motive := fun j ↦ x j = y j) h₀ (fun j ↦ congrFun ht j) i

theorem sum_entry (x : Fin r → ℝ) (δ : ℕ) (t : ℝ) (f : ℝ → ℕ) :
    (∑ i, f (entry x δ t i)) = planeSum x f + ∑ _ : Fin δ, f |t| := by
  simp only [Fintype.sum_sum_type,entry,planeSum,Finset.sum_add_distrib,add_assoc]

/-- Two labellings of one absolute spectrum determine the same
ordered exponents. This also applies to an interval inside a longer row. -/
theorem eq_of_entries {J : Type*} [Fintype J] {x y : Fin r → ℝ}
    {δ : ℕ} {s t : ℝ} (hst : |s| = |t|)
    (hx : Antitone x) (hxn : ∀ i, 0 ≤ x i)
    (hy : Antitone y) (hyn : ∀ i, 0 ≤ y i)
    (v : J → ℝ) (e g : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ J)
    (he : ∀ j, v (e j) = entry x δ s j) (hg : ∀ j, v (g j) = entry y δ t j) : x = y := by
  apply eq_of_planeSum hx hxn hy hyn
  intro f
  have h : (∑ i, f (entry x δ s i)) = ∑ i, f (entry y δ t i) := by
    trans ∑ j, f (v j)
    · exact Fintype.sum_equiv e (fun i ↦ f (entry x δ s i)) (fun j ↦ f (v j)) (fun j ↦ congrArg f (he j).symm)
    exact (Fintype.sum_equiv g (fun i ↦ f (entry y δ t i)) (fun j ↦ f (v j)) (fun j ↦ congrArg f (hg j).symm)).symm
  rw [sum_entry,sum_entry,hst] at h
  exact Nat.add_right_cancel h

end Exponents
end ClassicalFPP.SectionEight
