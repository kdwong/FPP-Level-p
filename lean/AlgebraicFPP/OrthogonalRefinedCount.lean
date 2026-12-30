import AlgebraicFPP.IntervalOrders
import AlgebraicFPP.Symplectic.PositiveMultiplicities

/-! The contribution of a row to twice the radical half-sum at a
positive plane and its change under an order refinement. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 660000
set_option maxRecDepth 2800

namespace ClassicalFPP.SectionSix
open SymplecticSum

def rowContribution {I : Type} [Fintype I] (c : I → ℝ) (t : ℝ) : ℝ :=
  2 * lower c t + equal c t

theorem rowContribution_sum {I J : Type} [Fintype I] [Fintype J] (c : I ⊕ J → ℝ) (t : ℝ) :
    rowContribution c t =
      rowContribution (c ∘ Sum.inl) t + rowContribution (c ∘ Sum.inr) t := by
  rw [rowContribution,lower_sum,equal_sum,rowContribution,rowContribution]
  push_cast
  ring

namespace IntervalRow
variable {a p : ℕ} {x : Fin a → ℝ} {r : Fin p ↪o Fin a} (R : IntervalRow x r)

include R

private theorem sum_on_interval (f : Fin a → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun j ↦ x j = 1), f i = ∑ j, f (r j) := by
  have h : Finset.univ.filter (fun j ↦ x j = 1) = Finset.univ.map r.toEmbedding := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
      R.grade,Set.mem_range]
    rfl
  rw [h,Finset.sum_map]
  rfl

theorem contribution (y : Fin a → ℝ) (g : ℝ → ℝ) (hg : Monotone g)
    (h : ∀ i, g (y i) = x i) (t : ℝ) (ht : g t = 1) :
    rowContribution y t = 2 * (planesBelow x : ℝ) + rowContribution (y ∘ r) t := by
  have h₁ : (lower y t : ℝ) = planesBelow x + (lower (y ∘ r) t : ℝ) := by
    have hsum := R.sum_on_interval (fun j ↦ if y j < t then 1 else 0)
    rw [Finset.sum_filter] at hsum
    have he (i) : (if y i < t then (1 : ℝ) else 0) =
        (if x i < 1 then 1 else 0) + (if x i = 1 then if y i < t then 1 else 0 else 0) := by
      rcases lt_trichotomy (x i) 1 with hi|hi|hi
      · have hy : y i < t := lt_of_not_ge (fun hh ↦ hi.not_ge (by rw [← h,← ht]; exact hg hh))
        simp [hy,hi,hi.ne]
      · simp [hi]
      have hy : ¬y i < t := fun hh ↦ hi.not_ge (by rw [← h,← ht]; exact hg hh.le)
      simp [hy,hi.not_gt,hi.ne']
    have hh := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin a)) = Finset.univ) (fun i _ ↦ he i)
    rw [Finset.sum_add_distrib,hsum] at hh
    simpa only [lower,planesBelow,Function.comp_apply,Finset.sum_boole] using hh
  have h₂ : (equal y t : ℝ) = equal (y ∘ r) t := by
    have hh := R.sum_on_interval (fun j ↦ if y j = t then 1 else 0)
    rw [Finset.sum_filter] at hh
    have he (i) : (if x i = 1 then if y i = t then (1 : ℝ) else 0 else 0) =
        if y i = t then 1 else 0 := by
      by_cases hy : y i = t
      · simp [← h i,hy,ht]
      simp [hy]
    simp only [he,Finset.sum_boole] at hh
    exact hh
  rw [rowContribution,rowContribution,h₁,h₂]
  ring

end IntervalRow
end ClassicalFPP.SectionSix
