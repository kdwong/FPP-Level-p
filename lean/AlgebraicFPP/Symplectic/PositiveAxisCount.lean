import AlgebraicFPP.Symplectic.PositiveMultiplicities
import AlgebraicFPP.Symplectic.PositiveAxisTrace

/-! Evaluation of the radical trace in terms of multiplicities. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.SymplecticSum
open SectionFour
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (e : I → V) (x a : V →ₗ[ℂ] ℂ)
  (i : I) (hx : ∀ j, x (e j) = if j = i then 1 else 0)
  (hp : ∀ j, 0 < (a (e j)).re)

theorem traceEntry_count (c : I → ℝ) (i : I) :
    traceEntry c i = 2 * (lower c (c i) : ℂ) + (equal c (c i) : ℂ) + 1 := by
  let F (j : I) := (if c j < c i then (1 : ℂ) else 0)
  let G (j : I) := (if c j = c i then (1 : ℂ) else 0)
  have hl : (lower c (c i) : ℂ) = ∑ j, F j := by rw [lower];simp [F,Finset.sum_boole]
  have he : (equal c (c i) : ℂ) = ∑ j, G j := by rw [equal];simp [G,Finset.sum_boole]
  have hu : (Fintype.card I : ℂ) = ∑ _ : I, (1 : ℂ) := by simp
  rw [traceEntry,hl,he,hu,Finset.mul_sum,← Finset.sum_add_distrib,add_right_comm,
    ← Finset.sum_add_distrib]
  refine congrArg (· + (1 : ℂ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rcases lt_trichotomy (c j) (c i) with h | h | h
  · norm_num [F,G,h,h.ne,not_lt.mpr h.le]
  · simp [F,G,h]
  · simp [F,G,h,h.ne',not_lt.mpr h.le]

include hx hp in
theorem root_trace {J : Type*} [Fintype J] (he : Function.Injective e) (r : J → V)
    (hr : Function.Injective r) (hR : Set.range r = symplecticCoordinateRoots e)
    (c : I → ℝ) (hc : ∀ j, (a (e j)).re = c j) :
    (∑ z, if 0 < (a (r z)).re then x (r z) else 0) = traceEntry c i := by
  have ht : ∀ v, v ∈ Finset.univ.image r ↔ v ∈ symplecticCoordinateRoots e := by
    intro v
    rw [← hR]
    simp [Set.mem_range]
  have h := sum_entry e x a i hx hp he _ ht
  rw [Finset.sum_image hr.injOn,show (fun j ↦ (a (e j)).re) = c from funext hc] at h
  exact h

end ClassicalFPP.SymplecticSum
