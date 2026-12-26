import ClassicalFPP.SectionSixRegularDifferential
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! The product rule for a finite multilinear expression in regular functions. -/

noncomputable section
open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {K C V W : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : K →* WithConv (C →ₐ[ℂ] ℂ)} {Y : AlgebraicGroupLieAlgebra ℂ C}

namespace HasRegularDifferential
open Function

variable {ι : Type} [DecidableEq ι]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  (M : MultilinearMap ℂ U W)
  (f : K → ∀ i, U i) (u : ∀ i, U i)

private theorem differential_partial
    (h : ∀ i, HasRegularDifferential κ Y (fun k ↦ f k i) (u i))
    (s : Finset ι) (v : ∀ i, U i) :
    HasRegularDifferential κ Y (fun k ↦ M (s.piecewise (f k) v))
      (∑ i ∈ s, M (update (s.piecewise (f 1) v) i (u i))) := by
  induction s using Finset.induction_on generalizing v with
  | empty => simpa using constant κ Y (M v)
  | @insert i s hi ih =>
    let A := fun k ↦ M.toLinearMap (s.piecewise (f k) v) i
    let B := ∑ j ∈ s, M.toLinearMap (update (s.piecewise (f 1) v) j (u j)) i
    have hp (k : K) (x : U i) :
        s.piecewise (f k) (update v i x) = update (s.piecewise (f k) v) i x := by
      funext a
      by_cases ha : a = i
      · subst a
        simp [Finset.piecewise, hi]
      simp [Finset.piecewise, ha]
    have hB (x : U i) : B x = ∑ j ∈ s, M (update (update (s.piecewise (f 1) v) i x) j (u j)) := by
        simp only [B, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        change M (update (update (s.piecewise (f 1) v) j (u j)) i x) = _
        rw [update_comm (show j ≠ i by rintro rfl; exact hi hj)]
    have hA (x) : HasRegularDifferential κ Y (fun k ↦ A k x) (B x) := by
      have hd := ih (update v i x)
      simp only [hp] at hd
      rw [hB]
      exact hd
    have hd := (h i).apply hA
    have hpiece (k : K) :
        (insert i s).piecewise (f k) v = update (s.piecewise (f k) v) i (f k i) := by
      funext a
      by_cases ha : a = i
      · subst a
        simp
      simp [Finset.piecewise, ha]
    rw [hB] at hd
    simp only [hpiece, Finset.sum_insert hi, update_idem]
    exact hd

theorem multilinear [Fintype ι] (h : ∀ i, HasRegularDifferential κ Y (fun k ↦ f k i) (u i)) :
    HasRegularDifferential κ Y (fun k ↦ M (f k))
      (∑ i, M (update (f 1) i (u i))) := by
  simpa using differential_partial M f u h Finset.univ (f 1)

end HasRegularDifferential

end ClassicalFPP.SectionSix
