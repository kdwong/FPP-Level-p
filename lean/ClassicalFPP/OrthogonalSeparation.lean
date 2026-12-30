import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixSignedPairing
import ClassicalFPP.FPPSpanning

/-! A separating functional in signed orthogonal coordinates. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace OrthogonalSpectrum
open SectionSix

variable {I : Type*} {v : I → ℝ} {E : Type*}

/-- The chosen axes form a nonempty upper part of the absolute
spectrum, separated from the remaining axes by more than one.  Within
the chosen part no two different axes have sum at most one. -/
structure Separated (E : Type*) (v : I → ℝ) (S : Set I) : Prop where
  inhabited : S.Nonempty
  short : Nonempty E → ∀ i ∈ S, 1/2 < |v i|
  boundary : ∀ i ∈ S, ∀ j ∉ S, |v j| + 1 < |v i|
  terminal : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 < |v i| + |v j|

def axis (v : I → ℝ) (S : Set I) (i : I) : ℂ :=
  if i ∈ S then if 0 ≤ v i then 1 else -1 else 0

variable {S : Set I}

private theorem orientation {i : I} (hi : i ∈ S) (s : Bool) :
    (withSign s (axis v S i) = 1 ∧ withSign s (v i) = |v i|) ∨
    (withSign s (axis v S i) = -1 ∧ withSign s (v i) = -|v i|) := by
  by_cases h : 0 ≤ v i
  · cases s <;> simp [withSign, axis, hi, h, abs_of_nonneg h]
  cases s <;> simp [withSign, axis, hi, h, abs_of_neg (lt_of_not_ge h)]

/-- Every long root with small coroot pairing annihilates the
functional whose entries are the chosen signs on the separated axes. -/
theorem Separated.long (hs : Separated E v S) {i j : I} (hne : i ≠ j)
    (s t : Bool) (h : |withSign s (v i) - withSign t (v j)| ≤ 1) :
    withSign s (axis v S i) = withSign t (axis v S j) := by
  have hh : abs (|v i| - |v j|) ≤ 1 := by
    rw [← abs_withSign s (v i), ← abs_withSign t (v j)]
    exact (abs_abs_sub_abs_le _ _).trans h
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  by_cases hi : i ∈ S
  · have hj : j ∈ S := by
      by_contra hno
      linarith [hs.boundary i hi j hno]
    have hs' := hs.terminal i hi j hj hne
    obtain ⟨hl',hu'⟩ := abs_le.mp h
    rcases orientation (v := v) hi s with ⟨hs₁,hs₂⟩ | ⟨hs₁,hs₂⟩ <;>
      rcases orientation (v := v) hj t with ⟨ht₁,ht₂⟩ | ⟨ht₁,ht₂⟩ <;>
      rw [hs₁,ht₁] <;> first | rfl | linarith
  have hj : j ∉ S := fun hj ↦ by linarith [hs.boundary j hj i hi]
  cases s <;> cases t <;> simp [withSign, axis, hi, hj]

theorem Separated.single (hs : Separated E v S) (hE : Nonempty E)
    (i : I) (s : Bool) (h : |2 * withSign s (v i)| ≤ 1) :
    withSign s (axis v S i) = 0 := by
  rw [abs_mul, abs_withSign, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have hi : i ∉ S := fun hi ↦ by linarith [hs.short hE i hi]
  cases s <;> simp [withSign, axis, hi]

end OrthogonalSpectrum
end ClassicalFPP
