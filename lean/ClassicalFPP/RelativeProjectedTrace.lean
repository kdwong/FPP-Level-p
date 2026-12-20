import ClassicalFPP.RelativeProjectedBoundary
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W A : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  (p : W →ₗ[ℂ] A) (s : A →ₗ[ℂ] W) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

/-- For a complement invariant under the bracket with the kernel of the projection,
the trace of the projected bracket equals the ambient adjoint trace on lifted vectors. -/
theorem trace_projectedBracket (hps : ∀ a, p (s a) = a)
    (h : ∀ a w, p w = 0 → b (s a) w ∈ LinearMap.range s) (x : A) :
    LinearMap.trace ℂ A (projectedBracket p s b x) = LinearMap.trace ℂ W (b (s x)) := by
  let D := b (s x)
  let L := s.comp p
  let Q : Module.End ℂ W := LinearMap.id - L
  have hp (w : W) : p (Q w) = 0 := by simp [Q, L, hps]
  have hQ : Q.comp Q = Q := by
    apply LinearMap.ext
    intro w
    change Q w - s (p (Q w)) = Q w
    simp [hp w]
  have hzero : Q.comp (D.comp Q) = 0 := by
    apply LinearMap.ext
    intro w
    obtain ⟨a, ha⟩ := h x (Q w) (hp w)
    change Q (D (Q w)) = 0
    change s a = D (Q w) at ha
    rw [← ha]
    simp [Q, L, hps]
  have htr : LinearMap.trace ℂ W (D.comp Q) = 0 := calc
    _ = LinearMap.trace ℂ W ((D.comp Q).comp Q) := by rw [LinearMap.comp_assoc, hQ]
    _ = LinearMap.trace ℂ W (Q.comp (D.comp Q)) := LinearMap.trace_comp_comm' Q (D.comp Q)
    _ = 0 := by rw [hzero, map_zero]
  have hD : D.comp L + D.comp Q = D := by
    apply LinearMap.ext
    intro w
    change D (L w) + D (w - L w) = D w
    rw [map_sub, add_sub_cancel]
  calc
    _ = LinearMap.trace ℂ W (L.comp D) :=
      LinearMap.trace_comp_comm' s (p.comp D)
    _ = LinearMap.trace ℂ W (D.comp L) := LinearMap.trace_comp_comm' D L
    _ = _ := by
      have e := congrArg (LinearMap.trace ℂ W) hD
      rwa [map_add, htr, add_zero] at e

end ClassicalFPP.LieCochain
