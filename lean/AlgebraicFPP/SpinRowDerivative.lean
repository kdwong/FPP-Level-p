import AlgebraicFPP.SpinCompactRows
import AlgebraicFPP.VariationProduct
import ClassicalFPP.SpinPlaneAction
import Mathlib.Analysis.Complex.RealDeriv

/-! The differential on a half-spin row with the sign convention for
the rotation $e_j \mapsto e_i$. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open Variation

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem derivative_of_injection (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    {γ : ℝ → W} {x : W} (h : Derivative (fun t ↦ f (γ t)) (f x)) :
    Derivative γ x := by
  obtain ⟨q,hq⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have he : ∀ x : W, q (f x) = x := fun x ↦ LinearMap.congr_fun hq x
  simpa only [he] using h.linear q

variable (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V) (ε : ℂ)
  {i j : Fin n}

def rowGenerator (i j : Fin n) : End ℂ (spinRow F ε) :=
  ((rotation F i j).comp (spinRow F ε).subtype).codRestrict _ fun x ↦ by
    have hx := spinRow_mul F ε (Pi.basisFun ℂ _ j) x.property
    have hy := spinRow_mul F (-ε) (Pi.basisFun ℂ _ i) hx
    rw [neg_neg] at hy
    exact (spinRow F ε).smul_mem (-(1/2 : ℂ)) hy

theorem rowGenerator_val (x : spinRow F ε) :
    (rowGenerator F ε i j x).val = rotation F i j x.val := rfl

theorem full_plane_derivative (h : i ≠ j) (x : V) :
    Derivative (fun t ↦ fullRepresentation F (coordinatePlane h (Multiplicative.ofAdd t)) x)
      (rotation F i j x) := by
  intro l
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).cos
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).sin
  simp only [fullRepresentation_plane F (coordinatePlane_formula h), LinearMap.sub_apply,
    LinearMap.smul_apply, End.one_apply, map_sub, map_smul, SpinClifford.rotation, smul_eq_mul]
  simpa [Pi.sub_def] using (hc.ofReal_comp.mul_const (l x)).sub
    (hs.ofReal_comp.mul_const (l ((coordinate F i * coordinate F j) x)))

theorem row_plane_derivative (h : i ≠ j) (x : spinRow F ε) :
    Derivative (fun t ↦ compactRow F ε (coordinatePlane h (Multiplicative.ofAdd t)) x)
      (rowGenerator F ε i j x) :=
  derivative_of_injection (spinRow F ε).subtype Subtype.val_injective
    (full_plane_derivative F h x.val)

end ClassicalFPP.SectionSeven.Axes
