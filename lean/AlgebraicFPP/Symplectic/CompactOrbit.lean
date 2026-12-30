import AlgebraicFPP.Symplectic.PieriPoints
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! Integration of the infinitesimal compact equations along curves. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix

variable {n : ℕ}


theorem act_mul {W : Type} [AddCommGroup W] [Module ℂ W] (c : RationalRepresentation A[n] W)
    (g h : G[n]) (x : W) : act c (g * h) x = act c g (act c h x) :=
  LinearMap.congr_fun (map_mul ((pointRepresentation c).comp (lemma47NativePointOfMatrixHom n)) g h) x

/-- Vanishing of the infinitesimal action after translating each point
to the identity gives constancy of the orbit. -/
theorem constant_on_translates {m : ℕ} (f : ℝ → (Fin m → ℂ))
    (h : ∀ t : ℝ, ∃ (z : ℝ → (Fin m → ℂ)) (T : Module.End ℂ (Fin m → ℂ)),
      HasDerivAt z 0 0 ∧ ∀ s, f (t + s) = T (z s)) (t : ℝ) : f t = f 0 := by
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    obtain ⟨z,T,hz,he⟩ := h u
    let L := (LinearMap.toContinuousLinearMap T).restrictScalars ℝ
    have h₀ : HasDerivAt (fun s ↦ f (u + s)) 0 0 := by
      rw [show (fun s ↦ f (u + s)) = L ∘ z from funext he]
      simpa only [map_zero] using L.hasFDerivAt.comp_hasDerivAt 0 hz
    have h₁ : HasDerivAt (fun s ↦ f (u + s)) 0 (u - u) := by rwa [sub_self]
    have heq : (fun s ↦ f (u + (s - u))) = f := by
      funext s
      rw [add_comm u,sub_add_cancel]
    exact heq ▸ h₁.comp_sub_const u u
  exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t 0

end ClassicalFPP.UnitaryPieri
