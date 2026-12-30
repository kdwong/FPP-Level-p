import ClassicalFPP.SectionEightPlaneColumnTransport

/-! The derivative column and the real fixed hyperplanes determine the
complex transition equations for every column. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical
namespace ClassicalFPP.SectionEight
open Signed PlaneOperators SectionNine ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {τ : Representation ℂ K W}
  {n : ℕ} {c : ℝ}
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

variable (f : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) (k : Fin (n+1)) (x : Fin (n+1) → ℝ)

/-- In a pair of adjacent planes the fixed hyperplane consists of
equal entries. -/
theorem exchange_column (i : Fin n)
    (hf : ∀ z : I → ℝ, z i.castSucc = z i.succ → f (fun t ↦ (z t : ℂ)) = (z k : ℂ))
    (h : f (fun t ↦ (planeCoefficients c x t : ℂ)) =
      (planeCoefficients c (x ∘ adjacent i) k : ℂ))
    (z : I → ℂ) :
    let u := (x i.castSucc : ℂ) - x i.succ
    (2+u) * f z = 2*z k + u*z (adjacent i k) := by
  intro u
  refine exchange_coordinate f k i.castSucc i.succ 2 u hf
    (fun t ↦ (planeCoefficients c x t : ℂ)) ?_ ?_ z
  · rw [← Complex.ofReal_sub,planeCoefficients_sub,Complex.ofReal_add,Complex.ofReal_sub]
    norm_num [u]
  rw [h]
  have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  by_cases hk : k = i.castSucc
  · subst k
    simp [planeCoefficients,u,adjacent,hn]
    <;> ring
  by_cases hl : k = i.succ
  · subst k
    simp [planeCoefficients,u,adjacent,hn.symm]
    <;> ring
  simp [planeCoefficients,adjacent,Equiv.swap_apply_of_ne_of_ne hk hl,hk,hl]

/-- The end coefficient and the fixed spectator hyperplane determine
the corresponding terminal equation. -/
theorem end_column
    (hf : ∀ z : I → ℝ, z l = 0 → f (fun t ↦ (z t : ℂ)) = (z k : ℂ))
    (h : f (fun t ↦ (planeCoefficients c x t : ℂ)) =
      (planeCoefficients c (lastChange x) k : ℂ))
    (z : I → ℂ) :
    ((c:ℂ)+x l) * f z = (if k = l then (c:ℂ)-x l else (c:ℂ)+x l) * z k := by
  refine terminal_coordinate f k l c (x l) hf
    (fun t ↦ (planeCoefficients c x t : ℂ)) ?_ ?_ z
  · simp [planeCoefficients_last,add_comm]
  rw [h]
  by_cases hk : k = l
  · subst k
    simp [planeCoefficients_last,lastChange]
    <;> ring
  simp [planeCoefficients,lastChange,hk]

end ClassicalFPP.SectionEight
