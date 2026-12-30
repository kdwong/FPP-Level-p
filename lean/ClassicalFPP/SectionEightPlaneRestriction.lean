import ClassicalFPP.SectionEightPlaneUniqueness

/-! Restricting an intertwiner to the area forms. It is unnecessary to assume
in advance that their span is mapped into the corresponding span. -/
noncomputable section
namespace ClassicalFPP.SectionEight.PlaneOperators
open SectionNine Signed
set_option autoImplicit false
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

variable (F G : (Fin (n+1) → ℝ) →ₗ[ℝ] V) {u c : ℝ}

/-- The spectator and differential identities imply the exchange formula
even if the parametrization on the target has a kernel. -/
theorem exchange_restriction (i : Fin n) (hu : 0 ≤ u)
    (hs : ∀ f : I → ℝ, f i.castSucc = f i.succ → F f = G f)
    (hd : F ((4 + 2*u) • (plane i.castSucc - plane i.succ)) =
      G ((4 - 2*u) • (plane i.castSucc - plane i.succ))) (y : I → ℝ) :
    F y = G (exchangeMap i u y) := by
  let M := canonical n (le_refl (0:ℝ)) 1
  have hp (f : I → ℝ) (hf : pairReflection i f = f) : F f = G (M.pair i u f) := by
    have h : f i.castSucc = f i.succ := by
      have h' : f (adjacent i i.castSucc) = f i.castSucc := congrFun hf i.castSucc
      simpa [adjacent] using h'.symm
    rw [M.pair_fixed i u hu f h,hs f h]
  have hm (f : I → ℝ) (hf : pairReflection i f = -f) : F f = G (M.pair i u f) := by
    rw [pair_anti i f hf,map_smul,map_smul,map_smul]
    congr 1
    apply smul_right_injective V (by linarith : 4 + 2*u ≠ 0)
    dsimp only
    rw [← map_smul,← map_smul,← map_smul,M.pair_diff i u hu,hd]
  have h₁ := hp (y + pairReflection i y) (by rw [map_add,pairReflection_twice i y,add_comm _ y])
  have h₂ := hm (y - pairReflection i y) (by rw [map_sub,pairReflection_twice i y,neg_sub])
  have h := congrArg₂ (· + ·) h₁ h₂
  rw [← map_add,← map_add,← map_add,add_add_sub_cancel,← two_smul ℝ,map_smul,map_smul,
    map_smul] at h
  exact smul_right_injective V (by norm_num : (2:ℝ) ≠ 0) h

/-- For the end reflection one additional value is needed only at the origin. -/
theorem end_restriction (hc : 0 ≤ c) (hu : 0 ≤ u) (a : ℝ)
    (hs : ∀ f : I → ℝ, f l = 0 → F f = G f)
    (hd : F ((c+u) • plane l) = G ((c-u) • plane l))
    (h₀ : c = 0 → u = 0 → F (plane l) = G (a • plane l)) (y : I → ℝ) :
    F y = G (endMap n (endScalar c a u) y) := by
  have h : F (plane l) = G (endScalar c a u • plane l) := by
    by_cases he : c+u = 0
    · rw [endScalar,if_pos he]
      exact h₀ (by linarith) (by linarith)
    apply smul_right_injective V he
    dsimp only
    rw [← map_smul,← map_smul,smul_smul,endScalar_eq hc hu,hd]
  let f := y - y l • plane l
  have hf : f l = 0 := by simp [f,plane]
  have e : y = f + y l • plane l := (sub_add_cancel _ _).symm
  rw [e,map_add,map_add,map_add,endMap_fixed _ hf,hs f hf,map_smul,map_smul,
    endMap_plane,map_smul,h]

end ClassicalFPP.SectionEight.PlaneOperators
