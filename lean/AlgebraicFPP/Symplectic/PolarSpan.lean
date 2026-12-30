import AlgebraicFPP.Symplectic.PolarRestriction
import AlgebraicFPP.Symplectic.PolarFrame
import Mathlib.Tactic.Module

/-! Transversality for a direct general linear factor. -/

noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  (κ : g ≃ₗ⁅ℂ⁆ g) (T : g) (K : Submodule ℂ g)

def tangentSpace : Submodule ℂ g where
  carrier := {X | ∃ A ∈ K, ∃ B ∈ K, ∃ C, κ C = C ∧ X = A + ⁅B,T⁆ + C}
  zero_mem' := ⟨0,K.zero_mem,0,K.zero_mem,0,map_zero _,by simp⟩
  add_mem' := by
    rintro X Y ⟨A,ha,B,hb,C,hc,rfl⟩ ⟨a,h₁,b,h₂,c,h₃,rfl⟩
    refine ⟨A+a,K.add_mem ha h₁,B+b,K.add_mem hb h₂,C+c,by rw [map_add,hc,h₃],?_⟩
    rw [add_lie]
    abel
  smul_mem' := by
    rintro t X ⟨A,ha,B,hb,C,hc,rfl⟩
    exact ⟨t • A,K.smul_mem t ha,t • B,K.smul_mem t hb,t • C,by rw [map_smul,hc],
      by rw [smul_add,smul_add,smul_lie]⟩

theorem compact_mem {A : g} (h : A ∈ K) : A ∈ tangentSpace κ T K :=
  ⟨A,h,0,K.zero_mem,0,map_zero _,by simp⟩

theorem orbit_mem {A : g} (h : A ∈ K) : ⁅A,T⁆ ∈ tangentSpace κ T K :=
  ⟨0,K.zero_mem,A,h,0,map_zero _,by simp⟩

theorem fixed_mem {C : g} (h : κ C = C) : C ∈ tangentSpace κ T K :=
  ⟨0,K.zero_mem,0,K.zero_mem,C,h,by simp⟩

private theorem cancel_coeff (S : Submodule ℂ g) {x : g} {a : ℂ} (h : a ≠ 0)
    (hx : a • x ∈ S) : x ∈ S := by
  simpa only [inv_smul_smul₀ h] using S.smul_mem a⁻¹ hx

namespace Frame
variable (D : Frame s) (E : I → I → g)

variable (hc : ∀ i j, s i = s j → E i j ∈ K)
    (ht : ∀ i j, ⁅E i j,T⁆ = D.coeff j • E i (D.mate j) - D.coeff (D.mate i) • E (D.mate i) j)
    (hf : ∀ i, κ (E i (D.mate i) - E (D.mate i) i) = E i (D.mate i) - E (D.mate i) i)

include hc ht hf in
theorem matched_mem (i : I) (hi : D.mate i ≠ i) : E i (D.mate i) ∈ (tangentSpace κ T K) := by
  have he := orbit_mem κ T K (hc i i rfl)
  rw [ht,D.neg,neg_smul,sub_neg_eq_add,← smul_add] at he
  have ha := cancel_coeff _ (D.coeff_ne i hi) he
  have hb := fixed_mem κ T K (hf i)
  exact cancel_coeff (tangentSpace κ T K) (x := E i (D.mate i)) (by norm_num : (2 : ℂ) ≠ 0)
    (by rw [two_smul]; convert (tangentSpace κ T K).add_mem ha hb using 1; abel)

include hc ht in
theorem distinct_mem (i j : I) (h : s i ≠ s j) (hne : j ≠ D.mate i) : E i j ∈ (tangentSpace κ T K) := by
  have h₁ : -D.coeff j • E i (D.mate j) ∈ K := by
    by_cases hj : D.mate j = j
    · rw [(D.active j).mpr hj,neg_zero,zero_smul]
      exact K.zero_mem
    exact K.smul_mem _ (hc _ _ (D.other _ _ h.symm hj).symm)
  have h₂ : D.coeff i • E (D.mate i) j ∈ K := by
    by_cases hi : D.mate i = i
    · rw [(D.active i).mpr hi,zero_smul]
      exact K.zero_mem
    exact K.smul_mem _ (hc _ _ (D.other _ _ h hi))
  have he := (tangentSpace κ T K).add_mem (orbit_mem κ T K h₁) (orbit_mem κ T K h₂)
  simp only [smul_lie,ht,D.twice,D.neg] at he
  apply cancel_coeff (tangentSpace κ T K) (sub_ne_zero.mpr (D.regular i j h hne))
  convert he using 1
  module

include hc ht hf in
theorem unit_mem (i j : I) : E i j ∈ (tangentSpace κ T K) := by
  by_cases h : s i = s j
  · exact compact_mem κ T K (hc i j h)
  by_cases hj : j = D.mate i
  · subst j
    exact matched_mem κ T K D E hc ht hf i (fun e ↦ h (congrArg s e.symm))
  exact distinct_mem κ T K D E hc ht i j h hj

end Frame
end ClassicalFPP.PolarRestriction
