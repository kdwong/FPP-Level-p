import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import Mathlib.Tactic.LinearCombination

/-! The normalized two-line exchange. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open SectionFour SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "V" => (ℤ →₀ ℂ)
local notation "v" => rankOneCompactWeightVector

/-- A coefficient at one of the two adjacent even weights. The target
basis is changed by the constant sign of the Weyl representative. -/
def LineEntry (u b c : ℂ) : Prop :=
  ∃ (A : Module.End ℂ V) (r : ℤ), (r = 1 ∨ r = -1) ∧
    A (v 0) = v 0 ∧
    A.comp (rankOneCompactRaise 0 u) = (rankOneCompactRaise 0 (-u)).comp A ∧
    A.comp (rankOneCompactLower 0 u) = (rankOneCompactLower 0 (-u)).comp A ∧
    A (b • v r) = (-c) • v r

theorem LineEntry.coefficient {u b c : ℂ} (h : LineEntry u b c) (hu : u + 1 ≠ 0) :
    (u + 1) * c = (u - 1) * b := by
  obtain ⟨A, r, hr, hn, he, hf, hc⟩ := h
  have ha : A (v r) = ((1 - u) / (1 + u)) • v r := by
    have ht := rankOneCompact_even_transition u hu A hn he hf
    rcases hr with rfl | rfl
    · exact ht.1
    · exact ht.2
  have hv : v r ≠ 0 := by simp [rankOneCompactWeightVector]
  rw [map_smul, ha, smul_smul] at hc
  have he' : b * ((1 - u) / (1 + u)) = -c := smul_left_injective ℂ hv hc
  rw [add_comm (1 : ℂ) u, ← mul_div_assoc, div_eq_iff hu] at he'
  linear_combination he'

/-- The two root actions are forced by upper triangular evaluation
and the compact Cartan. This allows all identifications to be made
on the original two algebraic principal series. -/
theorem line_entry_of_evaluation {S T : Type}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T] (u b c : ℂ)
    (e : V ≃ₗ[ℂ] S) (f : V ≃ₗ[ℂ] T)
    (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ S) (Γ' : planeLie →ₗ⁅ℂ⁆ Module.End ℂ T)
    (ε : S →ₗ[ℂ] ℂ) (ε' : T →ₗ[ℂ] ℂ)
    (he : ∀ r, ε (e (v r)) = 1) (hf : ∀ r, ε' (f (v r)) = 1)
    (hH : (Γ planeH).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan 0))
    (hH' : (Γ' planeH).comp f.toLinearMap = f.toLinearMap.comp (rankOneCompactCartan 0))
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε)
    (hp' : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε'.comp (Γ' Y) = ((-u + 1) * Y.val 0 0) • ε')
    (A : S →ₗ[ℂ] T) (hA : ∀ Y, A.comp (Γ Y) = (Γ' Y).comp A)
    (h₀ : A (e (v 0)) = f (v 0))
    (r : ℤ) (hr : r = 1 ∨ r = -1) (hc : A (e (b • v r)) = f ((-c) • v r)) :
    LineEntry u b c := by
  obtain ⟨hE, hF⟩ := rankOneCompact_actions_of_upper_triangular_evaluation 0 u e Γ ε he hH hp
  obtain ⟨hE', hF'⟩ :=
    rankOneCompact_actions_of_upper_triangular_evaluation 0 (-u) f Γ' ε' hf hH' hp'
  let B := f.symm.toLinearMap.comp (A.comp e.toLinearMap)
  have hB (w) : f (B w) = A (e w) := f.apply_symm_apply _
  have hstep (Y : planeLie) (P Q : Module.End ℂ V)
      (hP : (Γ Y).comp e.toLinearMap = e.toLinearMap.comp P)
      (hQ : (Γ' Y).comp f.toLinearMap = f.toLinearMap.comp Q) :
      B.comp P = Q.comp B := by
    apply LinearMap.ext
    intro w
    apply f.injective
    have h₁ : Γ Y (e w) = e (P w) := LinearMap.congr_fun hP w
    have h₂ : Γ' Y (f (B w)) = f (Q (B w)) := LinearMap.congr_fun hQ _
    change f (B (P w)) = f (Q (B w))
    rw [hB, ← h₁, ← h₂, hB]
    exact LinearMap.congr_fun (hA Y) _
  exact ⟨B, r, hr, f.injective ((hB _).trans h₀), hstep _ _ _ hE hE',
    hstep _ _ _ hF hF', f.injective ((hB _).trans hc)⟩

end ClassicalFPP.SectionSix
