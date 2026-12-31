import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactSupport
import AlgebraicFPP.PlaneOtherDegrees

/-! Shifted norms in the compact Levi of a single wall. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSeven.PlaneRotation
open CompactPlane

variable {ι Y : Type} [Fintype ι] [AddCommGroup Y] [Module ℂ Y]
    {r b : ℕ} {l : Fin r → ℕ} {R : Fin r → End ℂ Y} {z : Fin r → ℤ}

def Visible (R : Fin r → End ℂ Y) (z : Fin r → ℤ) : Prop :=
  ∃ v : Y, v ≠ 0 ∧ ∀ i, R i v = (z i:ℂ) • v

theorem Visible.degree (e : Visible R z) (h : Strings l R) (i : Fin r) :
    (l i:ℤ) ≤ |z i| := by
  obtain ⟨v,hv,he⟩ := e
  obtain ⟨a,n,p,hp,hp'⟩ := h v hv
  have hi := hp' i v
  rw [he,map_smul] at hi
  have hz : z i = stringWeight l a n i := by exact_mod_cast smul_left_injective ℂ hp hi
  rw [hz,string_abs]
  omega

def cost (u : ι → Fin r) (z : Fin r → ℤ) := ∑ j, (z (u j))^2

theorem Visible.cost_le (e : Visible R z) (h : Strings l R) (u : ι → Fin r)
    (a : Fin r → ℤˣ) : cost u (stringWeight l a 0) ≤ cost u z := by
  apply Finset.sum_le_sum
  intro j _
  have he := e.degree h (u j)
  rw [←sq_abs,←sq_abs (z _),string_abs]
  simp only [Pi.zero_apply,Nat.cast_zero,mul_zero,add_zero]
  exact pow_le_pow_left₀ (by positivity) he _

def oddNorm (m : Fin b → ℕ) : ℝ :=
  ∑ j : Fin b, ((m j:ℝ) + 1/2 + (2*((b:ℝ)-j.val)-1))^2

theorem oddNorm_excess (hb : 0 < b) (m : Fin b → ℕ) :
    (m ⟨0,hb⟩:ℝ)*(4*b-1+m ⟨0,hb⟩) ≤ oddNorm m - oddNorm (b := b) 0 := by
  unfold oddNorm
  rw [← Finset.sum_sub_distrib]
  apply le_trans _ (Finset.single_le_sum (a := (⟨0,hb⟩:Fin b)) _ (Finset.mem_univ _))
  · simp only [Pi.zero_apply,Nat.cast_zero]
    exact le_of_eq (by ring)
  intro i _
  simp only [Pi.zero_apply,Nat.cast_zero]
  apply sub_nonneg.mpr
  have hi : (i.val:ℝ) + 1 ≤ b := by exact_mod_cast i.isLt
  exact pow_le_pow_left₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (m i)]) _

#print axioms oddNorm_excess
#print axioms Visible.cost_le
end ClassicalFPP.SectionSeven.PlaneRotation
