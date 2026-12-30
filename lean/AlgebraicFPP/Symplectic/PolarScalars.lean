import AlgebraicFPP.Symplectic.PolarDirectFactor
import AlgebraicFPP.Symplectic.PolarCharacter
import Mathlib.Tactic.LinearCombination

/-! The compact character on the two rows of one general linear block. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

variable {S g : Type*} [LieRing S] [LieAlgebra ℂ S] [LieRing g] [LieAlgebra ℂ g]
    (e : ((Matrix I I ℂ) × S) ≃ₗ⁅ℂ⁆ g)

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  (d : g →ₗ⁅ℂ⁆ Module.End ℂ W) (v : W) (p : W →ₗ[ℂ] V)

def ScalarOn (X : g) (a : ℂ) : Prop :=
  d X v = a • v ∧ ∀ w, p (d X w) = a • p w

namespace ScalarOn
variable {d v p} {X Y : g} {a b : ℂ}

theorem sub (h : ScalarOn d v p X a) (k : ScalarOn d v p Y b) :
    ScalarOn d v p (X-Y) (a-b) := by
  constructor <;> simp [h.1,k.1,h.2,k.2,sub_smul]

theorem neg (h : ScalarOn d v p X a) : ScalarOn d v p (-X) (-a) := by
  constructor <;> simp [h.1,h.2]

theorem smul (h : ScalarOn d v p X a) (c : ℂ) : ScalarOn d v p (c • X) (c*a) := by
  constructor <;> simp [h.1,h.2,smul_smul]

theorem sum {A : I → g} {z : I → ℂ} (h : ∀ i, ScalarOn d v p (A i) (z i)) :
    ScalarOn d v p (∑ i, A i) (∑ i, z i) := by
  constructor
  · rw [map_sum,LinearMap.sum_apply,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ (h i).1
  · intro w
    rw [map_sum,LinearMap.sum_apply,map_sum,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ (h i).2 w

end ScalarOn

theorem twice_mean [Nonempty I] (π : Equiv.Perm I) (w : I → ℂ) (m : ℂ)
    (hw : ∀ i, w i + w (π i) = 2*m) :
    2 / (Fintype.card I : ℂ) * (∑ i, w i) = 2*m := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ ↦ hw i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_mul_eq_mul_div, div_eq_iff hn,two_mul (∑ i, w i),h,mul_comm]

namespace Frame
variable [Nonempty I] (D : Frame s) (b : Bool)

theorem perm_same (hb : b = true → ∀ i, D.mate i ≠ i)
    (i j : I) (h : s i = s j) : s (D.permutation b i) = s (D.permutation b j) := by
  cases b with
  | false => exact h
  | true =>
    have h₁ := D.cross i (hb rfl i)
    have h₂ := D.cross j (hb rfl j)
    rw [h] at h₁
    have aux (x y z : Bool) (hy : y ≠ x) (hz : z ≠ x) : y = z := by
      revert hy hz
      cases x <;> cases y <;> cases z <;> decide
    exact aux _ _ _ h₁ h₂

local notation "a" => axis e
local notation "π" => D.permutation b
local notation "k" => D.onFactor e b

/-- The compact character is preserved if the row entries in the
chosen matching sum to twice their common mean. -/
theorem transverse_of_character (hb : b = true → ∀ i, D.mate i ≠ i)
    (w : I → ℂ) (m : ℂ) (hw : ∀ i, w i + w ((π) i) = 2*m)
    (hdiag : ∀ i, ScalarOn d v p ((a) (single i i 1)) (w i))
    (hoff : ∀ i j, i ≠ j → s i = s j → ScalarOn d v p ((a) (single i j 1)) 0) :
    Transverse (k) ((a) D.rotation) (commonScalars (k) d v p) := by
  have hone : ScalarOn d v p ((a) 1) (∑ i, w i) := by
    rw [← Matrix.sum_single_one,map_sum]
    exact ScalarOn.sum hdiag
  apply D.transverse
  intro i j hij
  by_cases h : i = j
  · subst j
    have he : ScalarOn d v p ((k) ((a) (single i i 1))) (w i) := by
      rw [D.axis_apply,D.block_diagonal,map_sub,map_smul]
      have ho := (hone.smul (2 / (Fintype.card I : ℂ))).sub (hdiag ((π) i))
      rw [twice_mean (π) w m hw, ← hw i,add_sub_cancel_right] at ho
      exact ho
    exact ⟨w i,(hdiag i).1,(hdiag i).2,he.1,he.2⟩
  have hx := hoff i j h hij
  have ht := hoff ((π) j) ((π) i) (fun he ↦ h ((π).injective he.symm))
    (D.perm_same b hb i j hij).symm
  have he : ScalarOn d v p ((k) ((a) (single i j 1))) 0 := by
    rw [D.axis_apply,D.block_off_diagonal b hb h hij,map_neg]
    simpa only [neg_zero] using ht.neg
  exact ⟨0,hx.1,hx.2,he.1,he.2⟩

end Frame
end ClassicalFPP.PolarRestriction
