import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagColumnImage
import ClassicalFPP.SectionSixRankOne

/-! The two-line restriction of an associated integral, in compact Fourier coordinates. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

open SectionFour
namespace LineRestriction

local notation "V" => (ℤ →₀ ℂ)
local notation "v₀" => rankOneCompactWeightVector
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

abbrev indices (a : ℤ) : Set ℤ := if a = 0 then {-1,0,1} else {-1,0}

theorem span (x : V) (a : ℤ) (ha : a = 0 ∨ a = 1)
    (hx : ∀ r, x r ≠ 0 → |a + 2*r| ≤ 2) :
    x ∈ Submodule.span ℂ (v₀ '' indices a) := by
  have h : (∑ r ∈ x.support, (x r) • v₀ r) = x := by
    simp only [rankOneCompactWeightVector, Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single x
  nth_rw 1 [← h]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨i,?_,rfl⟩
  specialize hx i (Finsupp.mem_support_iff.mp hi)
  rw [abs_le] at hx
  rcases ha with rfl | rfl <;> simp [indices] <;> omega

def coeff (r : ℤ) : V →ₗ[ℂ] ℂ := Finsupp.lapply r

theorem bound {p : U →ₗ[ℂ] V} (h : InColumns (R := R) α ρ τ) {a r : ℤ}
    (hf : ∃ F : CircleFrame (R := R) α ρ,
      F.OtherWeights ((coeff r).comp p) τ Finset.univ ∧
      ∀ v, p (τ (F.circle none) v) r = F.unit ^ |a + 2*r| * p v r)
    (x : U) (hx : p x r ≠ 0) : |a + 2*r| ≤ 2 := by
  obtain ⟨F,hF,hv⟩ := hf
  let t := |a + 2*r|.toNat
  have hm := F.monomial_of_image ((coeff r).comp p) h hF
    (y := p x r) ⟨x,rfl⟩ hx (t := t) (by
      intro y he
      change p y r = p x r at he
      change p (τ (F.circle none) y) r = _
      rw [hv,he,smul_eq_mul,show (t : ℤ) = _ from Int.toNat_of_nonneg (abs_nonneg (a + 2*r))])
  obtain ⟨m⟩ := hm
  have ht := m.lines
  unfold t at ht
  omega

#print axioms span
#print axioms bound
end LineRestriction
end ClassicalFPP.SectionSix.IntegralDatum
