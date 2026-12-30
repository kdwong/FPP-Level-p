import ClassicalFPP.FixedEigencomponents
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Tactic.Module

/-! Separating the rank-one summands by brackets with a regular
element. This argument also applies to a disconnected stabilizer. -/
noncomputable section
open LieAlgebra
open scoped Classical
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g]
  (T E F : ι → g) (ht : ∀ i, IsSl2Triple (T i) (E i) (F i))
  (hc : ∀ i j, i ≠ j → ⁅E i,E j + F j⁆ = 0 ∧ ⁅F i,E j + F j⁆ = 0)
  (hh : ∀ i j, i ≠ j → ⁅E i,T j⁆ = 0 ∧ ⁅F i,T j⁆ = 0)
  (d : ι → ℂ)

local notation "A" => ∑ i, d i • (E i + F i)

include ht hc hh in
/-- The differences of opposite root vectors are eigenvectors for the
square of the adjoint action of the sum of the split generators. -/
theorem adjoint_square_on_triple (i : ι) :
    ⁅(A),⁅(A),E i - F i⁆⁆ = (4 * d i ^ 2) • (E i - F i) := by
  have he : ⁅(A),E i - F i⁆ = d i • (-(T i) - T i) := by
    rw [sum_lie,Finset.sum_eq_single i]
    · have hj : ⁅F i,E i⁆ = -T i := by rw [← lie_skew,(ht i).lie_e_f]
      rw [smul_lie,lie_sub,add_lie,add_lie,lie_self,lie_self,hj,(ht i).lie_e_f,
        zero_add,add_zero]
    · intro j _ h
      obtain ⟨h₁,h₂⟩ := hc i j h.symm
      rw [smul_lie,← lie_skew (E j + F j),sub_lie,h₁,h₂,sub_self,neg_zero,smul_zero]
    simp
  have hf : ⁅(A),T i⁆ = d i • (-(2 • E i) + 2 • F i) := by
    rw [sum_lie,Finset.sum_eq_single i]
    · have h₁ : ⁅E i,T i⁆ = -(2 • E i) := by rw [← lie_skew,(ht i).lie_h_e_nsmul]
      have h₂ : ⁅F i,T i⁆ = 2 • F i := by rw [← lie_skew,(ht i).lie_h_f_nsmul,neg_neg]
      rw [smul_lie,add_lie,h₁,h₂]
    · intro j _ h
      obtain ⟨h₁,h₂⟩ := hh j i h
      rw [smul_lie,add_lie,h₁,h₂,zero_add,smul_zero]
    simp
  rw [he,lie_smul,lie_sub,lie_neg,hf]
  simp only [two_smul]
  module

include ht hc hh in
/-- If a Lie automorphism fixes the grading element $Z$ and a regular
sum of the split generators, it fixes each of the two root vectors of
every rank-one summand. The summands need not span the Lie algebra. -/
theorem fixes_regular_triples (hd : ∀ i, d i ≠ 0)
    (hi : Function.Injective fun i ↦ d i ^ 2)
    (Z : g) (hz : ∀ i, ⁅Z,E i⁆ = (2:ℂ) • E i ∧ ⁅Z,F i⁆ = -((2:ℂ) • F i))
    (σ : g ≃ₗ⁅ℂ⁆ g) (hZ : σ Z = Z) (hA : σ (A) = (A)) (i : ι) :
    σ (E i) = E i ∧ σ (F i) = F i := by
  have he : ⁅Z,(A)⁆ = ∑ j, (2 * d j) • (E j - F j) := by
    rw [lie_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [lie_smul,lie_add,(hz j).1,(hz j).2]
    module
  let D := ad ℂ g (A)
  have hσ (x : g) : (D * D) (σ x) = σ ((D * D) x) := by
    change ⁅(A),⁅(A),σ x⁆⁆ = σ ⁅(A),⁅(A),x⁆⁆
    rw [LieEquiv.map_lie,LieEquiv.map_lie,hA]
  have hz' : Function.Injective (fun j ↦ 4 * d j ^ 2) := by
    intro j k h
    exact hi (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) h)
  have hw : σ (E i - F i) = E i - F i := by
    refine fixed_eigencomponents (D * D) σ.toLinearEquiv.toLinearMap hσ
      (fun j ↦ E j - F j) _ (fun j ↦ 2 * d j) hz'
      (adjoint_square_on_triple T E F ht hc hh d) ?_ i (mul_ne_zero (by norm_num) (hd i))
    change σ (∑ j, (2 * d j) • (E j - F j)) = _
    rw [← he,LieEquiv.map_lie,hZ,hA]
  have hu : σ ((2:ℂ) • (E i + F i)) = (2:ℂ) • (E i + F i) := by
    have h : ⁅Z,E i - F i⁆ = (2:ℂ) • (E i + F i) := by
      rw [lie_sub,(hz i).1,(hz i).2,sub_neg_eq_add,smul_add]
    rw [← h,LieEquiv.map_lie,hZ,hw]
  rw [map_smul] at hu
  have hv : σ (E i + F i) = E i + F i :=
    smul_right_injective g (by norm_num : (2:ℂ) ≠ 0) hu
  have h₁ : σ (E i) = E i := by
    apply smul_right_injective g (by norm_num : (2:ℂ) ≠ 0)
    change (2:ℂ) • σ (E i) = (2:ℂ) • E i
    rw [← map_smul,show (2:ℂ) • E i = (E i + F i) + (E i - F i) by module,
      map_add,hv,hw]
  rw [map_sub,h₁] at hw
  exact ⟨h₁,sub_right_inj.mp hw⟩

end ClassicalFPP
