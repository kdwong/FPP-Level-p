import SharedGK.Modules.Basic
import AlgebraicFPP.SphereActions

/-! The trivial and spin coefficients on the transverse rotation algebra. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

variable {ι V W : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

local notation "dimK" => (Fintype.card ι : ℂ)

namespace PlaneActions

theorem FibreRelations.of_contraction (B : ι → ι → End ℂ W) (a : ℂ)
    (hs : ∀ i j, B i j = -B j i)
    (h₀ : ∀ i, B i i = 0)
    (hc : ∀ (w : ι → W) i, (∑ j, B i j (∑ k, B j k (w k))) =
      ((2-dimK)/2) • (∑ j, B i j (w j)) + a • w i) : FibreRelations B a := by
  refine ⟨hs,?_,hc⟩
  intro w
  have hx (i j : ι) : (∑ k, B j k (if k = i then w else 0)) = B j i w := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg hk, map_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have hm (i : ι) : (∑ j, B i j (B i j w)) = -(a • w) := by
    have h := hc (fun k ↦ if k = i then w else 0) i
    simp_rw [hx] at h
    simp only [h₀, LinearMap.zero_apply, smul_zero, zero_add, if_true] at h
    have he (j : ι) : B i j (B j i w) = -B i j (B i j w) := by
      rw [hs j i,LinearMap.neg_apply,map_neg]
    simp_rw [he] at h
    rw [Finset.sum_neg_distrib] at h
    exact (neg_neg _).symm.trans (congrArg Neg.neg h)
  simp_rw [hm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  module

theorem fibre_trivial : FibreRelations (fun _ _ : ι ↦ (0 : End ℂ W)) 0 := by
  apply FibreRelations.of_contraction
  · simp
  · simp
  · simp

end PlaneActions

/-- Clifford multiplication by orthonormal vectors in the transverse space. -/
structure Clifford (γ : ι → End ℂ W) : Prop where
  square : ∀ i x, γ i (γ i x) = -x
  anti : ∀ i j, i ≠ j → ∀ x, γ i (γ j x) = -γ j (γ i x)

variable (γ : ι → End ℂ W)

def spin (i j : ι) : End ℂ W :=
  (1/2 : ℂ) • ((γ i).comp (γ j) + if j = i then LinearMap.id else 0)

theorem spin_apply (i j : ι) (w : W) :
    spin γ i j w = (1/2 : ℂ) • (γ i (γ j w) + if j = i then w else 0) := by
  by_cases h : j = i <;> simp [spin,h]

theorem spin_sum (w : ι → W) (i : ι) :
    (∑ j, spin γ i j (w j)) = (1/2 : ℂ) • (γ i (∑ j, γ j (w j)) + w i) := by
  simp_rw [spin_apply]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,← map_sum]
  simp

namespace Clifford

variable {γ} (h : Clifford γ)

include h in
theorem spin_diagonal (i : ι) : spin γ i i = 0 := by
  ext w
  rw [spin_apply, if_pos rfl, h.square, neg_add_cancel, smul_zero, LinearMap.zero_apply]

include h in
theorem spin_skew (i j : ι) : spin γ i j = -spin γ j i := by
  by_cases hij : i = j
  · subst j
    rw [h.spin_diagonal, neg_zero]
  ext w
  rw [LinearMap.neg_apply, spin_apply, spin_apply, if_neg (fun hji ↦ hij hji.symm), if_neg hij,
    add_zero,add_zero,h.anti i j hij,smul_neg]

include h in
theorem spin_contract (w : ι → W) : (∑ j, γ j (∑ k, spin γ j k (w k))) =
    ((1-dimK)/2) • ∑ j, γ j (w j) := by
  simp_rw [spin_sum,map_smul,map_add,h.square]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module

include h in
/-- The spin coefficient satisfies the quadratic contraction law
without a parity restriction on the dimension of the transverse space. -/
theorem spin_fibre : PlaneActions.FibreRelations (spin γ) ((dimK-1)/4) := by
  apply PlaneActions.FibreRelations.of_contraction _ _ h.spin_skew h.spin_diagonal
  intro w i
  rw [spin_sum γ (fun j ↦ ∑ k, spin γ j k (w k)) i,h.spin_contract,spin_sum,map_smul]
  module

end Clifford
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
