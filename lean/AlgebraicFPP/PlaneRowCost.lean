import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpinGain

/-! Shifted compact norms on the two rows in the mixed case. -/
noncomputable section
open Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000
namespace ClassicalFPP.SectionSeven
open SectionFive (prefixSum weighted_sum_nonneg)
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  (e : Basis (Fin r ⊕ Fin b) ℂ (Dual ℂ D.h))
  {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}

def PlaneRows (a : Fin r → ℕ) (q : Fin b → ℕ) (χ : Dual ℂ D.h) : Prop :=
  SignedSpinRow 0 (fun i ↦ e.repr χ (.inl i)) a ∧
    SignedSpinRow 1 (fun i ↦ e.repr χ (.inr i)) q

theorem PlaneRows.cost (hx : PlaneRows e a q χ) (hh : CompactShift e 0 1)
    {c : ℝ} (hform : ∀ i j, D.weightForm (e i) (e j) = if i = j then c else 0) :
    D.cost χ = c *
      (((∑ i : Fin r, (1/2 + 2 * ((r : ℝ) - i.val - 1)) ^ 2) +
        (∑ i : Fin b, (1/2 + 2 * ((b : ℝ) - i.val - 1) + 1) ^ 2)) +
        (((∑ i, spinGain 0 a i) + ∑ i, spinGain 1 q i : ℤ) : ℝ)) := by
  have he : χ + 2 • D.rho = χ + (2 : ℂ) • D.rho := by rw [two_smul ℂ,two_smul ℕ]
  have hr : GenuineRows e 0 1 χ := ⟨⟨_,hx.1⟩,⟨_,hx.2⟩⟩
  unfold CompactWeightData.cost
  rw [he,diagonal_norm e D.weightForm hform _ (hr.real_shift e hh),Fintype.sum_sum_type]
  simp only [(hh χ).1,(hh χ).2,hx.1.square,hx.2.square,Nat.cast_zero,Nat.cast_one,
    add_zero,Finset.sum_add_distrib,Int.cast_add,Int.cast_sum]
  ring

theorem PlaneRows.minimum (hr : r ≤ b)
    (hx : PlaneRows e a 0 χ) (hy : PlaneRows e p q ψ) (hh : CompactShift e 0 1)
    {c : ℝ} (hc : 0 < c) (hform : ∀ i j, D.weightForm (e i) (e j) = if i = j then c else 0)
    (hmax : ∀ i, a i ≤ 2 * (b-r) + 2)
    (h : ∀ k, k ≤ r → prefixSum (fun i ↦ (a i : ℤ)) k ≤
      prefixSum (fun i ↦ (p i : ℤ) + q (Fin.castLE hr i)) k) :
    D.cost χ ≤ D.cost ψ := by
  rw [hx.cost e hh hform,hy.cost e hh hform]
  have h' := mixed_gain hr a p q hx.1.1 hmax h
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Int.cast_le.mpr h')) hc.le

#print axioms PlaneRows.minimum
end ClassicalFPP.SectionSeven
