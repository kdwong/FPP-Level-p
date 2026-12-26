import ClassicalFPP.SectionSevenSpinCost

/-! The squared norm of a compact highest weight, allowing either
orientation on each even row. -/

noncomputable section
open Module LieAlgebra ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

def GenuineRows (ε δ : ℕ) (χ : Dual ℂ D.h) : Prop :=
  (∃ α, SignedSpinRow ε (fun i ↦ e.repr χ (.inl i)) α) ∧
  (∃ β, SignedSpinRow δ (fun j ↦ e.repr χ (.inr j)) β)

def CompactShift (ε δ : ℕ) : Prop :=
  ∀ χ : Dual ℂ D.h,
    (∀ i, e.repr (χ + (2 : ℂ) • D.rho) (.inl i) =
      shiftEntry ε (fun k ↦ e.repr χ (.inl k)) i) ∧
    (∀ j, e.repr (χ + (2 : ℂ) • D.rho) (.inr j) =
      shiftEntry δ (fun k ↦ e.repr χ (.inr k)) j)

theorem GenuineRows.real_shift {χ : Dual ℂ D.h}
    (h : GenuineRows e ε δ χ) (hh : CompactShift e ε δ) (i : Fin a ⊕ Fin b) :
    (e.repr (χ + (2 : ℂ) • D.rho) i).im = 0 := by
  obtain ⟨⟨α,ha⟩,⟨β,hb⟩⟩ := h
  rcases i with i | j
  · rw [(hh χ).1 i]
    exact ha.shiftEntry_real i
  rw [(hh χ).2 j]
  exact hb.shiftEntry_real j

theorem GenuineRows.cost_le {χ ψ : Dual ℂ D.h} (hx : GenuineRows e ε δ χ)
    (hy : GenuineRows e ε δ ψ) (hs : ∀ i, |(e.repr χ i).re| = 1/2) (hh : CompactShift e ε δ)
    {c : ℝ} (hc : 0 < c) (hform : ∀ i j, D.weightForm (e i) (e j) = if i = j then c else 0) :
    D.cost χ ≤ D.cost ψ := by
  have he (ρ : Dual ℂ D.h) : ρ + 2 • D.rho = ρ + (2 : ℂ) • D.rho := by
    rw [two_smul ℂ,two_smul ℕ]
  unfold CompactWeightData.cost
  rw [he χ,he ψ,diagonal_norm e D.weightForm hform _ (real_shift e hx hh),
    diagonal_norm e D.weightForm hform _ (real_shift e hy hh)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hc.le
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := hx
  obtain ⟨⟨_,h₃⟩,⟨_,h₄⟩⟩ := hy
  rcases i with i | j
  · rw [(hh χ).1 i,(hh ψ).1 i]
    exact h₁.shiftEntry_le h₃ i (hs _)
  rw [(hh χ).2 j,(hh ψ).2 j]
  exact h₂.shiftEntry_le h₄ j (hs _)

end ClassicalFPP.SectionSeven
