import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWeightChange
import AlgebraicFPP.PlaneFactorNorm
import AlgebraicFPP.SpinAxisAction

/-! The cost of a compact weight in a retained orthogonal factor. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000

namespace ClassicalFPP.SectionSeven

variable {a b ε δ r s : ℕ} {α : Weight a} {β : Weight b}
  {A₀ A₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (Fin r ⊕ Fin s) ℂ (Dual ℂ D₁.h)}
  {p : D.h →ₗ[ℂ] D₁.h} {hr : r ≤ a} {hs : s ≤ b}

theorem SpinTorus.real_highest [P.pairCoordinates.Presentation]
    {b : Basis (Fin a ⊕ Fin b) ℂ D.h} (T : SpinTorus D b)
    {μ : Dual ℂ D.h} {σ : CompactType A₀} (hw : D.IsHighestWeight σ μ)
    (i : _) : (b.dualBasis.repr μ i).im = 0 := by
  obtain ⟨v,hv,h,_⟩ := hw
  obtain ⟨m,hm,_⟩ := T.on_weight σ.action hv (fun i ↦ μ (b i)) (fun i ↦ h (b i))
  rw [Basis.dualBasis_repr]
  have he : μ (b i) = (m i : ℂ) / 2 :=
    (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr ((mul_comm _ _).trans (hm i))
  rw [he]
  norm_num

theorem CompactShift.real (h : CompactShift e ε δ) {μ : Dual ℂ D.h}
    (hr : ∀ i, (e.repr μ i).im = 0) (i : Fin a ⊕ Fin b) :
    (e.repr (μ + 2 • D.rho) i).im = 0 := by
  rw [two_smul ℕ,← two_smul ℂ]
  cases i with
  | inl i => rw [(h μ).1]; simp [shiftEntry,hr]
  | inr i => rw [(h μ).2]; simp [shiftEntry,hr]

theorem TailProjection.cost_le (h : TailProjection e f p hr hs)
    (h₀ : CompactShift e ε δ) (h₁ : CompactShift f ε δ)
    (g₀ : ∃ d : ℝ, 0 < d ∧ ∀ i j, D.weightForm (e i) (e j) = if i = j then d else 0)
    (g₁ : ∃ d : ℝ, 0 < d ∧ ∀ i j, D₁.weightForm (f i) (f j) = if i = j then d else 0)
    {μ : Dual ℂ D.h} {ν w : Dual ℂ D₁.h}
    (hμ : ∀ i, (e.repr μ i).im = 0) (hw : ∀ i, (f.repr w i).im = 0)
    (he : ∀ i, e.repr μ (tailSlots hr hs i) = f.repr ν i)
    (hn : D.cost μ ≤ D.cost (μ + (w - ν).comp p)) :
    D₁.cost ν ≤ D₁.cost w := by
  obtain ⟨d,hd,hb⟩ := g₀
  obtain ⟨t,ht,hc⟩ := g₁
  have hu := shifted_tail h₀ h₁ he
  refine factor_norm_le e f (tailSlots hr hs) D.weightForm D₁.weightForm hd ht hb hc
    (μ + 2 • D.rho) (μ + (w - ν).comp p + 2 • D.rho)
    (ν + 2 • D₁.rho) (w + 2 • D₁.rho) (h₀.real hμ) (h₁.real hw) hu ?_ ?_ hn
  · intro i
    rw [add_right_comm, map_add,Finsupp.add_apply,hu,h.comp_entry]
    simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply]
    abel
  intro k hk
  rw [add_right_comm,map_add,Finsupp.add_apply,h.comp_outside _ _ hk,add_zero]

#print axioms TailProjection.cost_le
#print axioms SpinTorus.real_highest
end ClassicalFPP.SectionSeven
