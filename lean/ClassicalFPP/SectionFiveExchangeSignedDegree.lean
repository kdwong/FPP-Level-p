import ClassicalFPP.SectionFiveExchangePlaneDegree

/-! The upper exchange degree for the prescribed first-box and signed-shift rows. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

/-- The change in total degree of a prescribed positive or negative box. -/
def minusculeShiftDegree {I : Type*} (σ : I ⊕ I) : ℤ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) σ

theorem minusculeShift_sum {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → ℕ) (σ : I ⊕ I) :
    (∑ i, minusculeShift μ σ i) = ((∑ i, μ i : ℕ) : ℤ) + minusculeShiftDegree σ := by
  cases σ <;> simp [minusculeShift, minusculeShiftDegree, Finset.sum_add_distrib, Nat.cast_sum]

/-- The chosen two degrees and the unchanged complementary degrees exhaust
the original row, including the case of an empty complement. -/
theorem exchangePlane_row_sum {s : ℕ} (e : Fin 2 ↪ Fin s) (μ : Weight s) :
    (∑ i, μ i) = μ (e 0) + μ (e 1) + ∑ j : ExchangePlaneComplement e, μ j.val := by
  have hs := (exchangePlaneIndexEquiv e).sum_comp μ
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two,
    exchangePlaneIndexEquiv_left, exchangePlaneIndexEquiv_right] at hs
  exact hs.symm

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]

/-- A genuine joint local and complementary weight in the prescribed
first-box and signed-shift compact type satisfies the paper's upper degree
bound. Both the bound and the cancellation of unchanged degrees are proved. -/
theorem exchangePlane_tensor_signed_shift_degree_bound
    (ξ : Weight (p + 1)) (η μ : Weight (q + 1)) (σ : Fin (q + 1) ⊕ Fin (q + 1))
    (hξ : (∑ i, ξ i) = 1) (hη : ∀ i, (η i : ℤ) = minusculeShift μ σ i)
    (v : V) (z : W)
    (hv : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p) (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hz : IsHighestWeightVector (minusculeCartan (I := Fin (q + 1)))
      (minusculePositiveAlgebra q) (minusculeRowWeight (fun i ↦ (η i : ℂ))) z)
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (d : ℕ) (w : V ⊗[ℂ] W) (hw : w ≠ 0)
    (hlocal : exchangeTensorCompactAction (V := V) (W := W)
      (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) w = (d : ℂ) • w)
    (hrest : exchangeTensorCompactAction (V := V) (W := W)
      (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w =
        ((∑ j : ExchangePlaneComplement f, μ j.val : ℕ) : ℂ) • w) :
    (d : ℤ) ≤ (μ (f 0) : ℤ) + (μ (f 1) : ℤ) + 1 + minusculeShiftDegree σ := by
  let b := ∑ j : ExchangePlaneComplement f, μ j.val
  have hb := exchangePlane_tensor_joint_weight_bound ξ η v z hv hz e f d b w hw hlocal hrest
  rw [hξ] at hb
  have hbZ : (d : ℤ) + (b : ℤ) ≤ 1 + ((∑ i, η i : ℕ) : ℤ) := by exact_mod_cast hb
  have hηsum : ((∑ i, η i : ℕ) : ℤ) = ((∑ i, μ i : ℕ) : ℤ) + minusculeShiftDegree σ := by
    calc
      ((∑ i, η i : ℕ) : ℤ) = ∑ i, minusculeShift μ σ i := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ hη i)
      _ = ((∑ i, μ i : ℕ) : ℤ) + minusculeShiftDegree σ := minusculeShift_sum μ σ
  have hμsum : ((∑ i, μ i : ℕ) : ℤ) = (μ (f 0) : ℤ) + (μ (f 1) : ℤ) + (b : ℤ) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ ↦ (n : ℤ)) (exchangePlane_row_sum f μ)
  omega

end ClassicalFPP.SectionFive
