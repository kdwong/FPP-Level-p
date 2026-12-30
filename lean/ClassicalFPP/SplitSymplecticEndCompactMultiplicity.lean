import SharedGK.Modules.Basic
import ClassicalFPP.SplitSymplecticEndCompactSmooth

/-! Multiplicity one for the two prescribed unitary compact representations. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SplitSymplecticEnd

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "K" => Matrix.unitaryGroup (Unit ⊕ J) ℂ
local notation "C" => endCompactIntersectionProduct J
local notation "a₀" => (Sum.inl () : Unit ⊕ J)

def endCompactReflection : C := ((-1 : unitary ℝ), 1)

theorem endCompactSource_reflection (n : ℕ) (w : (Unit ⊕ J) → ℂ) :
    endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)
      (endCompactIntersectionInclusion endCompactReflection) w =
      fun a => if a = a₀ then (-1 : ℂ) ^ n * w a
        else (-1 : ℂ) ^ (n + 1) * w a := by
  ext a
  cases a with
  | inl u =>
      cases u
      simpa [endCompactReflection, Unitary.coe_neg] using
        (endCompactSourceRepresentation_active (J := J) n endCompactReflection w)
  | inr j =>
      rw [endCompactSourceRepresentation_apply, endCompactIntersectionInclusion_det]
      simp [endCompactReflection, endCompactIntersectionInclusion, Unitary.coe_neg,
        Matrix.mulVec, dotProduct, Matrix.fromBlocks,
        Matrix.one_apply, Fintype.sum_sum_type]

theorem endCompactTarget_reflection (n : ℕ) (w : (Unit ⊕ J) → ℂ) :
    endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)
      (endCompactIntersectionInclusion endCompactReflection) w =
      fun a => if a = a₀ then (-1 : ℂ) ^ n * w a
        else (-1 : ℂ) ^ (n + 1) * w a := by
  ext a
  cases a with
  | inl u =>
      cases u
      simpa [endCompactReflection, Unitary.coe_neg] using
        (endCompactTargetRepresentation_active (J := J) n endCompactReflection w)
  | inr j =>
      rw [endCompactTargetRepresentation_apply, endCompactIntersectionInclusion_det]
      simp [endCompactReflection, endCompactIntersectionInclusion, Unitary.coe_neg,
        Matrix.mulVec, dotProduct, Matrix.fromBlocks,
        Matrix.one_apply, Fintype.sum_sum_type]

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

theorem endCompactFibre_apply (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H) (c : C) (v : H) :
    endCompactFibreRepresentation n ρ c v =
      (((c.1.val : ℝ) : ℂ) ^ n) • ρ c.2 v := rfl

theorem endCompactFibre_reflection (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H) (v : H) :
    endCompactFibreRepresentation n ρ endCompactReflection v =
      (-1 : ℂ) ^ n • v := by
  rw [endCompactFibre_apply]
  simp [endCompactReflection, Unitary.coe_neg]

theorem endCompactFibre_levi (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (B : Matrix.unitaryGroup J ℂ) (v : H) :
    endCompactFibreRepresentation n ρ ((1 : unitary ℝ), B) v = ρ B v := by
  rw [endCompactFibre_apply]
  simp

theorem endCompactFibreIntertwiner_scalar (n : ℕ)
    (τ : Representation ℂ K ((Unit ⊕ J) → ℂ))
    (hτ : ∀ c w, τ (endCompactIntersectionInclusion c) w a₀ =
      (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) * w a₀)
    (hr : ∀ w, τ (endCompactIntersectionInclusion endCompactReflection) w =
      fun a => if a = a₀ then (-1 : ℂ) ^ n * w a
        else (-1 : ℂ) ^ (n + 1) * w a)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hline : ∀ v : H, (∀ B, ρ B v = B.val.det ^ (n + 1) • v) →
      ∃ a : ℂ, v = a • h)
    (φ : Representation.IntertwiningMap (τ.comp endCompactIntersectionInclusion)
      (endCompactFibreRepresentation n ρ)) :
    ∃ a : ℂ, φ = a • endCompactFibreMap n τ hτ ρ h hlow := by
  let e₀ : (Unit ⊕ J) → ℂ := Pi.single a₀ 1
  let v : H := φ e₀
  have hvanish (w : (Unit ⊕ J) → ℂ) (hw : w a₀ = 0) : φ w = 0 := by
    have hreflection : τ (endCompactIntersectionInclusion endCompactReflection) w =
        (-1 : ℂ) ^ (n + 1) • w := by
      ext a
      rw [hr]
      by_cases ha : a = a₀
      · subst a
        simp [hw]
      · simp [ha]
    have he := Representation.IntertwiningMap.isIntertwining
      (τ.comp endCompactIntersectionInclusion) (endCompactFibreRepresentation n ρ)
      φ endCompactReflection w
    change φ (τ (endCompactIntersectionInclusion endCompactReflection) w) =
      endCompactFibreRepresentation n ρ endCompactReflection (φ w) at he
    rw [hreflection, map_smul, endCompactFibre_reflection] at he
    have hn : -((-1 : ℂ) ^ n • φ w) = (-1 : ℂ) ^ n • φ w := by
      simpa [pow_succ, mul_smul, neg_one_smul, smul_neg] using he
    have hzero : (-1 : ℂ) ^ n • φ w + (-1 : ℂ) ^ n • φ w = 0 := by
      calc
        _ = -((-1 : ℂ) ^ n • φ w) + (-1 : ℂ) ^ n • φ w := by rw [hn]
        _ = 0 := neg_add_cancel _
    have hz : (-1 : ℂ) ^ n • φ w = 0 :=
      (smul_eq_zero.mp (show (2 : ℂ) • ((-1 : ℂ) ^ n • φ w) = 0 by
        simpa [two_smul] using hzero)).resolve_left (by norm_num)
    exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  have hφ (w : (Unit ⊕ J) → ℂ) : φ w = w a₀ • v := by
    have hw : (w - w a₀ • e₀) a₀ = 0 := by simp [e₀]
    have hz := hvanish (w - w a₀ • e₀) hw
    simpa [map_sub, map_smul, v, sub_eq_zero] using hz
  have hv : ∀ B : Matrix.unitaryGroup J ℂ,
      ρ B v = B.val.det ^ (n + 1) • v := by
    intro B
    have he := Representation.IntertwiningMap.isIntertwining
      (τ.comp endCompactIntersectionInclusion) (endCompactFibreRepresentation n ρ)
      φ ((1 : unitary ℝ), B) e₀
    change φ (τ (endCompactIntersectionInclusion ((1 : unitary ℝ), B)) e₀) =
      endCompactFibreRepresentation n ρ ((1 : unitary ℝ), B) (φ e₀) at he
    rw [endCompactFibre_levi, hφ] at he
    rw [hτ] at he
    simpa [e₀, v] using he.symm
  obtain ⟨a, ha⟩ := hline v hv
  refine ⟨a, Representation.IntertwiningMap.ext ?_⟩
  apply LinearMap.ext
  intro w
  change φ w = a • endCompactFibreMap n τ hτ ρ h hlow w
  rw [hφ, ha]
  change w a₀ • (a • h) = a • (w a₀ • h)
  exact smul_comm _ _ _

private theorem finrank_one_of_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V) (hT : T ≠ 0) (hspan : Submodule.span ℂ {T} = ⊤) :
    Module.finrank ℂ V = 1 := by
  have hdim : Module.finrank ℂ (Submodule.span ℂ {T}) = 1 := finrank_span_singleton hT
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ V) = 1 := by
    rw [← hspan]
    exact hdim
  simpa only [finrank_top] using htop

theorem endCompactMultiplicity_one (n : ℕ)
    (τ : Representation ℂ K ((Unit ⊕ J) → ℂ))
    (hτ : ∀ c w, τ (endCompactIntersectionInclusion c) w a₀ =
      (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) * w a₀)
    (hr : ∀ w, τ (endCompactIntersectionInclusion endCompactReflection) w =
      fun a => if a = a₀ then (-1 : ℂ) ^ n * w a
        else (-1 : ℂ) ^ (n + 1) * w a)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hline : ∀ v : H, (∀ B, ρ B v = B.val.det ^ (n + 1) • v) →
      ∃ a : ℂ, v = a • h) :
    Module.finrank ℂ (τ.IntertwiningMap
      (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))) = 1 := by
  obtain ⟨T, hT, hε⟩ := exists_endCompactOccurrence_of_active n τ hτ ρ h hh hlow
  let e := coinducedIntertwiningEquiv endCompactIntersectionInclusion τ
    (endCompactFibreRepresentation n ρ)
  have hTφ : e T = endCompactFibreMap n τ hτ ρ h hlow := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    change (T w).val 1 = w a₀ • h
    exact hε w
  have hspan : Submodule.span ℂ {T} = ⊤ := by
    apply top_unique
    intro F _
    obtain ⟨a, ha⟩ := endCompactFibreIntertwiner_scalar n τ hτ hr ρ h hlow hline (e F)
    have hF : F = a • T := by
      apply e.injective
      rw [map_smul, hTφ]
      exact ha
    rw [hF]
    exact (Submodule.span ℂ {T}).smul_mem a (Submodule.mem_span_singleton_self T)
  exact finrank_one_of_span T hT hspan

theorem endCompactSourceMultiplicity_one (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hline : ∀ v : H, (∀ B, ρ B v = B.val.det ^ (n + 1) • v) →
      ∃ a : ℂ, v = a • h) :
    Module.finrank ℂ ((endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
      (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))) = 1 :=
  endCompactMultiplicity_one n (endCompactSourceRepresentation (n + 1))
    (endCompactSourceRepresentation_active n) (endCompactSource_reflection n)
    ρ h hh hlow hline

theorem endCompactTargetMultiplicity_one (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hline : ∀ v : H, (∀ B, ρ B v = B.val.det ^ (n + 1) • v) →
      ∃ a : ℂ, v = a • h) :
    Module.finrank ℂ ((endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
      (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))) = 1 :=
  endCompactMultiplicity_one n (endCompactTargetRepresentation (n + 1))
    (endCompactTargetRepresentation_active n) (endCompactTarget_reflection n)
    ρ h hh hlow hline

end ClassicalFPP.SplitSymplecticEnd
