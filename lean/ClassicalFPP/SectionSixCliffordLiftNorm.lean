import ClassicalFPP.SectionSixCliffordUnitaryLift

/-! Clifford normalization of the explicit exterior lift. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private theorem polarizedClifford_scalar_of_commutes (n : ℕ)
    (a : CliffordAlgebra (spinPolarizationForm n))
    (ha : ∀ v, a * CliffordAlgebra.ι (spinPolarizationForm n) v =
      CliffordAlgebra.ι (spinPolarizationForm n) v * a) :
    ∃ c : ℂ, a = algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n)) c := by
  letI : Module.Free ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) := Module.Free.of_divisionRing _ _
  letI : Algebra.IsCentral ℂ (CliffordAlgebra (spinPolarizationForm n)) :=
    Algebra.IsCentral.of_algEquiv (K := ℂ)
      (D := Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)))
      (D' := CliffordAlgebra (spinPolarizationForm n)) (spinPolarizationCliffordEquiv n).symm
  have hcenter : a ∈ Subalgebra.center ℂ (CliffordAlgebra (spinPolarizationForm n)) := by
    rw [Subalgebra.mem_center_iff]
    intro b
    induction b using CliffordAlgebra.induction with
    | algebraMap c => exact Algebra.commutes c a
    | ι v => exact (ha v).symm
    | mul b c hb hc => rw [mul_assoc, hc, ← mul_assoc, hb, mul_assoc]
    | add b c hb hc => rw [add_mul, mul_add, hb, hc]
  rw [Algebra.IsCentral.center_eq_bot] at hcenter
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hcenter
  exact ⟨c, hc.symm⟩

private theorem reverse_mul_commutes_of_intertwines (n : ℕ)
    (s : CliffordAlgebra (spinPolarizationForm n))
    (u v : (Fin n → ℂ) × (Fin n → ℂ))
    (h : s * CliffordAlgebra.ι (spinPolarizationForm n) u =
      CliffordAlgebra.ι (spinPolarizationForm n) v * s) :
    (CliffordAlgebra.reverse s * s) * CliffordAlgebra.ι (spinPolarizationForm n) u =
      CliffordAlgebra.ι (spinPolarizationForm n) u * (CliffordAlgebra.reverse s * s) := by
  have hr := congrArg (CliffordAlgebra.reverse (Q := spinPolarizationForm n)) h
  simp only [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι] at hr
  calc
    _ = CliffordAlgebra.reverse s * (s * CliffordAlgebra.ι (spinPolarizationForm n) u) := mul_assoc _ _ _
    _ = CliffordAlgebra.reverse s * (CliffordAlgebra.ι (spinPolarizationForm n) v * s) := by rw [h]
    _ = (CliffordAlgebra.reverse s * CliffordAlgebra.ι (spinPolarizationForm n) v) * s := (mul_assoc _ _ _).symm
    _ = (CliffordAlgebra.ι (spinPolarizationForm n) u * CliffordAlgebra.reverse s) * s := by rw [← hr]
    _ = _ := mul_assoc _ _ _

theorem polarizedCliffordLift_reverse_mul (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ) :
    CliffordAlgebra.reverse
        (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) *
          (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) =
      algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n))
        ((z : ℂ)⁻¹ ^ 2 * (A : Matrix (Fin n) (Fin n) ℂ).det) := by
  let s : CliffordAlgebra (spinPolarizationForm n) := polarizedCliffordLift n A z
  have hcomm (u : (Fin n → ℂ) × (Fin n → ℂ)) :
      (CliffordAlgebra.reverse s * s) * CliffordAlgebra.ι (spinPolarizationForm n) u =
        CliffordAlgebra.ι (spinPolarizationForm n) u * (CliffordAlgebra.reverse s * s) := by
    have hc := reverse_mul_commutes_of_intertwines n s (u.1, 0) (Matrix.mulVec A.val u.1, 0)
      (polarizedCliffordLift_creation n A z u.1)
    obtain ⟨v, hv⟩ := spinPolarizationContraction_surjective n
      ((spinPolarizationContraction n u.2).comp (Matrix.toLin' (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val))
    have hd := reverse_mul_commutes_of_intertwines n s (0, u.2) (0, v)
      (polarizedCliffordLift_annihilator n A z u.2 v hv)
    have hu : u = (u.1, 0) + (0, u.2) := by simp
    rw [hu, map_add, mul_add, add_mul, hc, hd]
  obtain ⟨c, hc⟩ := polarizedClifford_scalar_of_commutes n (CliffordAlgebra.reverse s * s) hcomm
  have hN : spinPolarizationCliffordAction n (CliffordAlgebra.reverse s)
      (spinPolarizationCliffordAction n s (spinTopVector n)) = c • spinTopVector n := by
    have h := congrArg (fun a : CliffordAlgebra (spinPolarizationForm n) ↦
      spinPolarizationCliffordAction n a (spinTopVector n)) hc
    rw [map_mul, Module.End.mul_apply, AlgHom.commutes] at h
    exact h
  have h := spinChevalleyPairing_clifford_adjoint n s 1
    (spinPolarizationCliffordAction n s (spinTopVector n))
  rw [hN] at h
  dsimp only [s] at h
  simp only [polarizedCliffordLift_vacuum, polarizedCliffordLift_top,
    map_smul, LinearMap.smul_apply, spinChevalleyPairing_one_top, smul_smul] at h
  have hcoef : c = (z : ℂ)⁻¹ ^ 2 * (A : Matrix (Fin n) (Fin n) ℂ).det := by
    apply (algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))).injective
    simp only [Algebra.algebraMap_eq_smul_one]
    convert h.symm using 1 <;> congr 1 <;> ring
  exact hc.trans (congrArg (algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n))) hcoef)

theorem polarizedCliffordLift_norm_one (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A : Matrix (Fin n) (Fin n) ℂ).det) :
    CliffordAlgebra.reverse
        (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) *
          (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) = 1 := by
  rw [polarizedCliffordLift_reverse_mul]
  have hscalar : (z : ℂ)⁻¹ ^ 2 * (A : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← hz, ← mul_pow, inv_mul_cancel₀ (Units.ne_zero z), one_pow]
  rw [hscalar, map_one]

end ClassicalFPP.SectionSix
