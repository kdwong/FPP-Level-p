import ClassicalFPP.SectionSevenSplitPolarization

/-! Conjugation for a real isotropic splitting preserves the
vacuum, since the annihilator plane is defined over the reals. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven


variable (n : ℕ)
local notation "C" => CliffordAlgebra (spinPolarizationForm n)
local notation "E" => ExteriorAlgebra ℂ (Fin n → ℂ)
local notation "τ" => splitConjugation n
local notation "F" => spinPolarizationCliffordEquiv n
local notation "ι₀" => CliffordAlgebra.ι (spinPolarizationForm n)

theorem splitConjugation_twice (x : C) : τ (τ x) = x := by
  let J := CliffordAlgebra.equivOfIsometry (splitIsometry n)
  let K := coordinateCliffordRealStructure (splitSigns n)
  change J (K (J.symm (J (K (J.symm x))))) = x
  rw [J.symm_apply_apply, coordinateCliffordRealStructure_involutive, J.apply_symm_apply]

theorem splitConjugation_smul (z : ℂ) (x : C) :
    τ (z • x) = starRingEnd ℂ z • τ x := by
  let J := CliffordAlgebra.equivOfIsometry (splitIsometry n)
  let K := coordinateCliffordRealStructure (splitSigns n)
  change J (K (J.symm (z • x))) = starRingEnd ℂ z • J (K (J.symm x))
  rw [map_smul, coordinateCliffordRealStructure_smul, map_smul]

private theorem vacuum_annihilator (P : C) :
    (∀ w, ι₀ (0,w) * P = 0) ↔ ∀ x, ∃ c : ℂ, (F) P x = algebraMap ℂ (E) c := by
  constructor
  · intro h x
    apply (exterior_common_contraction_kernel (Pi.basisFun ℂ (Fin n)) _).mp
    intro d
    obtain ⟨w, rfl⟩ := spinPolarizationContraction_surjective n d
    have he := congrArg (fun a ↦ (F) a x) (h w)
    simpa only [map_mul, End.mul_apply, spinPolarizationCliffordEquiv_apply,
      spinPolarizationCliffordAction_annihilator, map_zero, LinearMap.zero_apply] using he
  intro h w
  apply (F).injective
  rw [map_mul, map_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨c, hc⟩ := h x
  rw [End.mul_apply, hc, spinPolarizationCliffordEquiv_apply,
    spinPolarizationCliffordAction_annihilator, CliffordAlgebra.contractLeft_algebraMap]
  rfl

theorem conjugate_vacuum (s : C) (z : ℂ) (hs : (F) s 1 = z • (1 : E)) :
    (F) (τ s) 1 = starRingEnd ℂ z • (1 : E) := by
  let p : (E) →ₐ[ℂ] ℂ := CliffordAlgebra.lift (0 : QuadraticForm ℂ (Fin n → ℂ))
    ⟨0, fun _ ↦ by simp⟩
  let P : C := (F).symm ((Algebra.linearMap ℂ (E)).comp p.toLinearMap)
  have hp (x) : (F) P x = algebraMap ℂ (E) (p x) := by
    rw [show (F) P = _ from (F).apply_symm_apply _]
    rfl
  have hkill := (vacuum_annihilator n P).mpr (fun x ↦ ⟨_, hp x⟩)
  have hconj (w) : ι₀ (0,w) * τ P = 0 := by
    have h := congrArg (τ) (hkill (fun i ↦ starRingEnd ℂ (w i)))
    simpa only [map_mul, splitConjugation_ι, Pi.zero_apply, map_zero, starRingEnd_self_apply,
      show (fun _ : Fin n ↦ (0 : ℂ)) = (0 : Fin n → ℂ) from rfl] using h
  have he : s * τ P = z • τ P := by
    apply (F).injective
    rw [map_mul, map_smul]
    apply LinearMap.ext
    intro x
    obtain ⟨c, hc⟩ := (vacuum_annihilator n _).mp hconj x
    rw [End.mul_apply, LinearMap.smul_apply, hc, Algebra.algebraMap_eq_smul_one, map_smul, hs,
      smul_comm c]
  have e := congrArg (τ) he
  rw [map_mul, splitConjugation_smul, splitConjugation_twice] at e
  have h := congrArg (fun t ↦ (F) t 1) e
  simpa only [map_mul, End.mul_apply, map_smul, LinearMap.smul_apply, hp, map_one] using h

end ClassicalFPP.SectionSeven
