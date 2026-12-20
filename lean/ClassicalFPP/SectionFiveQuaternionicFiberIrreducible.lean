import ClassicalFPP.SectionFiveQuaternionicConstant
import Mathlib.RepresentationTheory.Irreducible

/-! Irreducibility of the complex quaternionic fiber. -/

noncomputable section
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

theorem endQuaternion_mul_mem (M : Submodule ℝ ℍ)
    (hM : ∀ (u : unitary ℍ) (v : ℍ), v ∈ M → (u : ℍ) * v ∈ M)
    (a v : ℍ) (hv : v ∈ M) : a * v ∈ M := by
  by_cases ha : a = 0
  · simpa [ha] using M.zero_mem
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hs : Quaternion.normSq (‖a‖⁻¹ • a) = 1 := by
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
    field_simp
  let u : unitary ℍ := ⟨‖a‖⁻¹ • a, by
    constructor <;> simp only [Quaternion.star_mul_self, Quaternion.self_mul_star, hs,
      Quaternion.coe_one]⟩
  have h := M.smul_mem ‖a‖ (hM u v hv)
  simpa only [u, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hn, one_smul] using h

theorem endQuaternion_invariant_submodule (M : Submodule ℝ ℍ)
    (hM : ∀ (u : unitary ℍ) (v : ℍ), v ∈ M → (u : ℍ) * v ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  by_cases h : M = ⊥
  · exact Or.inl h
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    apply top_unique
    intro w _
    simpa only [mul_assoc, inv_mul_cancel₀ hv0, mul_one] using
      endQuaternion_mul_mem M hM (w * v⁻¹) v hv

theorem endQuaternionComplexFiber_irreducible (d : ℕ) :
    Representation.IsIrreducible (endQuaternionComplexFiberRepresentation (d := d)) := by
  let ρ := endQuaternionComplexFiberRepresentation (d := d)
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have h1 : (1 : ℍ) ∈ (⊥ : Subrepresentation ρ) := h.symm ▸ (show (1 : ℍ) ∈
      (⊤ : Subrepresentation ρ) from trivial)
    exact one_ne_zero h1
  letI : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbt⟩⟩
  refine ⟨fun M ↦ ?_⟩
  have h := endQuaternion_invariant_submodule (M.toSubmodule.restrictScalars ℝ)
    (fun u v hv ↦ M.apply_mem_toSubmodule (1, u) hv)
  rcases h with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    ext v
    exact SetLike.ext_iff.mp h v
  · right
    apply Subrepresentation.toSubmodule_injective
    ext v
    exact SetLike.ext_iff.mp h v

theorem irreducible_of_equiv {G k V W : Type*} [Monoid G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (h : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible σ := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at h ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap)
    e.toLinearEquiv.bijective).mp h

theorem endQuaternionConstantType_irreducible (d : ℕ) [NeZero d] :
    Representation.IsIrreducible (endQuaternionConstantType (d := d)).toRepresentation :=
  irreducible_of_equiv endQuaternionConstantTypeEquiv (endQuaternionComplexFiber_irreducible d)

end ClassicalFPP.SectionFive
